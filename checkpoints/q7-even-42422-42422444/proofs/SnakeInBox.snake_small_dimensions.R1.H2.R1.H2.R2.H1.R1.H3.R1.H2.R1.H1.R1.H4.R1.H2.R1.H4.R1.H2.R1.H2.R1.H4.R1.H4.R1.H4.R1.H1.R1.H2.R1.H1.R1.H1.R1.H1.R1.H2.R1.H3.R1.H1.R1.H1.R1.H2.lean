import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s21830 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 8634085118581622439964) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758563) (lf 1035940071326974024) (lf 12550758563) (lf 12550758563)) (lf 1761491) (lf 3522845)) (node (node (lf 7526974222789667537028) (lf 7527091336166825705524) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550824083) (lf 1080992561483350122) (lf 12550824083) (lf 12550824083)) (lf 193520556818464) (lf 3375481)) (node (node (lf 819742003734659206) (lf 837769591081353270) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 96111964126363120197550110) (lf 127557308473424) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1071986469458690218) (lf 98965375221812)) (node (node (lf 1008911880453062800) (lf 1080966172667084858) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13758980291) (lf 7453367393773962166294) (lf 13758980291) (lf 13758980291)) (lf 2007267) (lf 139647305891960))) (node (node (node (lf 7158066364012550996100) (lf 9371756729744811786280) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129753781928076) (lf 1080981565829988424) (lf 129753781928076) (lf 129753781928076)) (lf 1761367) (lf 3547567)) (node (node (lf 7600842271574581133446) (lf 7896071253637961613364) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3691307031) (lf 134699570151436) (lf 3691307031) (lf 3691307031)) (lf 15504007363) (lf 3383707)) (node (node (lf 10537361555) (lf 864791192066850870) (lf 10537361555) (lf 10537361555)) (node (lf 13624713411) (lf 5903633718300100444168) (lf 13624713411) (lf 13624713411)) (lf 69826438324327) (lf 864791193341919286)) (node (node (lf 11342749859) (lf 1144016568390025274) (lf 11342749859) (lf 11342749859)) (node (lf 1495239061920055308) (lf 127557845680164) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 2007221) (lf 7822230220953321111580))) (node (node (node (lf 188423) (lf 864783495485456424) (lf 188423) (lf 188423)) (node (lf 62126769446953) (lf 1144040757645852744) (lf 62126769446953) (lf 62126769446953)) (lf 14564376788) (lf 3359063)) (node (node (lf 14027071633) (lf 98964100153396) (lf 14027071633) (lf 14027071633)) (node (lf 991287) (lf 134704671129620) (lf 991287) (lf 991287)) (lf 135805324288167) (lf 954848891969896476)) (node (node (lf 86321998758028) (lf 963870382527004726) (lf 86321998758028) (lf 86321998758028)) (node (lf 117111747289221) (lf 1044931879700398088) (lf 117111747289221) (lf 117111747289221)) (lf 140203773452463) (lf 105561169854475)) (node (node (lf 127005875298467) (lf 8633995066380284166208) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027448523) (lf 118761215098942) (lf 14027448523) (lf 14027448523)) (lf 16577650871) (lf 7527109337371195686940))) (node (node (node (lf 221195) (lf 954855486690852904) (lf 221195) (lf 221195)) (node (lf 132504104607913) (lf 1080980466318475348) (lf 132504104607913) (lf 132504104607913)) (lf 15101321423) (lf 3457383)) (node (node (lf 99516339626117) (lf 1008905280631341108) (lf 99516339626117) (lf 99516339626117)) (node (lf 94905178124557991190806554) (lf 134705745100848) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 16108036326) (lf 92368305684520)) (node (node (lf 6509830173) (lf 1144014369366933558) (lf 6509830173) (lf 6509830173)) (node (lf 963883583311200390) (lf 7453160222693544607756) (lf 963883583311200390) (lf 963883583311200390)) (lf 132506789224625) (lf 1053958868151468043)) (node (node (lf 128104984289447) (lf 1008911877701107776) (lf 128104984289447) (lf 128104984289447)) (node (lf 132505178595533) (lf 127557845991498) (lf 132505178595533) (lf 132505178595533)) (lf 17114775774) (lf 8855301932278463594524)))) (node (node (node (node (lf 1335429) (lf 6715425583125804515368) (lf 1335429) (lf 1335429)) (node (lf 129205167022243) (lf 1144026463994478664) (lf 129205167022243) (lf 129205167022243)) (lf 1728659) (lf 3309863)) (node (node (lf 1302673) (lf 7084387492795500675124) (lf 1302673) (lf 1302673)) (node (lf 33538661834789) (lf 134703328747588) (lf 33538661834789) (lf 33538661834789)) (lf 123709958062288) (lf 3473785)) (node (node (lf 2214780949) (lf 837769592960401462) (lf 2214780949) (lf 2214780949)) (node (lf 4362592289) (lf 15571026043) (lf 4362592289) (lf 4362592289)) (lf 16175177963) (lf 1008905281637974068)) (node (node (lf 11208532131) (lf 8265096210403906191418) (lf 11208532131) (lf 11208532131)) (node (lf 15772278987) (lf 1044943975268007958) (lf 15772278987) (lf 15772278987)) (lf 2023635) (lf 7527028272577902870556))) (node (node (node (lf 4630814725) (lf 819747497869492264) (lf 4630814725) (lf 4630814725)) (node (lf 4228259887) (lf 1053965465221333064) (lf 4228259887) (lf 4228259887)) (lf 122610110881943) (lf 3408201)) (node (node (lf 5435957261) (lf 8633941016587685855284) (lf 5435957261) (lf 5435957261)) (node (lf 135252212596902) (lf 1103512759985618956) (lf 135252212596902) (lf 135252212596902)) (lf 1053968771877191842) (lf 3506559)) (node (node (lf 12550627475) (lf 963870381587365942) (lf 12550627475) (lf 12550627475)) (node (lf 14161600707) (lf 7674521149379438624776) (lf 14161600707) (lf 14161600707)) (lf 132507192090799) (lf 1053942377691824182)) (node (node (lf 11342749829) (lf 1144016568390189114) (lf 11342749829) (lf 11342749829)) (node (lf 130306155323589) (lf 1044946175365038118) (lf 130306155323589) (lf 130306155323589)) (lf 8121147479) (lf 8633886960198017777692))) (node (node (node (lf 1237127) (lf 92365688209448) (lf 1237127) (lf 1237127)) (node (lf 12953460911) (lf 131949449314376) (lf 12953460911) (lf 12953460911)) (lf 14161633435) (lf 3408225)) (node (node (lf 12013707411) (lf 9371864822732938641460) (lf 12013707411) (lf 12013707411)) (node (lf 434217) (lf 1103512760522489876) (lf 434217) (lf 434217)) (lf 127008828350631) (lf 85770967482396)) (node (node (lf 6375612447) (lf 9371954895824997842998) (lf 6375612447) (lf 6375612447)) (node (lf 116561454579844) (lf 7674728314962298044424) (lf 116561454579844) (lf 116561454579844)) (lf 9372026984762365821102) (lf 116557561364552)) (node (node (lf 8486322024707295297670) (lf 7896161332227578953792) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893198023) (lf 130857453862974) (lf 13893198023) (lf 13893198023)) (lf 1007723) (lf 8633913981795782049820))) (node (node (node (lf 1269899) (lf 963862687287787560) (lf 1269899) (lf 1269899)) (node (lf 1466419) (lf 1053958869091172436) (lf 1466419) (lf 1466419)) (lf 140202833862871) (lf 3457387)) (node (node (lf 810733704834072708) (lf 1080962874132430900) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12550750362) (lf 1103496271069052996) (lf 12550750362) (lf 12550750362)) (lf 131957033582760) (lf 92367030124551)) (node (node (lf 106113677910173) (lf 864793389747929146) (lf 106113677910173) (lf 106113677910173)) (node (lf 44535120453701) (lf 972859992816402452) (lf 44535120453701) (lf 44535120453701)) (lf 1085498367650955440) (lf 123154631426144)) (node (node (lf 128104447385737) (lf 105561170149440) (lf 128104447385737) (lf 128104447385737)) (node (lf 132506252353681) (lf 130857454731374) (lf 132506252353681) (lf 132506252353681)) (lf 3318163) (lf 963856087936204828)))) (node (node (node (node (lf 1335431) (lf 7527082322370501181480) (lf 1335431) (lf 1335431)) (node (lf 15906250923) (lf 1035944469373550664) (lf 15906250923) (lf 15906250923)) (lf 12544308434414017740820) (lf 3211569)) (node (node (lf 1433739) (lf 837768493448773684) (lf 1433739) (lf 1433739)) (node (lf 134152566751396) (lf 134704671031304) (lf 134152566751396) (lf 134152566751396)) (lf 123709555343520) (lf 3375485)) (node (node (lf 270359) (lf 864791188845625398) (lf 270359) (lf 270359)) (node (lf 12953452704) (lf 134706148212846) (lf 12953452704) (lf 12953452704)) (lf 1974509) (lf 1053941277911760948)) (node (node (lf 11476983971) (lf 954865383637680186) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921925) (lf 1071984264730230806) (lf 44535388921925) (lf 44535388921925)) (lf 1728691) (lf 8633832917002489233436))) (node (node (node (lf 13221568645) (lf 837761894499958824) (lf 13221568645) (lf 13221568645)) (node (lf 4228243495) (lf 126450683117640) (lf 4228243495) (lf 4228243495)) (lf 8191327264458147414166) (lf 3195211)) (node (node (lf 9731940489) (lf 918833285130944564) (lf 9731940489) (lf 9731940489)) (node (lf 1107986125593821334) (lf 1103472078591655956) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1603345245796859940) (lf 128651921014795)) (node (node (lf 10478020867438799962132) (lf 1080963973643829302) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8338874188302428700867) (lf 7231844327605877866504) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 140203907735759) (lf 102263910105146)) (node (node (lf 1368103) (lf 1008911876090298432) (lf 1368103) (lf 1368103)) (node (lf 1062962225558880396) (lf 127554757836842) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8523800631) (lf 7084369465202851627036))) (node (node (node (lf 4899086345) (lf 1144006672785145896) (lf 4899086345) (lf 4899086345)) (node (lf 132504104607919) (lf 1008918474770874444) (lf 132504104607919) (lf 132504104607919)) (lf 14094516378) (lf 3375461)) (node (node (lf 1220629) (lf 954862085102796852) (lf 1220629) (lf 1220629)) (node (lf 8120705065) (lf 127553416159254) (lf 8120705065) (lf 8120705065)) (lf 135805189808295) (lf 1080949681536499740)) (node (node (lf 10805829783) (lf 100063612010550) (lf 10805829783) (lf 10805829783)) (node (lf 56630687899719) (lf 1044943974328483848) (lf 56630687899719) (lf 56630687899719)) (lf 202317723713616) (lf 131950724382792)) (node (node (lf 3288670247) (lf 954868682172563520) (lf 3288670247) (lf 3288670247)) (node (lf 16040714439) (lf 972891881875308612) (lf 16040714439) (lf 16040714439)) (lf 1999084) (lf 864776895194464284))) (node (node (node (lf 9887580933094851559428) (lf 1035920281325846568) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12282405043) (lf 123153356193888) (lf 12282405043) (lf 12282405043)) (lf 17114587351) (lf 3441009)) (node (node (lf 7822230220957683957892) (lf 1035926878395613236) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094124061) (lf 134705745264708) (lf 4094124061) (lf 4094124061)) (lf 13355992209000575549482) (lf 1144006673658003496)) (node (node (lf 123705863938193) (lf 9371810782835944980538) (lf 123705863938193) (lf 123705863938193)) (node (lf 1477224663142154308) (lf 1044949472692011028) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 974947) (lf 139646433263627)) (node (node (lf 1044928033423917192) (lf 1053947873974894656) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1080987069898670224) (lf 3178765) (lf 1080949679992668188)))) (node (node (node (node (lf 1597579) (lf 8486313014205142695976) (lf 1597579) (lf 1597579)) (node (lf 15906250893) (lf 1144030862041055304) (lf 15906250893) (lf 15906250893)) (lf 1098997070630109332) (lf 3440955)) (node (node (lf 1695879) (lf 9371783757939645825076) (lf 1695879) (lf 1695879)) (node (lf 4228309043) (lf 1103466580496564236) (lf 4228309043) (lf 4228309043)) (lf 6778806339) (lf 3473789)) (node (node (lf 270345) (lf 864791190724673590) (lf 270345) (lf 270345)) (node (lf 12953452704) (lf 5534689829625983565832) (lf 12953452704) (lf 12953452704)) (lf 69826572574827) (lf 98965107179572)) (node (node (lf 15235113123) (lf 1035930175722520634) (lf 15235113123) (lf 15235113123)) (node (lf 1495239061920104516) (lf 127554086748192) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 958565) (lf 6862999529118679597084))) (node (node (node (lf 13221666949) (lf 864783492264230952) (lf 13221666949) (lf 13221666949)) (node (lf 11745452199) (lf 139646433263688) (lf 11745452199) (lf 11745452199)) (lf 9076798001593970114710) (lf 3375445)) (node (node (lf 10805715081) (lf 98962757976116) (lf 10805715081) (lf 10805715081)) (node (lf 532535) (lf 1103489670777962516) (lf 532535) (lf 532535)) (lf 13208400242012121219110) (lf 819740903148535836)) (node (node (lf 86322065875085) (lf 918834387595395126) (lf 86322065875085) (lf 86322065875085)) (node (lf 42336097181701) (lf 1044923083607244808) (lf 42336097181701) (lf 42336097181701)) (lf 131407411994799) (lf 105562444988480)) (node (node (lf 100616656707747) (lf 1080969471201968192) (lf 100616656707747) (lf 100616656707747)) (node (lf 7449747535) (lf 127557845778480) (lf 7449747535) (lf 7449747535)) (lf 17114783959) (lf 8633895967397272535068))) (node (node (node (lf 756683911430455428) (lf 8633995053186144632872) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12953460881) (lf 1080976068808933452) (lf 12953460881) (lf 12953460881)) (lf 69825498701903) (lf 3506533)) (node (node (lf 46732801187861) (lf 9371909858729212428340) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558541550665770) (lf 118757994225696) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 9076843046387410583718) (lf 819747500218302504)) (node (node (lf 14966579351) (lf 8855491097756464660534) (lf 14966579351) (lf 14966579351)) (node (lf 118211393151171) (lf 1044949471886704648) (lf 118211393151171) (lf 118211393151171)) (lf 132507192074449) (lf 1008922873824018516)) (node (node (lf 3288670217) (lf 963875881427320896) (lf 3288670217) (lf 3288670217)) (node (lf 62127843418185) (lf 972891882009526342) (lf 62127843418185) (lf 62127843418185)) (lf 14093884496544902398014) (lf 8265006121918684200988))) (node (node (node (lf 13758505101) (lf 1080956277599633448) (lf 13758505101) (lf 13758505101)) (node (lf 12550856883) (lf 128650914381924) (lf 12550856883) (lf 12550856883)) (lf 9371954918370892693662) (lf 3359091)) (node (node (lf 5838725143) (lf 9371999930721760002100) (lf 5838725143) (lf 5838725143)) (node (lf 35738356244535) (lf 134704671621200) (lf 35738356244535) (lf 35738356244535)) (lf 130307900137643) (lf 864790093561856052)) (node (node (lf 1008894837821505680) (lf 1008908577555415098) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12175328513094792527882) (lf 1044923084546768918) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 811091) (lf 128652189565034)) (node (node (lf 10994736874783047434250) (lf 954875276826345544) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 14430150867) (lf 3293455) (lf 8265096193911231774748))))) (node (node (node (node (node (lf 1106053) (lf 1008892086491807772) (lf 1106053) (lf 1106053)) (node (lf 15771984035) (lf 1053954470104891464) (lf 15771984035) (lf 15771984035)) (lf 14430134467) (lf 3178789)) (node (node (lf 81605370723245044590002182) (lf 8633895980591412068404) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 6863008549520194945170) (lf 1144042956669255786) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 193520556703776) (lf 3408249)) (node (node (lf 963857191810515078) (lf 7527109351664846848054) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1581121) (lf 1103512764549021776) (lf 1581121) (lf 1581121)) (lf 1071986469458493610) (lf 954862086109429812)) (node (node (lf 2617548835) (lf 102262635036730) (lf 2617548835) (lf 2617548835)) (node (lf 129206375243971) (lf 7674728322658879438870) (lf 129206375243971) (lf 129206375243971)) (lf 2007251) (lf 6641584557038233780252))) (node (node (node (lf 1089541) (lf 7084369471799921393704) (lf 1089541) (lf 1089541)) (node (lf 129754184581260) (lf 117655797940296) (lf 129754184581260) (lf 129754184581260)) (lf 52232641372183) (lf 3211591)) (node (node (lf 1187857) (lf 8265006135112823734324) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 1103496267310956556) (lf 34638307581975) (lf 34638307581975)) (lf 15504007331) (lf 3408255)) (node (node (lf 12550643867) (lf 9371810780636921724982) (lf 12550643867) (lf 12550643867)) (node (lf 14161584323) (lf 675614715057192968) (lf 14161584323) (lf 14161584323)) (lf 132507192090855) (lf 100064886849590)) (node (node (lf 99517145063587) (lf 8855491099955487916090) (lf 99517145063587) (lf 99517145063587)) (node (lf 114912724082885) (lf 1044928583178731558) (lf 114912724082885) (lf 114912724082885)) (lf 2023543) (lf 8264952078723155656732))) (node (node (node (lf 319495) (lf 9371810772940340330536) (lf 319495) (lf 319495)) (node (lf 11215908654132681310224) (lf 1080992560946430024) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 15034163414) (lf 3408215)) (node (node (lf 14027202705) (lf 1144013269854912564) (lf 14027202705) (lf 14027202705)) (node (lf 4362510377) (lf 1103503964429336596) (lf 4362510377) (lf 4362510377)) (lf 128108608413863) (lf 954848892238331932)) (node (node (lf 87971467526284) (lf 8486466144289054965814) (lf 87971467526284) (lf 87971467526284)) (node (lf 116561924366530) (lf 118756383113224) (lf 116561924366530) (lf 116561924366530)) (lf 9372026984762366017742) (lf 105562445381696)) (node (node (lf 6715398561535624495238) (lf 8855355995265201438784) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14027448519) (lf 1071971067906097214) (lf 14027448519) (lf 14027448519)) (lf 1144050110474928310) (lf 7822257242551085383708))) (node (node (node (lf 352267) (lf 8634031081983163662376) (lf 352267) (lf 352267)) (node (lf 132503030800529) (lf 116556286427220) (lf 132503030800529) (lf 132503030800529)) (lf 17114603743) (lf 3359083)) (node (node (lf 117108525670533) (lf 9371954894725486215220) (lf 117108525670533) (lf 117108525670533)) (node (lf 102816351084699) (lf 134703328297022) (lf 102816351084699) (lf 102816351084699)) (lf 131957033582760) (lf 1035920282600914984)) (node (node (lf 53330676293661) (lf 864793387868880954) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035941177349128326) (lf 7674521151578461880332) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1085498367919587536) (lf 116557293224020)) (node (node (lf 128104447402121) (lf 1035933474257403968) (lf 128104447402121) (lf 128104447402121)) (node (lf 132506252353741) (lf 127557846040656) (lf 132506252353741) (lf 132506252353741)) (lf 17114710238) (lf 864776898415689756)))) (node (node (node (node (lf 1597573) (lf 6862999535715749363752) (lf 1597573) (lf 1597573)) (node (lf 8633913991695749628042) (lf 963886874261880904) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 46734814781461) (lf 3162411)) (node (node (lf 1433745) (lf 837768491569725492) (lf 1433745) (lf 1433745)) (node (lf 4094074917) (lf 16443441275) (lf 4094074917) (lf 4094074917)) (lf 123709958062240) (lf 3506553)) (node (node (lf 1543675913) (lf 8633913996089433210934) (lf 1543675913) (lf 1543675913)) (node (lf 35738356162593) (lf 130856380227694) (lf 35738356162593) (lf 35738356162593)) (lf 15906726093) (lf 98965107015732)) (node (node (lf 11476967587) (lf 954865382295502906) (lf 11476967587) (lf 11476967587)) (node (lf 15772246211) (lf 7674755344256643710998) (lf 15772246211) (lf 15772246211)) (lf 2023603) (lf 7822176177757792567324))) (node (node (node (lf 9463472261) (lf 819747499211669544) (lf 9463472261) (lf 9463472261)) (node (lf 7449485359) (lf 1080987063388209224) (lf 7449485359) (lf 7449485359)) (lf 119311441649815) (lf 3424585)) (node (node (lf 3288604689) (lf 8855301945472603127860) (lf 3288604689) (lf 3288604689)) (node (lf 135252212596886) (lf 1103464382010146836) (lf 135252212596886) (lf 135252212596886)) (lf 1603345245797105732) (lf 85770966892555)) (node (node (lf 6862900449933387776138) (lf 100062269603894) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235342531) (lf 972859992011096072) (lf 15235342531) (lf 15235342531)) (lf 140203907735783) (lf 1080963975456096310)) (node (node (lf 99517145063557) (lf 918839882200711232) (lf 99517145063557) (lf 99517145063557)) (node (lf 1062963875027697860) (lf 1044949473899970598) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 8121147447) (lf 810733702887145500))) (node (node (node (lf 1368199) (lf 1035920280117641256) (lf 1368199) (lf 1368199)) (node (lf 16174686383) (lf 1144046255204073544) (lf 16174686383) (lf 16174686383)) (lf 14899888330) (lf 3440993)) (node (node (lf 14161191059) (lf 8265096207105371308084) (lf 14161191059) (lf 14161191059)) (node (lf 8120606761) (lf 134700241240086) (lf 8120606761) (lf 8120606761)) (lf 135805726941383) (lf 85768618082315)) (node (node (lf 4228112411) (lf 1035927976699265078) (lf 4228112411) (lf 4228112411)) (node (lf 954875284410613892) (lf 972885280778911752) (lf 954875284410613892) (lf 954875284410613892)) (lf 9372026984762097385646) (lf 117657073008712)) (node (node (lf 1384489) (lf 954868680830386240) (lf 1384489) (lf 1384489)) (node (lf 14966972619) (lf 972886384317087812) (lf 14966972619) (lf 14966972619)) (lf 1007675) (lf 8855274910680699322396))) (node (node (node (lf 1400971) (lf 8855446054063609479208) (lf 1400971) (lf 1400971)) (node (lf 3691421747) (lf 1080980466855444564) (lf 3691421747) (lf 3691421747)) (lf 140202833862863) (lf 3506539)) (node (node (lf 954848892909928580) (lf 98964100382772) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 102816283967642) (lf 936856482887630916) (lf 102816283967642) (lf 102816283967642)) (lf 16108036264) (lf 92368037412904)) (node (node (lf 123705863954589) (lf 8633941019886220738618) (lf 123705863954589) (lf 123705863954589)) (node (lf 40136939708425) (lf 720657308400746516) (lf 40136939708425) (lf 40136939708425)) (lf 1085497268139327664) (lf 131950455947364)) (node (node (lf 792726454291169416) (lf 1144019866924908608) (lf 792726454291169416) (lf 792726454291169416)) (lf 1080987069898670284) (lf 3416479) (lf 1008892084880998428)))) (node (node (node (node (lf 1597575) (lf 7822230227550390878248) (lf 1597575) (lf 1597575)) (node (lf 11476967565) (lf 1053958868151468104) (lf 11476967565) (lf 11476967565)) (lf 1531287650685190164) (lf 3309873)) (node (node (lf 1695883) (lf 8633913994989921583156) (lf 1695883) (lf 1695883)) (node (lf 134152566751380) (lf 134705744773128) (lf 134152566751380) (lf 134152566751380)) (lf 1859683) (lf 3391869)) (node (node (lf 188425) (lf 7527136373262611120182) (lf 188425) (lf 188425)) (node (lf 1581232) (lf 7231754255613330292744) (lf 1581232) (lf 1581232)) (lf 1941709) (lf 1053941275965161483)) (node (node (lf 12013854883) (lf 9371900854828492554298) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921869) (lf 1044949473094664218) (lf 44535388921869) (lf 44535388921869)) (lf 1108019663920054450) (lf 8855193845887406506012))) (node (node (node (lf 10000375941) (lf 8633913988392851816488) (lf 10000375941) (lf 10000375941)) (node (lf 11879702699) (lf 128649974808648) (lf 11879702699) (lf 11879702699)) (lf 9076798002144061571222) (lf 3244363)) (node (node (lf 10805715085) (lf 954862082686779444) (lf 10805715085) (lf 10805715085)) (node (lf 4362526773) (lf 1103473178103300116) (lf 4362526773) (lf 4362526773)) (lf 1892455) (lf 810733703893778460)) (node (node (lf 10478020867438799962124) (lf 100063611781174) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1613893) (lf 7305631303900850290696) (lf 1613893) (lf 1613893)) (lf 140203907735727) (lf 102261292744715)) (node (node (lf 56628540153895) (lf 105559827742784) (lf 56628540153895) (lf 56628540153895)) (node (lf 1062963875027648652) (lf 1044942877098541098) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 7986798679) (lf 819740898920677404))) (node (node (node (lf 4899282953) (lf 7822338313941447966760) (lf 4899282953) (lf 4899282953)) (node (lf 12953460905) (lf 112158239916108) (lf 12953460905) (lf 12953460905)) (lf 122059885199514) (lf 3391845)) (node (node (lf 3557007381) (lf 8486466143189543338036) (lf 3557007381) (lf 3557007381)) (node (lf 991297) (lf 1103489671583268896) (lf 991297) (lf 991297)) (lf 9076870068535266394310) (lf 85770967646236)) (node (node (lf 14966595743) (lf 1144014369366769718) (lf 14966595743) (lf 14966595743)) (node (lf 98530627489893313900199942) (lf 7674755336560062316552) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 202317723713584) (lf 9329115208)) (node (node (lf 2751782921) (lf 9371900858127027437632) (lf 2751782921) (lf 2751782921)) (node (lf 16040845519) (lf 1044949475913236548) (lf 16040845519) (lf 16040845519)) (lf 69826438225983) (lf 7527136358968959959068))) (node (node (node (lf 9887797105876965343236) (lf 9371981909726180720680) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550840499) (lf 1053965466160939104) (lf 12550840499) (lf 12550840499)) (lf 14967038111) (lf 3457393)) (node (node (lf 954862087519248516) (lf 9371981916323250487348) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4362575925) (lf 118760544362566) (lf 4362575925) (lf 4362575925)) (lf 13355992209000575352874) (lf 819754097288069172)) (node (node (lf 123708011454621) (lf 918836583665827898) (lf 123708011454621) (lf 123708011454621)) (node (lf 1477224663142137864) (lf 127557845549076) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 974931) (lf 1053968765702455398)) (node (node (lf 1044931881915941000) (lf 9371999937318829768768) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1080987069898653840) (lf 3195149) (lf 85769960620060)))) (node (node (node (node (lf 1335443) (lf 8633886966795087544360) (lf 1335443) (lf 1335443)) (node (lf 96768433094796) (lf 117654455763016) (lf 96768433094796) (lf 96768433094796)) (lf 9002984002601856041108) (lf 3506491)) (node (node (lf 1433759) (lf 864790089333997620) (lf 1433759) (lf 1433759)) (node (lf 3691405335) (lf 1103469879031496716) (lf 3691405335) (lf 3691405335)) (lf 6778806307) (lf 3506557)) (node (node (lf 1269787) (lf 8486367065097252634678) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 5903624711100845686792) (lf 4765294659) (lf 4765294659)) (lf 69826572574823) (lf 98965375615028)) (node (node (lf 1351717) (lf 1053944574500438074) (lf 1351717) (lf 1351717)) (node (lf 12248998395249496195084) (lf 1044943975939096608) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 958549) (lf 7084360458003596869660))) (node (node (node (lf 13221798021) (lf 7527136365566029725736) (lf 13221798021) (lf 13221798021)) (node (lf 16040452267) (lf 1053968763756265544) (lf 16040452267) (lf 16040452267)) (lf 123709622509781) (lf 3391829)) (node (node (lf 11879456905) (lf 1035926877187407924) (lf 11879456905) (lf 11879456905)) (node (lf 8120705079) (lf 1103490770289606676) (lf 8120705079) (lf 8120705079)) (lf 128108608643239) (lf 837755296490422283)) (node (node (lf 88521223348365) (lf 954863183272247350) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042054213) (lf 1044925282630533128) (lf 55531042054213) (lf 55531042054213)) (lf 140203773485263) (lf 105559827677195)) (node (node (lf 100617059377319) (lf 105561169920064) (lf 100617059377319) (lf 100617059377319)) (node (lf 5302214727) (lf 1071964470836232254) (lf 5302214727) (lf 5302214727)) (lf 17114783927) (lf 9371765730346996776988))) (node (node (node (lf 92368171745412) (lf 8855355982071061905448) (lf 92368171745412) (lf 92368171745412)) (node (lf 16174817457) (lf 1144026463994839116) (lf 16174817457) (lf 16174817457)) (lf 69825498701855) (lf 3359079)) (node (node (lf 99516339626131) (lf 1008905279289163828) (lf 99516339626131) (lf 99516339626131)) (node (lf 94905178124558541550665754) (lf 134705744969760) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 9076870068535266164902) (lf 819747500486737960)) (node (node (lf 1318945) (lf 1053942376416755766) (lf 1318945) (lf 1318945)) (node (lf 127007486173379) (lf 127557845450760) (lf 127007486173379) (lf 127007486173379)) (lf 132507191877809) (lf 116557293060180)) (node (node (lf 97318121824421) (lf 9371909865326282195008) (lf 97318121824421) (lf 97318121824421)) (node (lf 62128917192781) (lf 1044949476047454278) (lf 62128917192781) (lf 62128917192781)) (lf 140204310388959) (lf 864776897073512476))) (node (node (node (lf 10537246853) (lf 1144006672785539112) (lf 10537246853) (lf 10537246853)) (node (lf 12282388643) (lf 1053968764695822438) (lf 12282388643) (lf 12282388643)) (lf 1843297) (lf 3391859)) (node (node (lf 5838921751) (lf 1080962874669400116) (lf 5838921751) (lf 5838921751)) (node (lf 69823350956091) (lf 118761215451216) (lf 69823350956091) (lf 69823350956091)) (lf 131407411962059) (lf 864790088797028363)) (node (node (lf 1008911880453079196) (lf 102261292859450) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 113813212455107) (lf 972868789043773462) (lf 113813212455107) (lf 113813212455107)) (lf 811059) (lf 1144042957273284714)) (node (node (lf 11745452195) (lf 963882476215304264) (lf 11745452195) (lf 11745452195)) (lf 1745107) (lf 3375389) (lf 8486457122796149047324))))) (node (node (node (node (node (lf 1138821) (lf 85769960849436) (lf 1138821) (lf 1138821)) (node (lf 15772115115) (lf 1080976068271767624) (lf 15772115115) (lf 15772115115)) (lf 14430134419) (lf 3162407)) (node (node (lf 1187979) (lf 819754096281436212) (lf 1187979) (lf 1187979)) (node (lf 1482805) (lf 1144046255204139120) (lf 1482805) (lf 1482805)) (lf 123710025179297) (lf 3424633)) (node (node (lf 963870385950048390) (lf 7822257256844736544822) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592317) (lf 134705074339934) (lf 4362592317) (lf 4362592317)) (lf 1062978719843958954) (lf 954862086377865268)) (node (node (lf 2885984291) (lf 1144016568389795898) (lf 2885984291) (lf 2885984291)) (node (lf 15772262603) (lf 1044942875756363798) (lf 15772262603) (lf 15772262603)) (lf 2007219) (lf 6862945485923151052828))) (node (node (node (lf 872488965) (lf 819747495990444072) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 1144031961552699464) (lf 1433647) (lf 1433647)) (lf 12618104422856248672278) (lf 3227975)) (node (node (lf 1140957193) (lf 864790091213045812) (lf 1140957193) (lf 1140957193)) (node (lf 135801968320663) (lf 1103503963892465676) (lf 135801968320663) (lf 135801968320663)) (lf 15772442819) (lf 3441023)) (node (node (lf 10671579283) (lf 918834384642572342) (lf 10671579283) (lf 10671579283)) (node (lf 15235326147) (lf 7231799291609604079624) (lf 15235326147) (lf 15235326147)) (lf 140203907735787) (lf 954863185621057590)) (node (node (lf 12148056227) (lf 1053944575440011322) (lf 12148056227) (lf 12148056227)) (node (lf 114912724082829) (lf 1044931881713664038) (lf 114912724082829) (lf 114912724082829)) (lf 8523817079) (lf 810733701544968220))) (node (node (node (lf 581639) (lf 918826688061177896) (lf 581639) (lf 581639)) (node (lf 11216124835161333678096) (lf 128650914381896) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 15034163412) (lf 3318163)) (node (node (lf 10134659219) (lf 8633995059783214399540) (lf 10134659219) (lf 10134659219)) (node (lf 532533) (lf 999880489391865876) (lf 532533) (lf 532533)) (lf 131407143526599) (lf 963856091224653852)) (node (node (lf 1302559) (lf 8634040096878999814198) (lf 1302559) (lf 1302559)) (node (lf 954875284410613892) (lf 127552476135432) (lf 954875284410613892) (lf 954875284410613892)) (lf 9372026984762366017710) (lf 1144019866924613643)) (node (node (lf 8486285992611741450374) (lf 918839885153534016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14966989007) (lf 15571025982) (lf 14966989007) (lf 14966989007)) (lf 206716307161204) (lf 8264979100320919928860))) (node (node (node (lf 614411) (lf 954855488033030184) (lf 614411) (lf 614411)) (node (lf 132504104607889) (lf 1144030862041186388) (lf 132504104607889) (lf 132504104607889)) (lf 15101321375) (lf 3391851)) (node (node (lf 117110136348821) (lf 1035926877187637300) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550815914) (lf 134704133701694) (lf 12550815914) (lf 12550815914)) (lf 131957033582760) (lf 1053934681110429736)) (node (node (lf 6509830161) (lf 7527136375461634375738) (lf 6509830161) (lf 6509830161)) (node (lf 1035945575395639430) (lf 127557845483532) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1085498367919587504) (lf 1053965467167572064)) (node (node (lf 97318121808009) (lf 1053947873035321408) (lf 97318121808009) (lf 97318121808009)) (node (lf 123709085556881) (lf 1071984268622544976) (lf 123709085556881) (lf 123709085556881)) (lf 140204243271902) (lf 9371810766343270563868)))) (node (node (node (node (lf 1138823) (lf 7084360464600666636328) (lf 1138823) (lf 1138823)) (node (lf 11879669925) (lf 1008922871206674504) (lf 11879669925) (lf 11879669925)) (lf 1531287650685304900) (lf 3195179)) (node (node (lf 1695889) (lf 7822257255745224917044) (lf 1695889) (lf 1695889)) (node (lf 3557072917) (lf 1103463281693196296) (lf 3557072917) (lf 3557072917)) (lf 123709957996704) (lf 3187075)) (node (node (lf 188437) (lf 837769594302578742) (lf 188437) (lf 188437)) (node (lf 4362575921) (lf 134705745477726) (lf 4362575921) (lf 4362575921)) (lf 1941739) (lf 98962757812235)) (node (node (lf 12013838499) (lf 8634031091878768312378) (lf 12013838499) (lf 12013838499)) (node (lf 8634004080183119200394) (lf 1044949472826228758) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1859795) (lf 8264898035527627112476))) (node (node (node (lf 10000343173) (lf 9371765736944066543656) (lf 10000343173) (lf 10000343173)) (node (lf 3154468903) (lf 123153356161096) (lf 3154468903) (lf 3154468903)) (lf 122609976631447) (lf 3457353)) (node (node (lf 5436088337) (lf 864790092555223092) (lf 5436088337) (lf 5436088337)) (node (lf 1107986125593821334) (lf 1103469879568367636) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1603345245797105700) (lf 98965106622475)) (node (node (lf 33537319477269) (lf 1035927976699035702) (lf 33537319477269) (lf 33537319477269)) (node (lf 14161633475) (lf 1044917586049024008) (lf 14161633475) (lf 14161633475)) (lf 132507192058063) (lf 100064618807350)) (node (node (lf 12148056197) (lf 954868679756546112) (lf 12148056197) (lf 12148056197)) (node (lf 936861435992506508) (lf 127557845696550) (lf 936861435992506508) (lf 936861435992506508)) (lf 8523800679) (lf 9371756723147742019612))) (node (node (node (lf 1630343) (lf 1080956277062434856) (lf 1630343) (lf 1630343)) (node (lf 106114751783081) (lf 139646433427528) (lf 106114751783081) (lf 106114751783081)) (lf 14899888282) (lf 3490145)) (node (node (lf 10403111059) (lf 954862083760619572) (lf 10403111059) (lf 10403111059)) (node (lf 991285) (lf 1103496267982045206) (lf 991285) (lf 991285)) (lf 135805726941351) (lf 1053928083772227612)) (node (node (lf 6375858207) (lf 1053942375477182518) (lf 6375858207) (lf 6375858207)) (node (lf 116561924366468) (lf 1044942874816839688) (lf 116561924366468) (lf 116561924366468)) (lf 9372022478413690945710) (lf 9328951368)) (node (node (lf 26940786663461) (lf 8634031095177303195712) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040714443) (lf 1044943978355015748) (lf 16040714443) (lf 16040714443)) (lf 1007677) (lf 837755300651417628))) (node (node (node (lf 1663115) (lf 1008898683561574440) (lf 1663115) (lf 1663115)) (node (lf 3959857203) (lf 1144030862041350228) (lf 3959857203) (lf 3959857203)) (lf 140202833862815) (lf 3375473)) (node (node (lf 954862087519248530) (lf 1144013269855141940) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362575931) (lf 134704671522884) (lf 4362575931) (lf 4362575931)) (lf 61030076604459) (lf 92367030124555)) (node (node (lf 123708011454623) (lf 8855301948771138011194) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535120453641) (lf 1044942875622146068) (lf 44535120453641) (lf 44535120453641)) (lf 1007733) (lf 131948912345099)) (node (node (lf 1044931881915957412) (lf 8634112159970596012096) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1008921229322190992) (lf 3482023) (lf 85768618442780)))) (node (node (node (node (lf 1204363) (lf 8264952085320225423400) (lf 1204363) (lf 1204363)) (node (lf 11879620749) (lf 1080980466318344264) (lf 11879620749) (lf 11879620749)) (lf 119311307415701) (lf 3359035)) (node (node (lf 1302663) (lf 8855274923874838855732) (lf 1302663) (lf 1302663)) (node (lf 1098977826827436180) (lf 1103463281961631756) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 6913040483) (lf 3416479)) (node (node (lf 270357) (lf 7822284278442500816950) (lf 270357) (lf 270357)) (node (lf 1581216) (lf 7453115184498247565320) (lf 1581216) (lf 1581216)) (lf 1957999) (lf 1053941278180196404)) (node (node (lf 15235080355) (lf 1008908577824047162) (lf 15235080355) (lf 15235080355)) (node (lf 42336231399437) (lf 1044931881311010848) (lf 42336231399437) (lf 42336231399437)) (lf 2007157) (lf 756690507358601244))) (node (node (node (lf 13221601413) (lf 837761897721184296) (lf 13221601413) (lf 13221601413)) (node (lf 11879702695) (lf 131948912345160) (lf 11879702695) (lf 11879702695)) (lf 9076770979996205891734) (lf 3391821)) (node (node (lf 11879456909) (lf 963869282075738164) (lf 11879456909) (lf 11879456909)) (node (lf 450613) (lf 1103478675661520916) (lf 450613) (lf 450613)) (lf 61029808136231) (lf 810733698323546123)) (node (node (lf 10478020865789331144716) (lf 1144014369366540342) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 46734412161093) (lf 7674566185375712411656) (lf 46734412161093) (lf 46734412161093)) (lf 140203773485287) (lf 1053944574500093963)) (node (node (lf 88858040197222780681601030) (lf 1035933474257174592) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436465223) (lf 1044949474168406058) (lf 5436465223) (lf 5436465223)) (lf 7986798647) (lf 7527091322972686172188))) (node (node (node (lf 756683911430455428) (lf 8265060171711282511912) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11879653521) (lf 1035940072535146572) (lf 11879653521) (lf 11879653521)) (lf 1826911) (lf 3424613)) (node (node (lf 5704491029) (lf 8634040095779488186420) (lf 5704491029) (lf 5704491029)) (node (lf 991273) (lf 1103496268653133856) (lf 991273) (lf 991273)) (lf 9076870068535266394278) (lf 85771236081692)) (node (node (lf 10671579287) (lf 8634112154473037873206) (lf 10671579287) (lf 10671579287)) (node (lf 98531217785703672605851654) (lf 1044946173351772168) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 202317723467824) (lf 139647305891912)) (node (node (lf 3288670245) (lf 8486466149786613104704) (lf 3288670245) (lf 3288670245)) (node (lf 1712209) (lf 127557845942340) (lf 1712209) (lf 1712209)) (lf 14093884496544902529118) (lf 7822284264148849655836))) (node (node (node (lf 10537279629) (lf 1053934679835361320) (lf 10537279629) (lf 10537279629)) (node (lf 12148170915) (lf 1080987063925211232) (lf 12148170915) (lf 12148170915)) (lf 17114587343) (lf 3482023)) (node (node (lf 1237015) (lf 8855491096656953032756) (lf 1237015) (lf 1237015)) (node (lf 4362575901) (lf 127556637384774) (lf 4362575901) (lf 4362575901)) (lf 13355992207350703931434) (lf 837768490630152203)) (node (node (lf 123708011454609) (lf 954865381221662778) (lf 123708011454609) (lf 123708011454609)) (node (lf 1663051) (lf 720658407912374294) (lf 1663051) (lf 1663051)) (lf 1007715) (lf 126453166309478)) (node (node (lf 1400875) (lf 1080969471739166784) (lf 1400875) (lf 1400875)) (lf 1728595) (lf 3162383) (lf 1144000075715379228)))) (node (node (node (node (lf 1597587) (lf 8855247895680004816936) (lf 1597587) (lf 1597587)) (node (lf 129754184630436) (lf 1035945568885194824) (lf 129754184630436) (lf 129754184630436)) (lf 1098995421161226388) (lf 3522875)) (node (node (lf 1695903) (lf 7527136372163099492404) (lf 1695903) (lf 1695903)) (node (lf 4228309031) (lf 1103473177566429196) (lf 4228309031) (lf 4228309031)) (lf 7181492323) (lf 3539325)) (node (node (lf 102815008792731) (lf 8633941017687197483062) (lf 102815008792731) (lf 102815008792731)) (node (lf 5033746499) (lf 972858892499451912) (lf 5033746499) (lf 5033746499)) (lf 69826572574799) (lf 1144013270459334708)) (node (node (lf 55528894308389) (lf 1080966172667314234) (lf 55528894308389) (lf 55528894308389)) (node (lf 1495239061920104460) (lf 127557845647392) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 958517) (lf 810733699665920028))) (node (node (node (lf 1105927) (lf 8265006128515753967656) (lf 1105927) (lf 1105927)) (node (lf 16040452263) (lf 1080990361923141704) (lf 16040452263) (lf 16040452263)) (lf 123159866687700) (lf 3424597)) (node (node (lf 14026940553) (lf 1053941275965325364) (lf 14026940553) (lf 14026940553)) (node (lf 450601) (lf 1103496267847827476) (lf 450601) (lf 450601)) (lf 131407277777095) (lf 864776899422322716)) (node (node (lf 87971467575444) (lf 8634031089679745056822) (lf 87971467575444) (lf 87971467575444)) (node (lf 55531042086981) (lf 1044926382142177288) (lf 55531042086981) (lf 55531042086981)) (lf 140203773485231) (lf 105561169854471)) (node (node (lf 127005338443943) (lf 1144019866924679232) (lf 127005338443943) (lf 127005338443943)) (node (lf 6375989319) (lf 1071965570347876414) (lf 6375989319) (lf 6375989319)) (lf 16577781975) (lf 7084387479601361141788))) (node (node (node (lf 92368641532038) (lf 918826691014000680) (lf 92368641532038) (lf 92368641532038)) (node (lf 16174686353) (lf 1008922871475208276) (lf 16174686353) (lf 16174686353)) (lf 69825364418591) (lf 3408231)) (node (node (lf 117108525670547) (lf 8634085131775761973300) (lf 117108525670547) (lf 117108525670547)) (node (lf 94905178124558541550600218) (lf 1103512761327796256) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 9076870067985174806694) (lf 92368305455144)) (node (node (lf 6509830175) (lf 9371999931821271629878) (lf 6509830175) (lf 6509830175)) (node (lf 127008023044291) (lf 1071984263790706696) (lf 127008023044291) (lf 127008023044291)) (lf 132507057856721) (lf 116554944118795)) (node (node (lf 92919941079177) (lf 1008911876358930496) (lf 92919941079177) (lf 92919941079177)) (node (lf 62128917192777) (lf 127557845958726) (lf 62128917192777) (lf 62128917192777)) (lf 140204243271902) (lf 8486367050803601473564))) (node (node (node (lf 13758472325) (lf 7084369478396991160372) (lf 13758472325) (lf 13758472325)) (node (lf 12282388627) (lf 1080990362460094566) (lf 12282388627) (lf 12282388627)) (lf 53332689952801) (lf 3424627)) (node (node (lf 118209782145171) (lf 1144013269855305780) (lf 118209782145171) (lf 118209782145171)) (node (lf 69823350956087) (lf 1103503968455868496) (lf 69823350956087) (lf 69823350956087)) (lf 131407411765419) (lf 864790093830291508)) (node (node (lf 8265006124671624773776) (lf 1035930175722291258) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13893214411) (lf 118757322637334) (lf 13893214411) (lf 13893214411)) (lf 111830139851395718072385586) (lf 1144042956669141003)) (node (node (lf 12550791339) (lf 1008918473160097864) (lf 12550791339) (lf 12550791339)) (lf 14295916739) (lf 3391773) (lf 8634031075386093895708))))) (node (node (node (node (node (lf 1204357) (lf 1053928082765594652) (lf 1204357) (lf 1204357)) (node (lf 129205167055019) (lf 112158239719496) (lf 129205167055019) (lf 129205167055019)) (lf 1728707) (lf 3227943)) (node (node (lf 1187975) (lf 9371765743541136310324) (lf 1187975) (lf 1187975)) (node (lf 3557187605) (lf 134701986570288) (lf 3557187605) (lf 3557187605)) (lf 123709622460577) (lf 3449251)) (node (node (lf 963870386419851398) (lf 7896044233139708969014) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362592305) (lf 16443572440) (lf 4362592305) (lf 4362592305)) (lf 1071985919098699946) (lf 963869285364187188)) (node (node (lf 2886000675) (lf 8855355991966666555450) (lf 2886000675) (lf 2886000675)) (node (lf 13893198019) (lf 7674737329858134196246) (lf 13893198019) (lf 13893198019)) (lf 2023651) (lf 7084306414808068325404))) (node (node (node (lf 4630618117) (lf 7527091329569755938856) (lf 4630618117) (lf 4630618117)) (node (lf 3288719403) (lf 123152013983816) (lf 3288719403) (lf 3288719403)) (lf 122610110881991) (lf 3293511)) (node (node (lf 3288473613) (lf 8486367063997741006900) (lf 3288473613) (lf 3288473613)) (node (lf 100617260679318) (lf 134705744805900) (lf 100617260679318) (lf 100617260679318)) (lf 15772442787) (lf 3473791)) (node (node (lf 12550660251) (lf 954863182198407222) (lf 12550660251) (lf 12550660251)) (node (lf 13624729795) (lf 7305586267904576503816) (lf 13624729795) (lf 13624729795)) (lf 132507192090831) (lf 1053942377423388726)) (node (node (lf 12148088997) (lf 9371999934020294885434) (lf 12148088997) (lf 12148088997)) (node (lf 112713566560397) (lf 118758396379174) (lf 112713566560397) (lf 112713566560397)) (lf 8121147495) (lf 8486313007608072929308))) (node (node (node (lf 1122439) (lf 954855485617012776) (lf 1122439) (lf 1122439)) (node (lf 11879702697) (lf 1144042956669141064) (lf 11879702697) (lf 11879702697)) (lf 14966939803) (lf 3375457)) (node (node (lf 10403094675) (lf 918833288083767348) (lf 10403094675) (lf 10403094675)) (node (lf 8120705077) (lf 134705744871444) (lf 8120705077) (lf 8120705077)) (lf 131407143526567) (lf 1008892087498440732)) (node (node (lf 4228128799) (lf 9371909859828724056118) (lf 4228128799) (lf 4228128799)) (node (lf 112163408068740) (lf 7453367386077380771848) (lf 112163408068740) (lf 112163408068740)) (lf 8855513644349823500462) (lf 112159514787912)) (node (node (lf 8486322021408760414342) (lf 9371864829330008408128) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16040730831) (lf 130856380121150) (lf 16040730831) (lf 16040730831)) (lf 1040507) (lf 837755299309240348))) (node (node (node (lf 1155211) (lf 8486466136592473571368) (lf 1155211) (lf 1155211)) (node (lf 8855301943827497287824) (lf 1035944470581657684) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 123710025162959) (lf 3441003)) (node (node (lf 117110136283269) (lf 1053941275965554740) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550815898) (lf 16443572286) (lf 12550815898) (lf 12550815898)) (lf 15638249640) (lf 1080956278874701864)) (node (node (lf 6510092321) (lf 7822284280641524072506) (lf 6510092321) (lf 6510092321)) (node (lf 1035945575865442438) (lf 5903633724897170210836) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1085498367919390896) (lf 1053965465221333003)) (node (node (lf 128104984289445) (lf 1080969471202197568) (lf 128104984289445) (lf 128104984289445)) (node (lf 132505178579089) (lf 127558248759390) (lf 132505178579089) (lf 132505178579089)) (lf 3195139) (lf 918820090991411228)))) (node (node (node (node (lf 1204359) (lf 810740296735686696) (lf 1204359) (lf 1204359)) (node (lf 11879669901) (lf 116554944118856) (lf 11879669901) (lf 11879669901)) (lf 1531287650685304852) (lf 3178801)) (node (node (lf 1302667) (lf 8264979113515059462196) (lf 1302667) (lf 1302667)) (node (lf 99517816152213) (lf 1103496267042521096) (lf 99517816152213) (lf 99517816152213)) (lf 1013431976446263456) (lf 3219847)) (node (node (lf 2214780937) (lf 9371783759039157452854) (lf 2214780937) (lf 2214780937)) (node (lf 4362477601) (lf 127558247997534) (lf 4362477601) (lf 4362477601)) (lf 16175177933) (lf 1053941275965161479)) (node (node (lf 15235063971) (lf 8855392020763685584954) (lf 15235063971) (lf 15235063971)) (node (lf 1679437) (lf 127557845565462) (lf 1679437) (lf 1679437)) (lf 1859763) (lf 756690506016423964))) (node (node (node (lf 11074084997) (lf 7084387486198430908456) (lf 11074084997) (lf 11074084997)) (node (lf 7449468971) (lf 1144037459110920264) (lf 7449468971) (lf 7449468971)) (lf 9076798002144061571270) (lf 3490121)) (node (node (lf 5436219409) (lf 9371810779537410097204) (lf 5436219409) (lf 5436219409)) (node (lf 135252212498582) (lf 720657312494387220) (lf 135252212498582) (lf 135252212498582)) (lf 13134604253569890156580) (lf 9060515851)) (node (node (lf 10477894764999764770828) (lf 1053942375476953142) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15235375299) (lf 720650711330979848) (lf 15235375299) (lf 15235375299)) (lf 132507192058031) (lf 100064887242806)) (node (node (lf 810740302977712260) (lf 963875879145504832) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1062963875027697804) (lf 1071984265803972646) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 8523800663) (lf 6863008536317934354460))) (node (node (node (lf 4899020805) (lf 92367030386728) (lf 4899020805) (lf 4899020805)) (node (lf 132503030849705) (lf 954875279242330188) (lf 132503030849705) (lf 132503030849705)) (lf 14899822746) (lf 3514795)) (node (node (lf 12013756563) (lf 8634031088580233429044) (lf 12013756563) (lf 12013756563)) (node (lf 532521) (lf 134704671146006) (lf 532521) (lf 532521)) (lf 131407143297191) (lf 1053928081825431563)) (node (node (lf 10805829787) (lf 1080963973644058678) (lf 10805829787) (lf 10805829787)) (node (lf 1630279) (lf 972886380290555912) (lf 1630279) (lf 1630279)) (lf 1974385) (lf 128652189450312)) (node (node (lf 2751782949) (lf 8855392024062220468288) (lf 2751782949) (lf 2751782949)) (node (lf 14966972615) (lf 1044946177378304068) (lf 14966972615) (lf 14966972615)) (lf 208915397509180) (lf 9371783744745506291740))) (node (node (node (lf 1155085) (lf 92367030616104) (lf 1155085) (lf 1155085)) (node (lf 3959873587) (lf 1053959968602800214) (lf 3959873587) (lf 3959873587)) (lf 14967038159) (lf 3408241)) (node (node (lf 954862087049461892) (lf 8634112153373526245428) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4094124085) (lf 1103503967650562116) (lf 4094124085) (lf 4094124085)) (lf 13355992209000575549514) (lf 92368305848360)) (node (node (lf 106113677893777) (lf 864793391090106426) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535120437257) (lf 1044943975133790228) (lf 44535120437257) (lf 44535120437257)) (lf 1007735) (lf 139647037456484)) (node (node (lf 8560081976655523119240) (lf 1035933475465379904) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1080978823360118928) (lf 3383707) (lf 1053928081825792028)))) (node (node (node (node (lf 1335435) (lf 810740298614734888) (lf 1335435) (lf 1335435)) (node (lf 15906250917) (lf 116556286296136) (lf 15906250917) (lf 15906250917)) (lf 1098997070630109380) (lf 3391803)) (node (node (lf 1433735) (lf 837768494790950964) (lf 1433735) (lf 1433735)) (node (lf 134152566636692) (lf 1103464381473275916) (lf 134152566636692) (lf 134152566636692)) (lf 7181475939) (lf 3441021)) (node (node (lf 172041) (lf 7896071254737473241142) (lf 172041) (lf 172041)) (node (lf 12953452704) (lf 7674476113383164837896) (lf 12953452704) (lf 12953452704)) (lf 62129856929895) (lf 1080962875676033076)) (node (node (lf 12013887651) (lf 8634085135074296856634) (lf 12013887651) (lf 12013887651)) (node (lf 44535388872717) (lf 118757993725984) (lf 44535388872717) (lf 44535388872717)) (lf 991349) (lf 9371702679952213475356))) (node (node (node (lf 11074183301) (lf 9371783751342576058408) (lf 11074183301) (lf 11074183301)) (node (lf 16040468655) (lf 8053882952) (lf 16040468655) (lf 16040468655)) (lf 9076798002144061472918) (lf 3490125)) (node (node (lf 14026940557) (lf 1008905279020531764) (lf 14026940557) (lf 14026940557)) (node (lf 8120623157) (lf 134700107022356) (lf 8120623157) (lf 8120623157)) (lf 13208400242012121219142) (lf 810733704162213916)) (node (node (lf 88521223397525) (lf 8633995060882726027318) (lf 88521223397525) (lf 88521223397525)) (node (lf 55530505183301) (lf 972865489569316872) (lf 55530505183301) (lf 55530505183301)) (lf 131407411994831) (lf 102263910498362)) (node (node (lf 88859811084653856798556166) (lf 1053947873035092032) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6376005711) (lf 127557845729322) (lf 6376005711) (lf 6376005711)) (lf 17114783975) (lf 819740900799725596))) (node (node (node (lf 79174032212100) (lf 918826689671823400) (lf 79174032212100) (lf 79174032212100)) (node (lf 16174686377) (lf 1053954471044661324) (lf 16174686377) (lf 16174686377)) (lf 69825498701911) (lf 3457381)) (node (node (lf 5704687637) (lf 963869284357554228) (lf 5704687637) (lf 5704687637)) (node (lf 34638576050203) (lf 134704671227936) (lf 34638576050203) (lf 34638576050203)) (lf 8781695141208057757862) (lf 1144000076319801372)) (node (node (lf 14966579355) (lf 9371981917422762115126) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821735768159698950) (lf 972891877848776712) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 132507192107217) (lf 112159515148364)) (node (node (lf 2751766537) (lf 8634040102376557953088) (lf 2751766537) (lf 2751766537)) (node (lf 53331750395977) (lf 1071984267817238596) (lf 53331750395977) (lf 53331750395977)) (lf 14093884496544902529086) (lf 7896071240443822080028))) (node (node (node (lf 112710479126669) (lf 9371999924124690235432) (lf 112710479126669) (lf 112710479126669)) (node (lf 12148170899) (lf 126451891093604) (lf 12148170899) (lf 12148170899)) (lf 17114587295) (lf 3506545)) (node (node (lf 5838659603) (lf 1053941276905127988) (lf 5838659603) (lf 5838659603)) (node (lf 4094074909) (lf 118760812798026) (lf 4094074909) (lf 4094074909)) (lf 131407546245323) (lf 864790088797028359)) (node (node (lf 864779649745649808) (lf 963872580610621498) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12175202411205714526218) (lf 972865490508840982) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1007699) (lf 1080992562489983082)) (node (node (lf 10994520702000933650442) (lf 1144019866925072448) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 5839167571) (lf 3211535) (lf 918820093944234012)))) (node (node (node (node (lf 1597603) (lf 810740299956912168) (lf 1597603) (lf 1597603)) (node (lf 129754184630412) (lf 1053959967663112264) (lf 129754184630412) (lf 129754184630412)) (lf 1098997070629994644) (lf 3244351)) (node (node (lf 1695919) (lf 7822284277342989189172) (lf 1695919) (lf 1695919)) (node (lf 4228309015) (lf 1103478675124649996) (lf 4228309015) (lf 4228309015)) (lf 15772475619) (lf 3359103)) (node (node (lf 10671595675) (lf 8855301946572114755638) (lf 10671595675) (lf 10671595675)) (node (lf 13356277955) (lf 1044916486537379848) (lf 13356277955) (lf 13356277955)) (lf 69826572574767) (lf 864791193073483830)) (node (node (lf 10773132748219717271556) (lf 102262635266106) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1495237412451287052) (lf 1044926384021225508) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2007253) (lf 7527082315773431414812))) (node (node (node (lf 73735) (lf 864783494143279144) (lf 73735) (lf 73735)) (node (lf 1450033) (lf 126451891093576) (lf 1450033) (lf 1450033)) (lf 123159866687700) (lf 3490133)) (node (node (lf 11879587985) (lf 1080962874132201524) (lf 11879587985) (lf 11879587985)) (node (lf 8120623145) (lf 936830094608564244) (lf 8120623145) (lf 8120623145)) (lf 131407277777063) (lf 85771235688476)) (node (node (lf 87971467575436) (lf 9371900852629469298742) (lf 87971467575436) (lf 87971467575436)) (node (lf 117111747289283) (lf 1044928581165465608) (lf 117111747289283) (lf 117111747289283)) (lf 140203773452495) (lf 105562176946240)) (node (node (lf 127005875314855) (lf 7822338327135587500096) (lf 127005875314855) (lf 127005875314855)) (node (lf 7449862223) (lf 127556905418814) (lf 7449862223) (lf 7449862223)) (lf 16577781943) (lf 837755297430192156))) (node (node (node (lf 106507) (lf 9371864816135868874792) (lf 106507) (lf 106507)) (node (lf 106114751733905) (lf 8634085149367948017748) (lf 106114751733905) (lf 106114751733905)) (lf 15101321431) (lf 3424615)) (node (node (lf 117110136283283) (lf 8855446060660679245876) (lf 117110136283283) (lf 117110136283283)) (node (lf 94905178115550791936065562) (lf 1103496269726875696) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 132506789404841) (lf 918826692289069096)) (node (node (lf 4362346525) (lf 1080963974181027894) (lf 4362346525) (lf 4362346525)) (node (lf 127008023109831) (lf 7231799293808627335180) (lf 127008023109831) (lf 127008023109831)) (lf 132507057660081) (lf 1053958870097805396)) (node (node (lf 97318121824393) (lf 8634085138372831739968) (lf 97318121824393) (lf 97318121824393)) (node (lf 123709085573325) (lf 1044957172628963398) (lf 123709085573325) (lf 123709085573325)) (lf 17114775790) (lf 8633941003393546321948))) (node (node (node (lf 13758603405) (lf 819754093060210740) (lf 13758603405) (lf 13758603405)) (node (lf 12550824099) (lf 1144040757646000230) (lf 12550824099) (lf 12550824099)) (lf 193520556818512) (lf 3252619)) (node (node (lf 118209782210711) (lf 7084387493895012302902) (lf 118209782210711) (lf 118209782210711)) (node (lf 69823216705591) (lf 134705745363024) (lf 69823216705591) (lf 69823216705591)) (lf 1071986469458690250) (lf 98965106786356)) (node (node (lf 1008911880453079184) (lf 1053944574500208698) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 129206509478091) (lf 7305793441184017317910) (lf 129206509478091) (lf 129206509478091)) (lf 2023669) (lf 131950724448368)) (node (node (lf 15772016811) (lf 112156897542216) (lf 15772016811) (lf 15772016811)) (lf 14295916691) (lf 3490077) (lf 954848890963263516))))))
set_option maxRecDepth 524288 in
private def p21830 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32ce12d8566996309b416f4caf81ca0a5a656c6850ccd32ae1298312873b0f6c1ce413382c604ca654c3c507d20282653c497095d329628685d09947019c05980a09943127c27f402b80560202237c46f193f10042254c9d82aa03340954c9b8a260ec264cc5b90bbd325e200845f08953256063814f026e04aa606c57f0ba1132e2538c0c898b1314265859299270cac19485929923291416989b6991f02ec30a4c8d87f2105a645c5310bb932261388290990f16e423485e0990b05640804c838a161412640c5250a0531fe10b85d098fb03ac07980c9052131ee24f850498f302ec02b431b86360d4a63bc527014131d628785d098e71434110434580760d12638c69d069131be284850498db0f3c1b0455d8aba1742635c01f068d313618f834698630c7c1a446a18a1a087a34ec3250646164a34dc5b908d21772322c6450ba91a5e326847e8d2b03041f6468787b20e6433ec6370d3100be0178056855f040c2e082a8854f0a9c2c582ae814f017c053407380be01ca33ac5c70d2d18560168056886310c42194059808e016227ac5cb0c2913ce2e38c4c89e3171c61844ef8b9213ca257c5c909e90dde2e484f086ab172427741f98b3212ba0dac0430369018e03181f8808b01141aa407180be01c21a9c04506a50d5e022835680cb01941bb465f87b60e62209c59b082510462cd8410881f166c207437980ca0de22eac5c70ba90b662e582d885c3172c17042df8b960b7a16ec5cb05b90b6e2e582da881b166c20645d78b8e175a258c599096112ae2cc84aa895b166425646558d0e19f2327c6870cbd18ae343862a8c6b1a1c32a46218d2a18d22fec6950bf91876310861c8c031884300464d8c9e193231fc64f0c7d18de32786368c5f193c31745ff8c9e17fa334c6750cd1198633a86608c5b19d431646578cea195a2bec6a10af9198e35086628cb71a8432d45cf8d3a173a34cc69b0b9d19e634c85ce8afb19e42be4c638096318a2ecc5c70bb1306e01b8c1a97ff01345ff42958b420a520e1c04b03850e36036838c8393012c0e441c78096071a0e2c04b0389082e035820a8833167c20c4363809a0d8a080c0490201041e024810680bb011c02e408180ce0202082c0490209040e0248102883f167c20f441b8b3e106a20bc59f082d10762cf841c8527168414942978b420a5a095c06902550d96026836486cf01341b34361809a0d8260bc5a1182d304e1938c128c2702f43094beb80962faa629c15118a301246294c0d894a0082600c50b0ba11846289821c81070a74041460d8c221832347c02f181919fe28983aa8c3f11e4303c40108a1052e29285e2810708c4021814b01063144303867f0c3d079601781e48be300c460040a7814e183a0e6c1cd0c1d016626f805880e717c40394631890a10d2311c6230d1e18c262ac06b0466028233dc25d0141179e025823501410c0628b8a4685af1a5433d857c81070b5c18040018002020c62a85e698d301240ac8429020517c62f880828bef17dc0414c4f8096313a0fbc06303ed185e34a861698cf03644e64c6582b60c52631c23503850156044809500a9318628a84dc989f08d462746858d0e1a1231dc6950c7517662d784570bb1310601580b100ad185613782ff05b517be2f786148d3f1a8434f8c4098bf00bc02d4c5d878e0282346c02d00b5182e346860a98b71a8430a45f38d1e17ca5fdc57d0b9e2fec33c46978bb219162e78bfb0d3d189e0c784ac8c4b1a5c2e745f582e60c620c3c043030d17c62fa868d0be1182633f8624836f18243228626830f061c0db4c09805a3032309c02f1811091612280828c231a3c3084055805a01522fcc06d078202822f4c0ab061e183a122c5f9048a17a430946058d1a181262cc04700a9315e059831898ab1a3c2fb4c53818a0402332c6950cc931460c381b48c1f090c041860f0d1a17d2627c1890385016e023805a8ce71a9c2a985ed8bda19ca626c5a50bae2fce5f985c4989714ac2ef4c2387ba308a0c9c193032a164a624c59f0ba130ee1308c3a988f05842404c4580ee0eca621c5a70b8931062d28c2c987f17142cb8c3d8bd61a0a61bc5a1186d30ee0ad83188bdf17bc348c6910b9d30e6349847e986f09c41494c3589021a4e32485eb8bd61a4c2e74c2f985e1202619c18d004130c62d885d8985f18ec34a8648985b171c2ec467d8cfa15f231ec6870c7930ae0b984908c831a843204c2984ca09440504c27803600742544c258a160e141d54c238b8a308623f83f38d0a1a1c32543eb87d602341f94c1f8b360fdc2064c1d800e00741a24c1b851e032407442918b420a4260cc08d013a05e260bc273052102660498099004130562cc84b1031f173c32a86870d2d06360c6818f0b2510c62de8431009a0f241b14c13809a0f241b04c11817205440bb4c0f8b0e16342194c0d8172015e023805683030314075417b830202240bd4c0b878a0fc20f2c0470176079402c4c09808e07a402c4c078b6e1382602c2370a9510de21b85890861300e21984310b7a0f0c026831f06c5300602380bd00ad2ffe1e1836097fb160c2e84bfb8d421a425fcc6830ca71a543294bf78b062fd628985d097e71a045f8c6a10d3d2fbe5f782ed05ea1f2a5f7c7e105e225b25f6c3fd07fe00825f5c191047207222e2c5970b8929461ec83dd14a1) (ReplayFast.packedGroup 6 0x2ba42e84dcf8b5a373a702c0bd0c292f361ea8bcc9bab14346ea4b5396a62f726d4c2d31b51365e2cf8d969c0705440814d37847a34da700c4df06c537fe1c683fb064210726fec123089d37ee09182eb889a16441754df987a608ec0504df787b611fa6fac59d0b960bbc33c4df38b160b926f8c173091937be2c582e69bdb09e41544deb81ae34a26f4c5a90b89379e6c28c529bcb006c00381ae9bc7163c26c4c4f84e60b9a0edc1db189d37861e6823b09fa151a6efc4711a412dee5bd82ed05e21f526a0c33d1a812c765b38b2b021a2c725e6c36d17990c0651d8301148128ee28d85191475295616982cd113508b65ad822d17b9211619e833b108906d6533833d14a9060e39785528163060c11881b4805702c40154ddd87f611326edc15701e537662c9869d1baf128c0104bf38b4a2fcc2ea45458a1612941c184fe8a87150c04f85449bab081410e4b69963a044c5b440318062015a349c6930905374e02680490b06167c2bf843908792f365e6836f17b537462228443166b0fe420e4b3396622cd41b48b3296530da45944dcf8a3612da26dc4db06e12d4e1b58bd4845b0db45f14187845a061a58bc5110ba1004e00980030b3e0d221cacb53072a2c5a6e6c1231b7d372e2c685870869136e317868a89af136c2c384d69b930e1427f4dc78a2601fc1d94065863a01926e2c2f902c603645b54b21892a12aa58cc11116312c6e590810d16352d9e08c811702262d9a6e1cd8919c537060258049054d36fe13c82e69b7b00c402d4dbb81320d8a6dcc537093e134a6dbc5bb0bbd36d60c981c29b67100c6d8c32f0b2536be064800904ea03a26d6c087010a0c8401c80209b570df42374da9859e0b1440f4da78b422fd26d2c2d3123d368e0ba8da187ca123227dc3cd09f60cbc1c64d9f8cf219a41aa4d9d8d06194c2554d9b8a5636662db85dc9b2f0fe46cac5c10b25364e19d8d91892e12aa6c7c5bb0bc13636200844b1a3210e26c5c3370955362619d8d04881715e420581f89b0f0e141d84399873218dc32c4d858b8210ba68ac51918f7125c68a8354972309dc06f82948cfb19f432f472b8a2e12741aa46e78232120a372c51300fe087a371c06d00d631ea370c23f0aa51b6e6b884e31ae21b9c0488017038635c46ab806d00ce01ac39582d50db61b8c28685050dc2087c1108503092608fc0cd85150aa61cbc25646e38dc6024c04886e50a8e145c5c882a1175d1cbe31a86708e571cbc15e86ee8dcf1dfc39582bf0dcd009601280729b07019c03582531b03069c10d4c4b8b6e312a5b1c3d90aa12d7e6c08b6307222d7a6c0c393072a2e0a6bfcd0f1a5135ce0368067003200142858d729afb14542f14c818a1232026bdc33d095530560cd8c149af318fc2064d7780da01a42274d758a0a141c284854a9ad7143c6b54d7386920ec26b8c06700d6096c6b04d6f887633ca6b6c5cf0c0204d26b5c06d00ce0f8c1d74d69892e12b2382c06d00d2118c22746c380da01a46b246b78d6e035406987048d6f1adc06b86c29acf019c034813e9acb0fec2284d638cf217b42a84d618a22087a6afc6790cae12aa6aec66906ed114e0368069080211c42294c8180da01ac6404d5b834e08820f2c1e5063135661f883ae8c0f01b403486069aaf005404781009aab17b433c4d5399be18926a8cd0f0819353e29285669a9b165c2e286831a97194c2f585750959352611c81910389214e11a818903b607120ccc86110a60cdc4234197832e06642c9435787760c741ab862306f1175e2d685d69a8f02fc0a980a0974b00741218bed01d52d066a38b4103a62e926a3c1d103b22cf234fc69f0d0135165f48bad096a2f7269dc0491a75350e2008ce09a83125c0fc4d3f8aa634f62f686889a77013421b4d39806e03ba69bc4cf0391183601d8020848712842df8592844f01e410f41f7844e090c30681f69a6b0f3c1b34d1987923462699c3771a6307d41724d2f84f20b92696c07f02852dee3e182f512cd0a7e14f8b7a9a5712542564d2987ee103a693c4950a3612b425c8d258cb61942352c3f70d4930be1fb8457185e103a354c4810c9a1aa2352c5d9081e18f43524d238b160a4a690c401089903ce063812a81db03cc00380ec9a3f14642eb4d1d8cd233a268dc5090ba1346619383629a2f0fec20b4d158956344e31a8666869b00e41a343438686002c1a64d118cf217b42aa4d0f8c7e1a62686c3fb0831342e1c28c969a13066c14b4d0784e60baa682c63b0ca612ac2bc840c9a070fec20e42dd85f60b72680c2730529333e03f8cce99ff09cc1494cfd80fe048c0a04cfb8d22198c2774cf98b820aaa20dc3f9083533de31e841299eb19e433484ae99e70fe420c4cf184e20a52677c5a10ba133b62078ceb8c7e1a2c2e24ce98a3213ba673c173062933961c2844a99c7192423f4ce18246113266fc63d081d33762d08ca499b716942e24cd98d06171266bc1a719113356071841c99a7198c3484cd1881e10340688333199f050c1d9815b07aa120a666c3fb089519ee2c4844a8497092c33d4ccb8a6614c40508cc507d21232664c5b90bc1331e29980a0998b05c40b580a09987039414a4cc18b12178265fc6850b8932f623185e08bf70b7c62d85fa9977048c1734cb98d2209b462d82de987b30f42e24cb7840a0b9265ac27305c9)) (q (ReplayFast.packedGroup 6 0x316c32347a185de0bdc3e447998b8e17ac3b7c68319b51c5e2e786790c3a19a438b476b9a2612b23b2c2f310091d8e17b82f30fbd1d6e1208d108eb3172440286790ede34743b547258586218237cc7e10f8d1b063f087c88d7b2b7444482f10f351ace3f089a48d2f229417a87a48c271b2440286cc8bf717ec17b82f30fa917ee3d082f5113d158646688cf0ab7166440243b785ee2012114c7a905ea22a2054c0a90df20bd435940a985ee0bcc35e4013808611241be8381071e004c0a680a907460edc6068041826a0fc40a680f1193a089403983d50bf60fc410785d104520d8421e80410446062c105823b0aca184c58e40418b02158412b855b09aa316402080d31a8a1fea300c59d0fc2259a2fdcb7b152223343d0889f0b320ef60b18692876f004c0a680a907460df40218381181a08c609a83f107aa05340788c9d0892089411885d1045210f406b8ac0845317442c0820f0872363411485610ab61352114c223031606bc1058e01045108c61ba81f50bc21bdc2e88add0b3608c40b187ad0f321e943ce83a785f60cec571423195221a4a114c23b0ac9089612d8312841f064411c820a839b178c2f085b71bc105f662a814f0629010654a8aab0082009a0a6c009000e082c04d812a826b022c044820b003604aa078c0c701e1049615d88828153010c1d983810691025633c86910cd2316c38b82dd115101ce0a7817c8027010c224837d070207d4036838f02520b8c10085d10afe178400981fd0042028c01180950186030405e83e7007f088c56781a909d62b6c5738b0d154e2b845498b11029208a401f83bf00e502561d9803b044602fc12e825509d60252052caa3154a11f454d409595b62c3423e8afe802715fc1ba838f00060124025804d01e20ac421c801307aa0e8c0548095009a012c023803d024a009c06c86d3056e1ae2013cac3156e2ae45598abb151a05340138231077a02940394125809601245508a95152e2a7406c82a30d7102a6385871d0e221c1c24b84af08ae1a5c335401380260eca04ac763056e1c92012cac3157a2adc5598a8d076e02a40a682310049010e1be838100de084c10783a7074a01f403c8095008502b60a2859d015a167409a8125155e1f120a2c88f11b61e8c548875b11b9010e036811b03ea0dd42e88595026607f43008043015b17ec3f089888087046c099859503ea0c4c2bd804301b21f843e24043815a026c112823b047203cc0be8ac915662ac45618abd156e2ad455683bf0086053405781cc815b082c050801b032205140a780f115662ab45588ac3157a2adc55a8043046202b41db81cd8616073209ac801132e0bdc09a4601911e236c3d18a910d8223720fec1fd024e0282099c7650e121b1c3ac81258b922b5a04ac20f00de112404a812503ea0dd4099875e8bf70bbc17b87c28a9b17242ce86910fc2198c4c98ce9131d04ce2ce8c9d00da046c0fa83750ba20c4c2bf857b0bc217ec2e480590b9e1f2c3f086010266259a02cc57f0bc2159c2b5823b0a9a082c02c84bd002210e4050843d029e2b4c54745fb8af626343fe89cd04da17ec09947bd8b3a2abc4c6475f919a1e8444688cf15221d6e2cc86c1892e0bc467a412583ea01b41ba812904020084067c75f0d821c0c17b859d100a1d6a04ac59b041e01bc08d81f506ea033c04a8129018e0494189817d0af61ef23e7c7cd056e1eba3e5c5c90fc21a443e587cf0cc633a2557c2ef0fc1025607880948f7b1ef43f087c90f8e20162e4849719e91f862e58cb88f7b036456b8ac5157e11f4557457b85de0bdc17987bc85bf0b1c4024245858e201a0a3c7df12d604d606c826d0bf604d204ac59b0892046c0fa806d06ea17442c2857f0bc2051c18982450256327404a814f004206441588ad50b921f84179869115ae316c33184af0af6125c16f87c68fc3172456b87e10fca1ef467486691be92b5e2cd82f701b235b256acad5058e26944038dc512b52b564f88acd856e2472122c06d04892a3e5668ad5021e2a3a567c23b0a91051e2bf85e10ad6159c11d854d097a0c4c122812b193a053c21c843d028d09161008127004205f46e9814795a62be2067c20f089207d41ba8147003604a406680cf041608ec11c82448dff1e6c457888911560bc437f4717895e15ec24b82df112109162cd85d10ace178c2bf82b106262b3a0a3c20f028e091438b42dd91260b7447c4a918b96172444947178ba2159c2f18a910afe16142cd81f500da0dd418b8717004206441008c9d05622b3e37b8add15fa2b3c2f5868315ad2b7617a82ed0f312b5e66d82bb110d2b4e56b847d16092b3e5818ae48e2f1acc38886f90e2e1c740b1851915b9091610782451523053c189817c848b08ec03682448a9f172467d42458ba215fc2f085490a9a15ac02c84bd0a9e09140508155087210f45488113159d153e569847d15dd051e107806d15d2051c2a7814f025607f412280a099a7224c17887a896071eac178889695fb171c2e488f895cb23f447d88f715bf171c37fccd319d11bde45688a9114a22bc66d8497195a12ba2a7c5d1062e178c56a8ae515be2bf4581830b0ba622ba0a3cae9041e08ec0a3814f048a328a0a3c23b028d0916385833b0dfd051e2e883170afe2b545728adf15fa17841858147015608a42a488af0dee153c22c824495d3) (q (ReplayFast.packedGroup 6 0x201416f87da848b09143ef461b892a357a30cc3dd0d25180633785508bdf12743ea45d58b5a146c2ea4133833604ca2b0c3dd1179153e17b82f30fc9153628c8521147913be0108281095f10142c943a7892e12bc25542e38676341434142d180760d220fdc9cd100a272a0a2c5fb0ac1009e60685e0801f01b41c0837d001e01fc01286c500860b7408d8121023e0a6c04b8011802201fc03680270bde16740fa806d06ea066c0c5820b0a9a08ec0d48aaf0289009e036801100fe07ec1198c5504160f9401341fb80fe07d4111818b0a9a06a401d82e31b8e268c4b5883307aa17441208a8705a1025e036838106fa01fc36282dd0242009404b81fb044505162ce81450bca18042dd85b7074e0bcc41782bf11fd0e9e402854f133a145c4cc4145828a0bcc4b8896d074e25a2171c59d155d0b462ce89a312d620cc179875a812f0a6c036838106fa01fc36282dd023e010c008802518aa02fc0618d2d0766034404b83330b3a046c0fa8375039a0b4417782e30c3232c2168c2d109de051417989710a3225b20a2c59d100a051456f899c89df13bc67b86668c0316744cf876512dd025e199811b03ea025c30082ef0c3632c230cccf70c31186e30c863d08261ef2300c2c712d50a6e036838100fe1b1414d82dc8bdf088c1198c55198a368216ec141089a102416e8223031600dc2a642dd8466082c00480ee8537010c01286c506fa0e0408d811f039a01fc0fa82dd0c02088c14d85ee8c03004403f823318aa082c06180278012009a2f7c1f506ea066c02386cd0bde0bb445583a7114917be44a8891074f33a424b876a85bb2a4446788a91126166c17685ef05b907ee0c5820b0a9a022c0fd40438d8a00441be838100da010c0b7816918aa0c4a04bc59d134a0bbc3594043802201fc6968043027d00460088097041507ee01d83f11b8d010e090811f074e07ec11980430a990e9e10580a103160b0e12c8222808700dc111402580fe0df41c081f500da0dd436286c10236048408f80250d8e082c2a68233044606a418980430586167416882ef100a1c9430042d18b3a262c3b289668587223444f82ed0ac1010e46789cd0586218a012c06d07020df4362807f03ea0dd408d8121023e1b1c105854d046608ec1118037035200ec6e383e30bc60c4c2e8802500860b42012c0250dee23e444988bd074e239a021c04305de0bcc41782cb12dd010e2cd88050c8e32c430d864d199e010a323c969058e267a012cdc707aa34b40ad86c9004a0bbc6588647199d1b264d38997134a16942e283f309050b4636486f705da202c16888968d9b22bc17688988d932a442cd8716895f344c25746c78022062c12582228d8b048c360cbf708991ae61a884b68cab336c2e285a911b1011e40280470a9d184e19d8c1e801f003c22445959476290a2a6c20b012e0082224cbfd08990ede28c84f285c720145308adf14c90ac617b82f30fc60adc3d8426b858e2b3212ec9f10566256a0bec2c713ad02564f982c71505011e476851911d1004e3d682f5115d003e0098003812a000c0a680f106ea07d408d8c9d041e0df4007813502fa2b3c2e885850afe0ac402382ef05ee1f3a023c59d008e201437c8145010e03642a641458b3a1f844d040478b3a1b04023808701b21f844c6408795862adc2e98ac8808f16743f089a6800702541be838103ea01b41ba85d10afe17840a28087159e000c1008129008d000e00180a9019e03c412e4087828a0804094838100da0f8c246826b010e01e405e802084d7049c0bb41458ba215fc2f082e3012a11241be81f500da0dd46d181fd00060124025804d01e20ac421c8145159e1674067825d0b9a0bdc36686c90dae1b4436986c50d72125c67485a507ee09ac32a866684bb012c2c0857f009a13742ce87590c261ddc3bd877301b2146c564414587c61104244409582360df40fa837504ba04d40a2817d001e025214dc5970b36234214cc51b0bad0256548875f012a166c56e86ff0451025654885610b360252007c13507c612340a7812b0036003c1058c550476159a0bec37d00da178c0e6823b07c6082c2468011029e02820a2c37d04ba04d422481f506ea17442c2857f0bc205140be831284bb11241be838103ea01b41ba812905c608042e8857f0bc20514023c1fd00420f9403c848d076602fc023414595fa15fc2ca80490096013438587110e321c0c38e82b10872125c2d286f30e0e12bc1fb86670caa0a6c14c8aca826708fc11140bd87ce0974051c3b3008f00ec111403f807e00f617b82f30fb1009653982c713bd008e46d87a311ba228c2cc849705ea1f52009c0130046046c0fa8375028a00f4012403f807e010e53882c713b900fe2ce8804804b00942ce87e1132d00f617782f70f89009e1a483b2804b167440287e11329008e00981f506ea17442ca857f0bc2008c4658a5d0ff20edc52f4023840204a4009804306fa0e04036838f004a0e8c01381fd0042028c06180c1017a0f9c011803e804f046c001803d008e012c02687090d8e04cc07880d9004d009610081290026010c1be838100da0dd41c783b3066600940fe80211b5a00ec111825d04aa13ac3fd80d7158d1fee46d88dd11c6345446f40258236000c01e804700961c24363813301e2036401247d58b9233d23e5c2c714c51f0e1638a688c8f) (ReplayFast.packedGroup 6 0x23a60cd8c1691cb1a741a34801867a2002011c5990045112619e844891c708f46da48df8246313a395c3750e550fb604e83ec91b70d445ee48a5914a11fa3fcc4030ff123662018592919718f446548cd861219d2465c40f01a20a4a452c64d0ced22562e385c91505224e1e5838c912316a46758c1e911f1a2433084b8911b0f5422a847e90fb14542ee486388e2350a430cc53180520be52a88c1058a26ea402c06700da02140498d5890030fdc118447d97c62e7423e8be68ffb01a417347fb8b4a16ac2d389568fab127428b83768f97221415c88ac8f8716ac61f47a589b2134c0de85488efb09cc07282928ee3110c20b476f85ce0ba4035827e8edb01a403582e885030214047817f1acd09fe13f828100410506034806702811d9e2d585a9122d1d76162875c8ec337bc2f0475d859a0ad44904745827a0504059817e8e770ec405b83f08e6b08ec2ef473386420e3238cc49d0a4234ca386c16f062d1bee28d85508def136426a83d106c11bd6010827f1bb11b3e22b8c468d970d446e746c58b4a16ac4ae46bb820210e2001c0030d6b167c58b46b18b7e128c2c946af859a1c62356c3d708fd1aae5fc85c48d2f167c63a466b8b1e0b921a6c3fb0699191e2de8592869b105c6868321069918de160887c8bdf16fc6ec45d387f600ec01b841c8b3b1444659455b9842336a254c257044511261d38d90881b0cec6c983a79af219621cfc33d0676280a1c7c33b08190c2e16988ae85bf0c8416842dd867a3412143c28717f5000e288800280b3016432c42b1824e3304226429b893a148435c426b87aa1a4a130c2610625098e0b3869284bb16fc156424588023612118c59b1aa107f62cd86990c7e37aa0fdc3e3091900460df8010839b0354209419d87c612220a6c3e30ac5051e131824f014105161968db0826b0cd445e4125867a033a078c49d0a420d52067c4970b92357a008c5bf1bd9000e0018010817b02dc04040ad89562fe466d40a98b52276a051cd050edd025619784a880e71024094844c80b318fc2094003844a000a020c3c10719000e0fa8003004e0dd402c8d9b1b1e01041588d9b008201cc2ad825d0ab609aa039cd9b0082028c2ce80bc80830514020809504521a5c653866700e618d417a8d91067a227204ac59b012a156c092409591ce17bc472405983ea009c1ba80590b3a02a402c81f50006009c1ba809504520bcc17b87db0fa6329c19e86670cd618d431b8d41073e066c0ce806f0446095c3c3409580b207d4001802706ea02b42ad80cf067a025406c8244812b1674209863f0d32171c04a40cf94ae0b1c4e040ad80b207d40138375015902f62f78a77058e278a056c0a30b3a17243ea86990af218fc20780d905bd02a62fd81fb0f96156c3e140a59a1e104a051c9e5058e29e204bc33d183d01661ba8003004e07d40a2859b00821bdc02c822905ea01ca02cc0590f3223e2039c79f0f4a0cf41d3406184f2090a02fc45718690166402879911d9011e19383c90719010e2e485ea808323ac360855b11ed009e0918448804b37cc2f0400380060042011c5c9092e189a008c5d10b0a0b92007c5c9092e367a001c00300fe003c030806d07020df401286c500860a6c04b82dd0242047c008400380060dd40fa800f00c2008c02f80ad004e0e941d1837d07020e3c2e885830afe2a641188040804f000c011800f03ea0dd4013805900e6011c2ce80a3100a1dc456f876c81470bdc17786ba808f1ad402382f10de901ce030805f0efa1c4c36787610b8e2b5a02cc1cd004f0dd40fa800f00c2008c02f80ad06fa01b402c802708920dd40fa806100be02b409a814d01e201cc05280a90af6028c2ce88050eb9028e2bd859b100a1b2c3b8873b01461cca054c6fb0e1a2b742ad40a580c2017c3be870b0e261b3c3b081470e6a028e0b180d905f62daa02cc5d104b6160c2268135193a053402c40238046000e001844880471124094837d07020804007805f03ea01b41ba8023074a17442bf8aa51542178405180a9004207f405e80c101862b3c54d8a9f15520c2c2e9874481470df40fa806d06ea033c0fe80c1007f030c18b4023889204a41be83810402003c0fa806d06ea028c054802103fa01f41d9803b044602fc2e8805f014a1d9c01f802281531abc35880a90ab5028e224812906fa0e04100800f03ea01b41ba80cf004207f403e82590145033e35886ad019e191c35544379bce10da3fcc5b90b251f961e083f08fc316f426e47d98ace095c27347cf85e21e723e2c06d17da105c20c832101ba00823b1c1610d250fce24083f30b8908a63b182288f4f1e9c44582ed11351ef61a08cd48f5b199c31a8d90808f011c2ad859711d51e9e17982ef12c5049609288a88f4701e41d947a1801606ba3bdc2d311ed1dde4f382bb129d1dce16289f68ed7279415d894c8ecb0b144f8475f88060082336c6630cd91d6e00e800b01dd1d6608d81408e4b15c42e2471d8d061a2c31d864d19a11c6616988a48e2f0b4c454424b8496159a385c7a119a51c262dd85e48e0f073c25c470388221bfe31f86588df316ec15446f38b6e137236bc7a705ea229a369c2c713e51b462c68587085d1b3628d84f28d9303041f846c785ee0bcc3f146c18f560bd445646b3879a1522323c5c90b3a0bdc06c87d50c4a15e466f42df8b3a)))) (q (q (ReplayFast.packedGroup 6 0x364a6d0cd6f0876111e01c841685b30bfc13782d886ef14641bb42e98a1a081417482e50b1e111c28243ab87c60eaa6cfc52319413176035823b18b91dce2c487729b2b150c2a383d30bc1361e11d820a81831224060848a9b0b166c2f54b2b822204645954325864a0d1a58cc4bb0b25011618e83bb00891d162d585a912511cce044809d07dd0b6e1e087328387001c0e1423984de0b6a095c1570255041e0ac8106822b04540ad8b67163107de0c281f6838700741a34191803e0074141869c82ab064411c81c282a302ec11a8266827b1d140a8813c819b03340aa4d7984e200dc14943bf82ce05843eb43b9877e0ee423f4d6d988207aa6b3c38508a13596231844c9abf03140824d5d847e15526acc4a106ba13626a8c5991a9a15c42b786269a97039461b4d45833632226a0c0e51a19090e2d082429a7314643008d688e5f0f6419b85510e5e12aa0c1c54f030534ce19d8d278d5612c20c1c51b030634aa68ec1bf054d334e1888cd30d11345624f84d49a2706c41544d0f8cc21a9a26dc4db0b8933ee1c5844a8d8f2fac0f64669892e195c33486c7095933de2388c9e931316644c44cf58b960584178869299d7053c09541938326071a1a9c3bb063a0d4a674c5250ac9338e2c58cba89fb13f41c64cdf86d62f4a669c5ed0dc12f7e134857c8d8f265c0cd81f50439153e11f83128027153c00946c18d8e1b025d2c5ad1a4d2e6e03f8c9a9713142c6c349a78b8e269a5b7c0c51c052b5600f8ba481630a7405847b984ae069c0f947298b32352a393c25904920282084c7b9021232c230ac0d51aa5156601c8c1d01d504266438cd30e521c9c4a28ce307d224bc66f85310ab214ac236895506ce0d444a287b917ba2f7c5cd84411bba2be45c4810f02122b5430a8b6e99c7337c28a8959128a0f544ad85511a7a37a266fc4630bc533560d3829099a711ac1e383c10cf719ec2ee4cd18b6e15042ef4ccb84ee0a4a62ec0c118b91ee63dc85e10f721ca4393846b1996330448e47b992b61ee4663c2d312391ee6231895b02e61ee40b681750b6e25542c487290e4e178c2988c430d06331c6f0844a998f256c2cb858b05ca242c2e582f10bd514c62988cc6999f069c60b4ccb85a6256a660c5df0bc20c541898cb9846e351a659c175062d32c6231848c8903058c240469f8d3e336a161c2cd05aa204a03ac0750585329e045808d0a91321604d809d0a913166033806d07613156034806d08a12d4e5a98b5a988f03f421a83cf08652b7e56b8ade985b1d0c162871a984316fc0df86f68ebb18dc3ae4c0d8b1e161c15544cd899a164a601c17302852ff6225845108de055c0504be78b7e1362297c5230a5e082a5c1c143027e031c69c4b7f807203ba572cae513ed2aae201833091b3170446c480d955636a44064b6b85aa2da616088229623050c09f80db1621090e1388242964b117c69049a78b9617244d344af8b7a12ba58ec5eb08aa338a588c06900412bbe0368aee957f0f1423c412182422afa586c4011b29187e30f844e960b08cc11b850087db02241f6415582aa040a581c2c11221221615e82c911092bfe5b48117021a2caa57cc155019a0402577c32100411f2e16687ca80c713b40314ae9883a1644149480d859a0b544064ae788ae235a1e7c3cf06c52b964d482f912c10abe15782a6912710240908ae511261142572c44b089a0e340908098823f047c22649218b7e2b5c2c9490d921a2482571c2fb12012b8618f8ada95bf17042574add81b6008256dc27504ee008256bc27b04fa008256acb2d08462d42569c23d038924864b782ff12412b3e2e0840504fa164a566cbed0042037420c4acb80fe0eba457cd850b821dce2c882a8861722bc1858772915f27dc16688ae86170b1c1854aab955636a4164884095932b2415c82cf10552b2649082bd1081259e4b382ff1229243617e82fb12192b1608f8450819303240658592958709f41544887910e0afc4104abd87ae2af255fc40908992af619a8bd095770fc41d94ab9880e0e3254cc01515312ade19d80ce956b1a1466d4ab397062c941b68b7e885f10d4642842e95630adc4924aaf892e362a054ccdb0b8a0b1c0544637859a18da556c12308a11d963b288f6955736a445647738ee623f2248c489092211ac6624aa9863e0d92553c49706a92a962d289e295470b044894aa18b5230fa54fca6105212a7616989cc9537146469f8cda952b0cf454a4a99800a03bc0a04a9788c6338235cc5170d7118063298600823b04741734a958676281a547c46b0bc52a3666585dc8e6b1cd417243e587ca0f7c0504a878b1a0ff437b4a798b7a164c539c4a11bad29c6358802094cb0cfc20e47cb85aa208231bc2d30c6d1d763ae87ca94c3068c0d58020927b0b0449e482d90420adc4164a5f8a1e0eca52ec33d00b23502521c403048528f616288d094770b0448c49f3858224723d6c7ad132d279e1fb844893c717145fc8d689347194c31d8d691346103a4efc2c112292776169891493b70cec50449cb8482060c6b446a98d5230b24d1c0d103360a524cfc3db0d2526762cc80ce933314644cbc49706ed26561ee8dc292af0cec6c4805307ba255a0d9c1b31755262e1ee8d890c01262633c84971ab925c60d984b892db048c6b249578c520dca317c6590c5e0dca476c3f7135d) (q (ReplayFast.packedGroup 6 0x1a2434086530c4218b42f686410aaa154428e851f11ce2f6404388c505ba233c21d88bd11aa0cdc6c583730af2126424d804f00a20004212845d014e33341ba839a810f021c541c59f17e9021e00188f510c223e407b88f719b61a242f685510a2a233c54187a901da03540438bf495071dec45480f7000623d443088f911ee336c34485ed0aaa08fc2fa46158b3618522fec8f70ef622a46f3886111f2122447380f90b4a1ea446780ed01aa336c5608ced17ea1a0c2bc88c50ca635ea209cd5d063104be57e8d8481f32a0c68b40f7825e233c2cf800311ea22f41ec8bf51189000607c80f7000104be1ea886111f23934462848d02b623dc2d285c50d0617f431d8e4f01aa103c20983f50666144c22683b3023601bc0974e4d8006393447a4e4f97ee1ea2726c3d91179218669d88f68ac70bd4312418f90c2105a09ac599092a063c6c5400391ee1c5c09a856311f22bf42cb8cdb0d0a1894001870a826b158c09a88f88ac7158c69dcd8f0582220a3ccc5970f3104d628888bd0ac605cc47381fb118a028c09a4bf782e61c5a37fc6ff09552d3e66d88f88007144400181359892233a001c563000623e42b18cdb0d0618ec09a88c517ee112a09ac135183e325c46a4a8385b633322b1c56307c6231435a88cf117a23dc23188f90146239a2b1c511169e158c47b8a830d06194c69d84df11ce22f4477849509560cec35a88ce9a77206c5ecc2d511ed2d3e28a88f708aa2fcc23188f8950b125425b4a8399b623e42348de911a92a065a78bd8826303640984a7d86860d2401a83ae94f729ec53e8521150129ee28c851b14f529fe53f8a850a2e2a0a33dc4770cf5343e05084750a7619ea5fecbfd07120284300c473023d17be2cc859b141d152e24a85d51a1e373a282c5190c02364211dc50509fe08ec2a5443787f61b0c2cf8d6f0876117c5928c971b42031c69d832105b610c42478c53193a10dc13c85ef1a31218624488610915307621a80c5085d03be01c8415183a03ba570cae11b1d392e57085e09c9311c42f04cb98b9609bc16b4b8188e2100467245d985f617624edc411067a276a5a4c02d15c92d1e1fb85a919d9041e214810688d716dc235853f0bb92b8618a83131972177a026c04d15c102962cd80a490af2d241c98b46908b2d7c5c04199908a066442b475b80721d6c1a440098012006c0754e47917222c419e88b28333066442283351091391607080db14e5211642281989c8714946db4e418b6e17824dec2f905fe26f259dc6250aea12aa3afc0cb0ebd29c6138824314e102f601980bc816702cc019808087330cdc24b83991b150ace4dd8933056623020ebc1d703a6073c59d446588ca047a6e4c50b1b9138fe2868205044138f61ed85509c63038471844a98a2206a42544dd38a4a177a610c3f907fa3082127c24f1ba531de2948c769c770d0420e4d799af2322271cc271052233e40d680fd004138de2b9856f1aa538d6250835d09a538ce28982229c6306b46804e2f87b2358a716c01d001603a2715c09b03892d3e1b6836f169d2cae0b18ad907790c96284832509fd2b965958ae49c53145c2a84e2788861062712c50d040a1412711c021094e082470f4e2181ce174c6804e1f870a320a70ec1ad01ce0a52565c5131595386e2c785870551386628983b29bc3150c2a583cd0a092d5e2858ca089a32fd41f744cd897a1382263c4c909a2164a117c4c70999018e117806286370da418d4b4b832e082a044c09d01120fc240bc817059a21ba1e8c23d07a2151a306c69d0c1905660ac810287472c5c6f042db87460b6a318c63108710db65ab8b4b06da2f425abc36906d62d5a6f7c291186e00dc0754d159a2a0b3416289c49a2b227416988c696ef144412b8dee966f254c4f582f913412426484891905fe25a2484c2fd05f62422572cb3702262dda486c90d15c929de0da8a76991711ac6454b9f84ae096c2d0880c967b049c62743bd85ea0ef2291c5231a29075e5cf81d7167920f641e816702c21e1a41ec83d02be1e325b3c61f01412b8e17e8ae2932724fc4c982f913a51efe17a82ed0f7d2c6e2e385cb130904565b38115163500c605d80309c2f0db41b48b4c9c2b0fe43234e1381ca0502380c2c70e0131be036806b18dd356e1ed848283ef019c0358d5a815f02bc0fb46fd85a60b3437e472185a61c82708c6071623040c155400d8d8600340338019002a001400b80eb162203ba350c06700d61a8230fc093011e01b4034861e9c1f1434371400f8b32003a706c58b0b1e134a6b0c06700d635826f1c58b1bc535d6049809100da01ac6ba4d0780d601a4683434b80320014361834a8507007c00e82829c1706fc12b84df03d938262d486aa9c0f0074203812b88a204ac22546ab8d563642700c37d08c2112a6fac2051baa37ce11080b5816a02026f7c1a7043937ae26e8c1309fd2a9e1ba8aa697f32fe40fc4a93851a354208bc2c11261017608b805d15250e961d280b707820fba6f3c1730915376e1028d2e9bb3167c2d08a171182375e06c87f28fff0b1c45a40d78ffe035c3d54dd38a6615924b8c50d093e14022dac5b512e11d860a9814f0ec1371612a82229b8708fc3344db588a2376c2254db19a0a3362635c00918d52b7e56f80209b5b363c6db8315062632e61e98cb881470cd40514da98d56) (ReplayFast.packedGroup 6 0x2c6c2e4897f0ada177c2c38dc88adb108c0ad8b1b0b9632b44b185c912fe145429a897d19a6310a23dc5cb130211ec58d85c912fe25cc1f58b5f130615b458d8c9908f6110c57d456d8a2a14d44be8c431a7a38f2211c5cb13062c6c2e585c912fe108c394814a88472c6c2e585c912fe15b459d89770e5216d42c48c07089611345878c13193a2bd42118ad08b6b15bc2e5898112f6171434485ed0cc217346a8819b163617244bf87291b1e24042ba85dd0a2a14d42a9897d09c208fc2da84b9106206c40f64b3b8b7211c464c8717085214d46c647298b962c6c2b7845508c60fcc4bc456d8b9615b4166888a8adb15bc2e285cb0b9225fc677897b0a1625cc2ba856d0b9a1a0c34286530e522cec6bd819b06662f6c4ba448b88c6122a656c5cb05a6260a575c33d15d5327e2a88980840301246fd8ce104020cb2619c5351b31307e19f841695bb01240708adc96f3171469e8b6296072ce458189ba96730b4c589c2b912650ace14282c70565215e06281028e5b215c58946b9893a1ae238fcb2d02322de2375c2cd00011b6608981111671012e23185dc8093012438f8253183d012639686eb0096012416082a70db130b62b7857719d9308e2858cee983f0c4c38f4bf7888a0db2396c04b00920a9c15e872c97972f2c14a4bdb81ca2f2c6614bcf81ca2f3c6614bd98a1e33ba396c2d50e592f3e2c88418979b039420e4bcb8b2210725e4c0e5083d2efe03f8e3295d30394574471f8e3e37045df4bc78b3635fa5dfc2d305721cb2598c11116612ece2888cee8e7f110c572471f80960124153873f05821c7a5d8cdc90b1a33925d1c5990c352e2e3b68e4a96a32d445ac8cdf17b52d9e1a98bc891c72e8c0e98b3e89b3163c2c5859109b2238c7064b61866e349a5a8cbcd1c2e2d425afcb5f12e60f6c4c04b5f87ae0f744c34b5790620afc4804b4f87c20f9c5b34b378a2e0d561aa855095bf2f245df84ed17612b56107821c817302e418c4ac197aa2f741b48be2957717f451141dd83ba317a21ac5c1086a372c2c888d8956b16642cd8a628c8716a43214a8597da107246cc8d915bd2a062d489e294ff164c196c409080e0082121c32d048521165af884516c20e5c5c5489d8a322f1a02ac0c500aa040a3cfc79f05e60bdc3e9479f913a0bd43cf48ab85a60b344554a7b93ea0b1447d49a98b8e172c4d4494788860d32253c50d094e080c2804909834e0a5a27ec3cd09f923e60358df886ab0e441aa488d984a223467248f7988632b43ea462397ae2ecc2768bce87e3030c1f8435394f629fa032c0650c460d4a47ac59107fa0ffc5308cc291df0cf402c8d7a91cf162c2c784d491bb12546c548d58b7632f2467c3cd071923161c28b56917b0f6c2aa48af95c62612454c5351941224e2cb80ce91070f741de486180ce086a40dc2d31035035e0d081a90041030606081770915034e06b80d501a6234240dc2c5112d1ffe16288e08fd701f41a08aba8f53146c71e479b97e2175a3bdc77b0f560b4c3cd477b859a0b143f1472587c615aa218c4010862112a38bc40108e2377c2dc8c9d086507860f0820f04351c563e881670fd510c62008d21193a10c227dc4fb08951c4e6c684298852327469046ff8d5e1bfa388c909166d1c3e4d988b9058e28da385c52519311bfe4f482c511d51bf62c585850b222d2a358c58f0b1616440cb820f1b0e1352356c2ef0bd5190e2d585a5128d17f63ff89ae82630bdc09844cf8b3e38521e8c3811c0d0ed62dd82aa8037006c2fe40658776019218dc3b506350eae2de8e3483bf133c1e8415183be05420e7c50f075504ee2de8d588163073c05840b3827602ca320c5091b3d18be1fc8da08c5b006456a45fd800e224a2fbc6fd18590ac623b82b08be709ec3584561863e0ca420e451d806e30ca24dc0e901da00e468b436d86da2a045e5449981c6037453940f5892a03d222ec16102ce1f7a212c33d1b610e762cb8625187e18d42b88d8a87371ab4324864b0ca61a143928d8a800323dc0008716867308fc0a4c3d50aa901c61a781b1115d000645e822511ea052447c88f70002237403888d508ae16bc611414991ee052400088dd00e223542d485c50d16193423f84551a75052600088dd044a158447a407197b201c440d40ab85fe1b32038c07107361ea43888715062a0c4c6d5816902de09340504071918a23dc00088dd044a23d41ed839b0e1e1c4c22e86830d121a2c31085ed0c9a11fc24184550292109447c84591c7a155464f851f01560dd445e85f70cbe0e742f9833900e1109611288f5000223742dc84250bb911763888715188623bc2de8b4f0b8a16ac5708882884b145471e439b87360b7447c439b873623dc55a864a8737000446e8161044a23d42b0848285bb16e4724415387ae03da097c5a7187d03de6c583370c5d03d637f8c1e814f30fc2e285751b39000600088f6810f166c6a94003892612aa000c00108aa021c47c85a50582220c053848502a62fdc00180f505ba235406680f716de10946df8d0d0c861c2c09788ce85bb117c00040f791aa040c1fb80c51a1a233a053c2d3062a22a2001c2d510360b04441808711f2000422a800311ea2fcc28d82a7037e23ba043c463000101461e98548809f0da4542400190c223e447b85a50bfa03dc00188f50e1e1c4c3bd8cdb0d06))) (q (ReplayFast.packedGroup 6 0x118c14485ef004e04a44dd80d90c4a28fc31a8c331b22291214ac027052a1cac4d5837912210a561388d51187e066c2b9866b05291cae01382bb08c6249419e80d91c8224b2211c46305da1e9c4d58cef067a14344db8d910ca21964331863f012e39044d789b50e56325a1d1c289074628a451b802714fa1d342ba87c312550eee2d589da874717bc14483a3136627fc51b8a350e9a15d449585ab0776289c0138c3f0b8a1a2434585ed0c9a38f46fb84230a2a11545198d990a2e28c21ddc5ef05120e8c4d98a35146e118c3a68575125616ac14480270b8a30fc34482f10bda1fb40b98df107aa104a1d1c9ff146e0eec51a802705da17ac32486790bda0e8c513856d82ce356a1d1ca37146a0aec49585bb009614542a9824119ae2122144c97512f617bc0138983074615b42878cef11160adc4808e431b1e25fc6258471092e25f44bb85a718860fdc5408c3f0d060a2416b456d92f6260c4ba8973074f0cf421285710ae60e9c25543a39306260451283a30ada24046c78db708aa118c238851512f225dc2d483f387e617140ad8cd28adb369c2b64b9f8afe32f21d1c98112ea25ec1a18973067a0e8c6c7846308e20fac4bc843d16bf0f6c5e84b5781a233c25a7c0490e9233bc2e888b30afe0adc570892696770b344594b1b859a0b0443f4b0f8ada240257bcbf50afe2e7c5df86e503162bdc585cd870bbd2bde5fa8af58afe374a3e7c2ef0f9d2bce1778aeb9b4e22ca56cc04915c12ac615a8932955b0bbc6d388c095170b3443f4a899526354a53ec2ef1b4e22e2520c51300fe0882517c5ed1b86154a514c9b305a628da3f2cdc717362efc06187e4944b260c169896293b7009c61f424b8092322c654824a8edf1d1c137857512491d5615b88b28deb0bb40138c3c8cd703446a946338092392a304c2c71161176e24b874705da26ac2ba89250b5632e466c4575809236b2283c4691c8113e628a84551b3113de0d38253052e07cc6048318896b0b04495442385de32942d088b8874725ec4c1890106f316ac212431d8a1a073a158c8b319ae211a0e7c2ef19de22ca07ac049198103661768ba280e72ac44584045916622ec72388b901ea22d2013c5c7004e17245238073008a167c68d407381b2160c03940d98b8e009c2e48a47008a03641c28641148228e43aa8423039e0ccc01385c706f229320e7c0491ace049c1c28509039e30941f38b4f18ee081c2814209840a19ac71240d98686009c2e38a191472282419e8a8900e717242e38027148e346c022c0270b8e108c2e48a4705d2171c01380450b92291c3aa842300e6293416688c3196a38841044045804e171c18e8045143228e42e38027084629341588c2d1186034406c8cfd0fe90c7618e80270b8e172452382e908450c7602485c7004e17245238755084628e418e83850a163394227858d080e049c641820707ca29f4612431d804e171c50c80270b8e282421185770aea35ec32c863f13b6025c0688a251a8633fc3fa80d91185011601385c7147228645178a4b14120fac1a18044856317346a88c2d03360344680427f81a233fa022c3db15d5009e2e48027008a284c1d189b70b922914211856f0b9a28cc6a68c2d0336034418e4129942e2a5451b4027804e01140948471087a2a2c68d8045004e10f413f85b70a6a177a094c14b0251082610480c084ff13845844129804e30cc02284e11612332421e40c180920cb467d8020804f01141d1842308c630cc6c782b1004e118c39480c0804f37f401384f91bf5011602284231c420e8c4174045825217241d189b704fe011467f84228253108c1fd86c3008a1074686812906423334231845d88e2110a094c049068e359c0948e2287770b1c45c43798aea367462143258996164a18ecd01058e000213fc2c5000101161d1804504fe0c742e48c90863b167c2e8846309ee178a13fc045161e0fec2118443082e00e4190827f02461dba13fcb0f088601141d185c902f62b6422e83850699011613f8b0f0d860fec2cf83a3084617246668aad08a2118c69a817b0252110c5798ad90936105c57b82731c420c741dd83790c661824022845d0996164c2dd85db1b92141c5858325180e2fac25a8bac89970124265445d88ba28a213fcb0f0d860fec2cf83a3084616dc58d84630886105c13f83210d3a2ab41398e2c84ff012401c859f084609fc37a859301be127c57a4b1b874617246198c90961f0e8c21184711bbe049c0cb8e21161e30cc57a4b0f88e216e46c68d8f18a1065e0248ddf024e11c40398ccd0b72218c36183fb0b3e03a41398a791b6636340108c51032e34ba57ac5c9136e00041638a448edf01243b744fd880e13f40254ad19bae285a54fc049153d20c602481a314c2129453f45b58712343a1d1c3a308c60e8c21184750b6a01243b68b8b06260c542c58d47040e0b9234ac049185214942848dd3062e159c2c38dc90d2916d61d184550b9215bc5148a4518ca0fca23dc50919d10e8e21180258bc215fc2c48e410bc600941d1844a8847172c58d847b12f2118c2f1856f1636172c23d89790846056c4c185c50d1217b465883d50b9216d44bf4729888216e46908af91b1916d628a8525193d11ee2e58b1b0b9225fc23d89831c862d5c2e5847b195a258c61d84228adb0adc445447b8b9611ec4c089830b96) (q (ReplayFast.packedGroup 6 0xfdc10089bb02521fcc17a82308403080413983f70b52232c21280271356158c3f3428994460e9c4fd41cf88c630cc66e81ce82470124022812317ea16142bf87fd023a1cd41f28441048301242484123808a118c6718123152e37f427e82ea8403104c1fb8027067a08c41d389bb05e623020e7c343025e13841be8af1194904be02285ef004e28dc4d98a1b07ee04bc3f6870f029709cc4658562825f01143a682c7117238c4231820081b3118c6b28ab9089d011609780d9008a285c2878cef11660b1c5a789ac825f036411280d9039e052c06c8045039e090428785ef004e04bc51183f71aa637642e8412f9b4e04ba0e7c04515ee0362097c5fd004e2a82022c0d905120114507812f1426073c1588a17004e13e20e7c511039d033e06789ac856332641588cf6819f0b4c50b404581b2033c022814b88e2366c23f40458296033c02280d9051217bc6b883a307be0acc5038a2313ce2912159c0270c4a1a1462582b287bf009c17887f30fce1fa43f7857507ee025c2d484970f6618e4137857c8747009c3f68a1b05e209b61fb86148297011406c8c810912052c64085250b3a0fb434a40cf85ba0364022812f0bde0a24067826d087a0d0c0138511176617445768129073e0cf4723849713f61dbc17783f70b522fea14ac0490b16392a136c74d0a2217442bf8632825f2bd468d40cf88c637c41f985d10abe17d2022c0d9051217bc2118045025e0a542d1826d08e2366c01385ef0c4a1a1415985ef0252033c52242b398860e9c500426d804e168c2f586490c4a18f431a868507460acc24b8c4304da366c22a83df1af627f424087e68b470bb417887d08913012404f808d013a16d2159ca07012e288a136ca01012e2872097c027146e26cc176826d143611c46cd812f146109b61fb82c711720bb4013862511960aec138892a808b03645d9842308c603646cd847f0e1e1e9c0a582890bde009c022862504da18f41d18497197a168c2dd8bfb056623b223fc5b90e261c5a211c0d9084628a42888bb30ba215fc7248343087a0df4576442381b20fcc58b44138c12281a1f9c0490e0a118c2c1857f08ca2a321efc9ab012e26ba1d1ca03012e287a14ac34301b20a242f7870b029610f414a830f06fa2bb468d437d82520cf472382c713550c3e2d08d1a852b28dc4d98a1b0b521bd20a5c4630295056e28583850e76309206cc2890bde009c1d180d9052a285c556830f08aa118c2388a2d144630d41fb815b1aa603445fa8d2d1bb10c3e5568bf50b0615fc672844b0bba0ac4522426b9a5a371c0ad826a852b0364144830f052a11c451085a913b60bbc6d388be852b0a541878a1501b20e8c14480271b1e24c42d583df187e28ac17885c506fa1fc21efcda3173e390420983df09a10c7603f871c852b0a54187c0d907460a242f7831d061e122422a847107e611243a4867d0aea249a1f9c04905de2bcc211847f0b7636dc28a83f30b521d2c570447f8e8a1714341868b1a0a1934199847f07aa369c6e387ce8913363c244866b124e19f66d387548cd7009c61f84490b5610045c08c99089624bc158c515056112261778af3091216ac2edcda710fd122617784230b8a369c3e7837d8a260df2211cda7116d0c3e18e83a301b20a242f78027061e11c4211848909f32a84505448988e211260138d51187e066c2b985ab0b52354c49480d1152633c445a442385da0bc44d689b1135e144c3e883f587ee16a403f871d0b890c3e18780d886fb01fc341871d0ca634141fa85790666112c2568dc706fa066c1f88222861f090418789da863b118c7208413063a178433885a3197d104e2318d8f0e52122218ec3d51afa1542187c5a30bc10ac61ba800e8483369c3d340d987460a242f780d9048228544fc8a17056228341ed8027061e30fc6b185ab0a2a36dc493430f8e9215d4493831d0b56284c2e284970d561a0c344868b0cca17b43268b371c7a37dc27c8a108563090450b8a15074627e4144802708c6363c49385ab187e171434485ed0d06199418e8a131c82125c3558b37142109061a1824107d60ac45038a49025228b41ed844517a10ac606c83a3051217bc013830f056230fc3128d8f0ae216a431a84711af627ea187c2ef074e22c43a385a10aea1744492850d0b56280c2e285db0d060fdc33289fb193233dc28a8aa68483118c1208a491b1e045a120c4631b1e0e8c2f782410562281c0948027046218942bc86351af50ac60138625187e18d42b885ab1af62492120c46301b20e8c14482ef05e2090450388c10fe633bc2868a45092e37c422488ef07ea034422583a5180509062318d8f074e24943f385ab02e637c42e283d50d1217b420940d9851217bc01380d9142a27e44d682ed048228341ed8693061e3442120ca15142e0bb40138679057617b449385bb009614542a98241058e0ac206cc3a301b20de42118a05074e2922211c28905da17bc01386250c7a108c5038129145a19f404b837519ee288a211c0270bde189431a82bb058e30fc21185711c8e12aa211c0270c4a18d46a88c3f033615c42b98d7b1aa62d5c492437993560e9c4dd40d981b2292414ac2d3137103661d182890bde108c06c829506f1182630489aa86f3118c013837913560cf4067861b136e30cc4da4379804e189431a82c7116235ec2b88c3e81b3) (ReplayFast.packedGroup 6 0xb044888d451aa10a2659c82d3059e335c427427f883a2f2c1ff83fd035a0694010426588e211fa128c24704aa028208ec7bf0b46258a087c73309190436089810d163d030e046809d02ed01ce061804500e6167c5fa825080e701cc18a8073018605cc2fc844281f72114089872d072a0e441cb8b148187011454180c2819f11b42f040c381860fac022826501c6033c2c485bb0b72301c6af84430ee22f8c5c78c6b05622f840878b65072603ec4fd410f816631045ce810f16b5033e022826504fe167c2e8850d01860fec36180cf08e233dc64c8d8f023a233a067c0450d860fec13f80c300e6110c56c80ce85072d6c0898b8e84cb01142cf85d10a1a030c1328d0c84ff01142cf85d10a1a030c0728d4104cb110c67b8c99079a37fa061c073008a05cc2318cb1199a0f041f780c30be909461a6896c84830c74120419186f60fc20b1c3391b8d033e2cf8419082e038c0c8834680e7011403987390ea6384c3804073905e011407280cf00e60a4c2c8845d083105562b08de2827b0d3466640cf819e20ba097c1f118f207b208ec0e301ba167c0c8828319261dc421c8481025e314404d809d0a8e1792018c1f1006207b2067c073008a03945748c3705260a5c01d85910b16013420c80cf0872110a067caf9027901ce039882e80ef1634610407388c601140728d230bc101160398a17008a033c08e80770b3a055416a8846823b011406785f900e6282c50b84411bd21a2c326859d023a0b3457541558bfa2cea08eca0d142a27e41f583db1bee2f8c22a8c070bc101ce02280cf00e61d8418a4073808a033c039811d00ee1db418983151832058a08ec045019e01cc3b68313062a0994128816d077a2a3c050407784b61db418b870d02d2338c1de85de80e7011406785f9023a0114067807300ee1db43198c070b6904762ce8045019e01cc03b84450eda15d465a8c4f0bfa2be42758155171e2f145d682a312661ecc49480d5168d01de5fa85130b4216142bf82e5023a17842ef856d02de1c340618077188a1d6c0a14073808a033c2fc859d088a09fc06780450afa0a2403985db8b76157a144c59d088a09fc2be85db008a033c3b68575189e03342fe84eb074e0a245c780fb81f624922fec313062a2cf412f81788bf316e42af45db8b3a111413f80450afa176c6e68073874e01ca2edc8df008915f602280cf0eda15d42be45b5888203b42da80d516e516d63f982cd0f391676022802588c600922bec4b5146d01260248a848adb012447c4435809210d22b1c04914fd0cb6024832c8abf01245c545318092236228ec0490a3913f602488f481af012406b44998092126227cc04917f9051e024814689df012471c449180921d7a244c04914e512060248a7888fb01247224449809229c2211c04918ed104e02485f887eb012430643f3809224821f6c04909dd0f960248c5c87bf012439343bd809214c21d1c04915dd0df60248acc86f3012456d431d80920f92175c04915ad0ace0248a60856301243e2426b809218b2102c0491945073e0248cc482c7012461440a180920282010c0490041052e0248bec819f20bc5d980ce824736446b4833303361f92067c123019d04c617982f50f3904be25287f8824b36fc06682aa824701142f78027029604c44dd81231aa230fc0cd8573182e2a2444d4123839e04c44d881250fa20bdc44d81231222335c275844502f605845ce4123808a04c409287d105ee226c0a589bb025e048c2d585c50d06194c5c089b711d235a2098c14b024a073c09180450bde09ac51680270fe60bd434c85ff02c616e461a845510fa081446081310236377a102c2f5004e09cc172820503ea2624522426b829601141358d510336305c52a426b839e049417982f50f3a0aec3d98cd709d611140bd87151739080603e8220829726cc51b81250fda073c51382c711720bd40b185ef004e0ef461a83d508aa0aec4958cd709d611140bd847c825f073c09285ef029604ba0e7c12308d2363c0e782011376244415b8da7113508060e7812308d2363c5898d8f058e0aec2ed41cf8246073c1bc89b2839f11a46c78b3882970de4169844504fd04960228863024717bc092814b0246288c13589ae8247049402285ef004e0fdc09189bb0fe60bd46a980d115a233fc46041238bde04940a581231b4e073a0a5c125008a17bc01389b314361fb438783f70295048e0918125087a01142f7827f025e0de4100826b8fd20bd4224412f804e28d44d98a270fda27fc0b182f5133d049609185ef024a0ac4289812f144626bc22482f319de22d2097c3f702460ac402285130bde04bc4dd8a2d04d633bc460426b804e0bcc1188d5306660344135412f87ee144c2d4812f0b8a0acc18e89b085670b1c18e88b68563049421e827f05a60de213fc3eb068604a65248a0702522d7c516412f8b520fdc13f8cec824b011451b89b31436289c09289ff0a2628dc09283f513fd049651a82c7117209cc159864b0ad9048e02285ef025e048c09282b105d626bc3f48a1f05ea008c4748aba85d70fdc0138da7039e1b044608ad11aa50ace1fb88ca8563142c2e885a115760fdc2d08027039e37643608d52839f16a40e787d111360bdc22441cf804e0b1c3ce82f5187d0496091812f0bde073c15889af0fd227ec50f82f502490ac602285ef004e))))) (q (q (q (ReplayFast.packedGroup 6 0x16ac49f86150f750e5638883948e1b172c2e4857d0576242a380c5970bd61a0c37085c48deb165c31286350bd61a0c2e285710ae616ac37a89dd1af6354c06a87b48deb16ac2b9893b0c2a1eda043c2910526066c0688d51010e24ea1ffc59107fe0ff454f46e185a61d9a36bc6d70f8e0bd44b446c78a261b1a36bc2ed05e21f6a247c137091d1b1e2d081a704a6333c66a86b104391afe00e838c8d7b16dc65e45b18b8e16c235dc16109051aa636b82f705e61f72254c3c70a9101ee03d84a88af715ec35e4127824e11420f7cad503dd13662c284d88d47172c2e488328cd7169c335469f8d0a06ac0d1867c8d3313d420081210d751a562c88277085d1a16148829701c20de233ec37915ba0a4a33acb77034e095c363466b8b5216ac4a140ab88be02aa27dc58709f504f622a813c886b115421a464b89e23432323cd6f1c5a11fa31cc2c11b490a262cf82888c5b0b4c5b446098582182230ec15708f1185e1bc860d87760a4a304c2cd1011180662081f28a5b0b4c48c44d78a5a0d7c26b45ff8312071227dc58d08c613ec02545fd819203aa2fcc079075d17c61ef8cb28afb172c2e4896a880b10142be45ef84a617d22e7c2790e3116d6166881c8b63172443b45a3859a0b54408459d859a0b4c44f457f9a922b4c280457d8b82311a1f3c2d50f0d0f861f383e1014115b661380c8819f16ec0674569859a229a2a0c2571ba914ce16388d2870f0b541c343938b960e4a287c2cd103110e61fc8438879737741e584f089eb100430044f382d20c52278c3fb1b69135616a8816889f167c1fd85928813101c204838d19d6113a135c00b04d50eee07383ba8933163424c8418896b09e409243cd85ea0f32253c58d099210e20a6c50f029911fe317847e888f111c20c44898c5e10ec23fc347191911862b485f103dd117626a84d7094231b221ac37519990f3606a8e368793363c1e98db6878337bc00480fd0869091622f82448777037c010438785a620fa020c461089638046f88387071201021cfc5410a7e0282024c0dd00910e5e0cd8bbe872b279468f89ea872717244cd42e585f6115c354413182621f4417b889a85bf0f8c5df8acb05be371a170c6b315550ac667f82730522068c0d585a109220b84240847d01be0ac2170c4910c8d0b66201848082eb05d415ec25f06310ac6139829103560b9c67f827f818e03aa11cc0271636333c03940af815e15420c7c5191c79009e013804512662ecc158415b8a1e1c92055c3f90155046e21d8c8c815735bc21d818e808b009c0228b02812f0e2c27f4027804a009c04b80ab149a28dc49989830b32056c3f982f102361a420adc0ab1266056c158411b85fe2fc462d84f108aa046c11c415b812e0394055898302b628dc0138ae9052e0ccc60a411b823637720adc93305de23040728909057a213a055c2c1072a0b0404b8901072e0bbc43f872301ca09fc1998025126a24ac66d86830ca634242584097812e02ac55888c081570eec04b802502b60bbc46188b3117222fc43f85a505fe109405584f3076e22c445d8515118a00020adcb0f012f17bc012815b05c2293451b8a491266260c50b82d90c3a025a16cc0270b9d025e17f85b109ea0b6408d81f5004e19d4348869908aa2fc431f8d21089a347c511858d148a025c70f8a0685c30eec0adc15b05c2260c17887f285c300940ad83c1072e0b8417887f105fe0edc66e87ee85c325ec4ba83a71b4e25ca137c519145d056e0ad8983004a293449982ff0b62292451b8a1719de369c2868a95148a34143518d1e82b7056c1728cdb0d06185c1e483930e92249c50a826f05fe02ac1db84f30d3e28441708a12872716942d0842507260e7c5fa8a04873f0bfc66d86831a0a16841db8cdd17ea0e7a1c9cbf507250f2666d86830c2e1d3451a892b04de0bfc05583b709e61a7c5188a3305c3145422a8971094e04840fa80c105c201ec070875885cb009451c8a19074e369c504415b804a25ec4ba89010b5626144c08cdb084a1a0c34589730ca63414326833305ca339c4bc815b024625fa0adcc25111a056c2c683c71b910b964c282e5076e01fc5c4897e87770eec1ca43c1930a0bc43fa439792020bc43d94395804a1e6449a4393924e0e9c492437b8a6e14e405042e585ca244417289bd12c50be629b8db907923282172c8af05f22b8c49a42b1856a2302022c26100e50096022859f162e009214ac03b0295065e2218d0c822f14cc6db4025804a29243a881970aea045a012c2b1032e009414a82e511820b24655884e85cb009c2cc86790bda0b041728a8a852b009c1588599004a19e432b819706f61d4c14a85b70c650a560cb8753056228fc695819b052a0a421bdc1970562009c2cc80250cf217b41728cab00e70b0403942e59b6e0c4c28a86e080e70b54412402585ca065c17b802511820b54655880e804b0b94178819700e60dec4c18753004a15d41c8c84f057a24ca1bdc2e505e2065c1bd8cb5182e0834189437b8e620b042ba8900867336542ef4025804a17f218bc6510cc6265a172c0730d7e1fcc0cb857505821eca158ca37032e1d342ba84b485130fe42404197832e26ec52a82c105aa244466b8838832f0a24022882f167209cc60b8cff0b7636fc01b82ab032e0332151c5b70912164a144c073023a20bc14489b31376) (q (ReplayFast.packedGroup 6 0x2c0c31b82c1008600ac33585c50d12198434186530b3e0d84072841d08320ccc22183cb0212364435a812282131a2433086830ca6253408488dd18ea24da1e5c94b1b2225521e3c21d04462fac6b64043805619ac2e286830582010a0a7c14f028d010e31b859719aa09cc169891d0756010a091c94f129625340918940821325544ac8109128a1254365895c809f145c0278e2885ff164417f43b58b0e129a1d2c5850d610e4e2c58cbc86ef0f8c52f43619c2613f2170c2710769006e00e801a841f165c55a41f787fa29920f7c5a10891077e1388dee833f100427c41858a1a37d2091c5b30d7100ae0158636808b357c6658104805700a412981a700562efc6678cd7008a067c27b402b999e094c48481a70056061c0408c7c8057333c1298cd5034e1684363802a810324240738ccf04a6077c0c28081041e1802057c573081900a666b82d314760b4c1b081f7015e333c66b81a7005201140f781230d0617142b985ab13ba103448e41238ca636241708aaf024626fa1b0c37903ef333c0148cd7074902be0378ccf03ee069c0f78cd705a628ec0148cd706c2072c1e580ae86c31a0c2e28cdb0b56141c49140af85c20e4c64380ae83ef335c0d385bd1ade0fe45c880e708763074646835d068e144c0fb872080df335c1698a3b05a601bc0148cd7199e0f1c1b085c50d061a042e68597084e27cc1bb89de884f00a466b83610b8a1a0c4e483cb9b1201121bbc49706ed0f1e1d2819781ca065a1d2c3a505820eae47f82f10f610e9617a82ed05821eba1d0c9cd1a52275a1cac2710e450dde1fb8bdf13450d862d485ab0ece0bb448342e1931a0bb44e6406f834e333c0f786bd00dd0a16142896505e21f4a0f0c1e112d60bc43ef406f999e335c03782010c8600a40e585c50d022fc41b0837705c20e4c212898705da270a1c9c98f05da273a170c0af084a0b8417682bb120502be1c989d3015e24521c9c2ed057624121b0c64306c224f4212876a86ef0ddc3bb406f80de0de60d38cae86ef1c441ca8d1f05da26821b0c2c1126d01be66b8643199e00a436b836100de2dec6d4804480df333c0d381ef150601ba1b0c1e113e507be26f81ee83c30bd417687c880df335c32180290b8a1a0c3298ccf17de069c36b836119aa0784037823883c30a144e0406f8b1e162c2e286890bda1a0c310833716c60f6426d83a10a2a0d3c03784dd03c238321b0cbef0dae335c0e58361155e08e21b0c28505c3271c0578912850b0bd417687c08053069c60b8028810f144c03c8dc48053335c0d380290472021c4848253030e077c0cfc1a71212094c0c38d8301020d0c63e85f5088a067a0c3c033005a07840f5408184a624240d38caf01ce06140f08c570101021e04381870403144c0d3890919aa09d412a8c7d00fa088c100822084ab29045df8201848e082a0efc1a70c22083c0c241879506021e66b8cd50b16061c0ef820105c21c3c04386f48403061c48480d119ae165c4d38799187e15cc2d58d53127d077e0c38cd704720e4c380419f99aa163c2c88909034e1a7c070818509be078426181e306620e941b6418799aa242401484df19ae039c0c382dd033e0d8411c419f887609dc2c58591082e1a541a58720830f24240738cd50b1600a426f8cd7030e067c0c2823f0bbe145437086391a7e17120cfc4bf0bbd061e66b860c830b33540d381eb1882015c6c0808b0df9011e023843882a313c41c6809d01e60f2a014c1a70b4200a4484829104a61b1c3588d8101660c62031c24703d900a60a881a70b4200a428981f71212335435880631482002c63e40638a261684358820106f100a60d381ef19ae05442d08285039612cc1a18cd50e1a162c358870100c60b8434a80470051018e66b8151034e07bc484870d0e02335413a858f068609541bb8add0c2900a65ea8ba1176e2f840148185033e180c305860500c6061c5f481df17590b86643844484ab04ec1ae83ab037a0b820a8c4f7034e07bc2d08bf502a107be288825703de3104111415182a2095466b804519aa164420b860d08760d86362863882a3069c635815116ee095c107852f08c10546635834b04aa335c02281a7172216844848cd500621c4c20a858b0b1e1ac418f86010f4a38340a883c70459095666b8045034e16842db8c4b0a7e242466a80e70b221ac4097860104aa054420b836107d6110c5a881df084e17721b0cc8708d60fbc5a8836103be00646cc846d0bcd14fe2db8cd7008a168439886b10b6e1cc4635834b1896069c5c8890900621c4c20a831f1c1a14fc300825502a20fbc1164601834e18046c047318b423874472402b83e61ac40158d8081eb14fc07a472d89fa299434f472b8b420fe46b7862f01be1202306c9a70e01128e251860c8e53341c1398cff0e4f037c144472584e216fc391c1bf0551181e303840109011c862d0804d09010ac668382b08d8b1e642cb89a7187e16ac362890f12a6252444983dd066633d457487ba8e3b06fc2db82a88e2f164453282fe8e2b384c34f833f15d10e4e2e5856f0b920e4c2e282e313191c4e1dd82b3052d1c3e169857c810f0ddc61f85730b56021c34f83b786ba1a521bbcc3f0b561c8217fc275077638ec1bc40af8b56171434485ed0d0619944f18497076e146454d837705fe02ba30ac5970bd61a0c66d8c3f0ae6) (ReplayFast.packedGroup 6 0x151c1f5803f021a162c1398275051e1b6c01383bb03ae020418f813704222eac5ac8bd3085603d415080b8821b0a4407dc313016b168463f404d844a00fc05a829309d613641498cff07d6009c07d85850696013207dc41b0856043205ac313007e089407380df016a0a3c1448085011e355c27581790c1902d607380b50a8e0fac01f829104ea13ac1b781d707760d1c36f806d1aae03ea124c249004d0e461128129888a04a21b7c35d09b1020606f83f9085e105404041e584e2168422283c0821b04340f242bd8b0a013214fcc531996040211cc23904931114108412989d604a211cc3f91799086620a855883cb03d459641b3893e06ca094c3eb068604a20d9c4af05b20082040c4e707d62d4411c80811266071c0d98a3e8287127c267409d813a3142085c13716b22dc40858b8c826f04dc1eb83dd10b504de43583d910a904a61088128810308e442740458d1e0a7a01fc045007e079414b4045807e02040708c090d1a0af402b403f807e02042d0844302e617d422080e5028608642e8403f849200fc61b8b5b02320a0c5b78b9c807f011457f8391007e02041b78163008a00ec1a48321064604dc57241639c2603940b14391807e16140408bcf0492322460b836f0692009c18f822d075233ba1b7c03f052a0202181c23503e50a561a1834b18d603945e782950831092611284eb010200fc2708725008a360c34f832306422b9457f8137826e1142094c239025100fe6d38081044a09240b98de718560f1401f83ee849316840408bc90ba208941f58249042204a411c8bd509ee2d6c644819903b2085c5dc412987d604a2124c22507d613ac27087250b56089427084eb182e009c1b684c304a607aa108cbd517c60dbc5ad41c79492281c1ed8a2c830f2f545a985e716b503d65c6836f170902e64148337104d02060c380810ada157412f80b881671434624408199ba0202039c0730721020e599859b02222ca45934081830e16840408639172232241488c17052e0894022858b04ea02cc0e380f50ba2369c27281d7004e0c4c14184150606092410c82111b2a0c54675848716a2304c305862315be15cc1b78bab1726020c5da40f5852209d414b80e71912305c36d8617088613a468b802715520cfc1f5822c8167061c31c8297052209d41128c17191202046d3849d074a03d418c80b3043503d62c7858b0492318c37b801901e9060e42488511096060c426430197d20c042304643867e20141dd46398626061c31bc2171891061e18982530aba061a2e6ca5114b229ac55e8a74830f173418781868c2b14046028de1094a0262280c5010a0601b4265461196a2009a14fcc09052d00e601c85fc830f0c4c12d8186853b0a7c150829d16f90a7e14f8ba68c1b1b6438f45cd888213ac2e6460b81f621620edc1db062518165ce8111171d180e00e800b01d5180663e82968bcf0dbc5ff8be28b9b173414145498116026c0bc4187830e179c14b8c7d08821734016828281eb162c4738de301ea0d6c2a445e78bce079634781e48bcf17342208187050517360228271030116e61a9854317d10f0e1e183f0830f061c27545ab83ce0c4a276c5bf0551074e2b981d311c62ebc2768ba88a5b121464a844c86030c04296436b82260dac559459b96622aca1b5c36f06d62e1a2cac48519d611322c2c03900760a5a2b9cb55167e13b45ae44f987ba13e22b6c02f00ae039c14b4567882a058e19f816287ff0ffc20b8419067e037c17f8a9e8abb1a3462f82968a9b0fac1b6454783b6318c1488daf052d14fe2c783308947163c25084a281ef0f6407b4059867601646c9452d8a9a292a295c3d714b113f61f886c9063113e645285548993166455b418185220a4c01b8180894f13241564237846e151a24ec08109d5123e60c86c888e3166c33c8657067612ac2bc823088db0f7467a418784a6242466781a7030e31f2234c3dd0ec511862ca8a4681ab035424a88ee88bb11a46c7443787c632c216dcd6f0236325c592845f086e0b6c2474233977e29041198b4a8893169c2d489d4884f009446143cb8b7606fc6cd852b09be11721e3c19b03f10eae1838552858308f42ef42699a5627b2133c067010a0244133821e844301ac0338220807b00f4451416385fe0a4a091c7170525006e16982c100360b54411410986ba02f6222842e80df162c021c4450d2900ae6e383a31595006e160801b198d00a60b18bbe80370b0400d863700520b4c48c891b123e125c2d38c430a2e1aac3418689145e19942f68513166e244a00dc2c1003618dc1698257005216842e4891b1232169c62186830d1230fc32983ab0cea24440378d9304d1006e021801b058218dc01481a705a6247c48d85a711ee00ac0fa8a4080872ecc31b402b922a2464212891280370b0431b802900860ccc0158e1301ca1cb400d852d0ff61aaa023c56d01d5006e2dc801b09ea33dc2388101008d01be0d38d010d06194c6c8833300861a2412b85110cd2088c34b8515017a159a015c02b0582331a015c63700de19ac2e286890cc2042401582d70cd608e40918da913b90b5e0d382bb8a22095c1e342698a2224ec33485150aba159a11ac2350391042615d87670056171434186530ece17242cb863700de0b0448a891712360fdc24e82d704d20a440cd8d2b1231010e1b08bcc8057))) (q (ReplayFast.packedGroup 6 0x36006802f1882022c05d85a119aa069c2c8858b007100366678027009a0214047817700190136013804d0b4202ac4848107017e2434085cca50035042600d8112820f2be45928d5e815702ac0268cd51212164429689090212009c0268da701a2048c0858107021e3142091c711121a048c5bd83a70509048e37a8799185a264a03cc36300f102ae66a89090b2209d41dd80ab183e04aa055ccd504ee16440268595004e242421d8d5f19ba006c0554113921a02fe5be8113168502ae486810a809b009c0bd804d010a00bc006c00d1aae0452026c02719ba006c66a81a70b22162c13980fb0246111466a81a70b2209cc2c580fb021209d4484802702f6039c1dd804d04ea02ac09480be82570d3427841298b160eda026c90919aa09d41dd80e7034e1644139858b01f6042420a8cd504e609d40d3802702f6110c58180ab1b4e0d741f584290099048e0bd890d168604645cb4111828a13c2086c08b0391042e085811902222c8a085cb7502262cba084c1a70576137c3dc40fb8b4200bc62080bb011600e207acb7d02222e5a075c5990c4d02fe00e81050e7d024e00e809281571384181812e813f0f4430f802081270e2c09540839aea14c2040c3831905015e0a585fc807f0e24237402f805e015c01682968073086c111850d1695009e07d8027052e302418c8027191e0a5a013c03919ce2ecc013803f0b8200e46a582711af2168466b8c71010201b40428093173613442758239010502060138d7904e200fc2e080391a9616846448c71034a30dc06d8575017a14c4521808081071d4c3a3874d074e1d22040cc93094a150c222808316a60c02013c03919ce2ecc01c803f0b4202040028019010a024c6c18d071c2613442758027069208e2040c039007e02f400f801d00160204139877d19fe333c0418445025200ac0448c510505020601c80bd010202ac04f8318817b1a140d281ad0cf9027e01c8169053e05bc013803f0b42007c00e800b017a1b9401583e509a2151404f820a817b100c27585a107d604a407282930b160dbc0c98b41021502ae04080390b422fd40948637195d020601c803f0d3e069c66a825309ee00742018caf0b16020204ec01d0b7a0422041c5a109d6138416c869e810307ac05e84c309c101e66298630808710ec08d869d08fd00e6189803f007217041388043062a05b403c811b1b4e1cc203cc5c104e235e461b8c890b42077c2fe8181002a0ab442983b508ce0f7a01cc31304b600e2026c36b010500e6021803f0072369c0d381db09d6013418c8b4102da0a7c05583430139013605a80398626010c148858b062a164401f829718a618c46d385a1009a163c275808100f200e404ec199170a044c5a640798876046c18f847e809b0c4c12682970522010c0ba8d830b16164401f831518a605b431880a106be04da021c225008600fc2e08271009a01ce0c082aa80df1b8c0d9404d808632240d2804d0a2600fc2e082711af230dc1fc8d9701be190c62c806f082e128c155809518d23332037c50b100a132a021c04d17b20c4c0218073009a0f0c075806f052e33fc149821504ee0af41d68327056601e2037c04d00e6010c1e180eb00de346404e8215006e02fa075c00500ce01b405fcc310759027601f82910b22162c04e406f808601cc026803f0b4216f41af83f100de02fc10a8037051e31c470c40bf982e0a4415e807989d60922037c043007e0d7c126825f014200fc158804306ba01cc0864043809a2f640398079008601bc270844503020a0a037c06f007d01e62d08005003202140498d831a0e35c426884eb06921842021c03f00e6010c1498291006e002403c4043807e16f402140798b7a12442228c1c80e7013401f8bd900e603ac05f8d1901ea01e414982bd166901e601f80bf1a322f642d080e701be01e40d28dba80f30cfc1ac867f193601e426840f581d600fc14882bd05fe0d6427e867e817f0d7425182ff099d01ce02680bf01ea1b6c09180bf009a03d436d804d17b202fc07a807301be13a40a180890202123c274860c828708b42b38b5081eb2f6401f84eb09b2133c25180eb8a26201205fc04d17b200fc6c183ff0ace374406f80bf01d60acc189824d04be085407a80891816040420984390b0e2aaa07ac381075903ae6c183ff0ace00fc1fc8c170522163c17f802709c20cc4189819116a102fe0268d83007e0ac41e880f4809b00fc02685c104e235e461b8c89044a0fac2d080bf1926335c0758143079e11142fe8181181d050e01f822507d601346448c371af202fc66b80eb0b8203fe13885a10bfa060425340eb84e217042d08c9307f2037c0c6851d1b7601ac036834b09d6050c26384c504ba10ac10886dd03a61d3a05fc04d1af230dc01f80eb044a0fac0268219191200fc0f28c3709d2075c2e082710b420fe4155818d01fe13a4644819b004a0a842a48179038a02fc5a081828543322401f85c104e20aa4429831083cb00fc0268d79186e03ac13885a114861ca40a1815081d703ac00a81e48433335c026409d888a31f400583cf06c60274219413789c204da026c31304a601320ebcb51043208b209bc29103e209d40e4410d888a11cc21840f58946133c13b82750e2502e61a18610809b01341c840818522075c13a8c62809b013407d8296809b089402684e90626) (q (ReplayFast.packedGroup 6 0x24c061800d04e230dc64480e101b6068c04182810995030e16e80468127011c00380c3001a30dc64485c101c2059a023c04d0b42346c023406d99ae33540af8192808f01b4049804680db024c00385a1018600341388c371912038406d81a302f201b434f40c38226001a049c0071a96039400682930726001c1b080e51c4d01b61c5883101820d0c69a816c800f333c003804d99ae0032017c90919aa069c017400784ca001a023c10b008b0d0c012843d07d601b2003c04d0b42024c02282710b760214023800701b102160888150809b30dc022c09301860b5c085809d004e0214022804c81872424061809307f6054406f80e709e2007c1d187708187242404980270186122c220802708c616846ee80f301aa174206cc5bb055605642f0402f81ce00ba049c0d919aa09dc13a8591012500be138802e81b30c3c08584e101b1064e12b851116ee11ec12786fc81b3110406c41078582072206cc0250686041c5ea40d588c6030c24685570bc5030e23180c30812036422586bf19d502762e585c91349011604e80d5092e083c0c885eb0d222674337866314ee2cdc3fb8a4f079a01120c8c2f505da1f3206ac7e313de271406a89d0821716840138cd70215006e300802d0035047e23b811e806706140198e3e82ff00140bf418d819e0ef204acb0d012a325a0c1c2a50c19049e284809701820e2c093852708f105fe00c834918b1025e280806b0996025c0104179811e35d40818c0c82ef077430641759a262e920b3c0db02cd05be25686570d12050c2e2416784e21684418808f1c21058e586809519ed050e16984488253060412e4123892a12e208ac3d30475044e231870502421a7c00f800b0181043e1fd80e51b6903ce0798c950e6632c2086c50b189102ae055810502ce200a084c71913dd041605587e28203105c2238c4c817f00a41998b2081730cf43818d7a814f264417689d0813b044c04cc9f105ea201a03cc41919e61624543406d8b9a041c5e840518ade029a026c951057227a2022cc3f0099006e2708122801b168458b801b04e632ec006401b808a01442a18027003624340874051801a027414980e5004e011403680790d3e35cc05c805080f3036c2e182910356168400c883080a31384028406d801a027414980db052206ac0d1804500da02fc34f809900d2019c6ba813f0b1a161c03c40bf80da003404e8291034606ac14980db0032117c06040b9921a04a438887fb084a0b4c551409d834e0034022858f1aea1a7c005802f84ea1384091812f021a00ba022cccf008a3352028c441178901162c8800d021209dc04e8105017e02e4028856108822bfc022860480a302e405f859100da02740068e0d1bc608f408080510d66112a080c2971bc60774706823d003209dc0828537020102e6005801904ee027408280bf00da0034072828f01720d6c220812f037a073c30240b9817e38346f1823d022a00342548ca704ea00bc07281430171045605f8e0d1bc608f4147800d01ca006413b809d0b1616440368537039e041422080fb15c902fe2c8800d017e042662a869e817f09dc013809d001a041405f831f098612f45748441053a042400d890d12b6257c44e89608213163c2c5850d1bd502fe05f89088203073c08a40bf84ee027408280270b1e162c00680e5088202fc26e81e3021215141a1838b02c502fe04e800d01ca110413b8105004e040400d8ca7121a00bc05f4101851e003407280190b2201b429b853908ca0e2c0508163010e0d0a04ec00d0b42027414882930356036c303409d801a01b42de859118aa325c22f869f064e1a62036cccf001a009c080816f00da02740ba8cd516ee0e9433a41758a12129427f8cd50cea0c9c706416f80da057e26f82d6828b125425b8d250959050e0d3825480db369c036814302de0ca400f815e80db050c195831f001a2ba4036809d028905be0068143063e2ba404e806d09c20cac18f8145804e0d741f5843d1606051400d890d0b9a2f020b6c5890b0e0cc20a1c00d02860de41a14143828633540b1c5910a7d057e66a81a70b1603ec0914143801a0c84197815f013a009c00d890d07d6050c1a98bbd17862eec1b481c682bf0274252838b028b143427f414395d205140a184d2828b0fac57480271606050c26e81e317ed050e2c585bd052210f40a1409d801a009c04e810185021a7a04ec00d013a01b40808145003e361c5bb41458c820b5a080c101013a007c69b800b034e04ba080c4cd013901b603683270d3d02760a28bd9013903d633c80a50462195c205409d804e05b40a285a11802006c2a18ca7190a243407a800d028a058c0b6802705021a7c191809d02bd03d60068ae9004e0a040bf869f003a12845558101087e03d20b6c145001a01b41c0869e82bf112c22883d30c39050e01383eb052a050a0a2ccd5034e09d40a28b770a5e0aea0a2ccd50b1616440d3815f001a03ec6a08343004e05120afc00d034e32bc2224119968a04645cc41458a9a2c0a0a1cb0306da07a456041378b8e1912095cdf30439043e2708b66820f041c0878a628253264c4b382fb05fa2412091c1f3046a07c2089ca6914ae2004537410f866a0cec5294107866e0cec52740bb94a2071a049c6c301261c4a055c16102be2782042c95f057227d2006cccf0019013649c82b91389) (ReplayFast.packedGroup 6 0x62e372818b177d031e0638b7e803f147400f87a08333172c356418b83162c2a0cbc3850c9506561718cda830f09bc375416783a22e920abc54f1535030e2bd8798816f0e142858c25171231641ea80b70aa214545d8867b0a0611d4061414d87c61f640a6412b9ad604aa098c3dd0d7504ae28983851802160c2c0844b08a237240ab852908460f842fc40e5870a0822021c333078d00d6695879b0ca100ce0cd8aa480270394009402584e217042d08042802700943578025006a04ac0098c890f3d004e01a8c89004a04ac00982f50ef5004e012812b002600f40988025025615ec19b8e09112208a401985fa807b228417b87d680270094095857b002600f41d385fb006608a409883d7073610d41cc4013804a04ac01a857b190e004c2e082790262028c2fd859f008504ae072812a82bf0b4c16a883a825700940958d1482a30b34451412b8f3200940818051105d025e06780971b6d043e16983e681cb322401a40d98b7614d40df80fa80eb16ec0678525190201d2064c49f07e501d608b81670bb900d6012803501c901b637d83691b9d00d601280070eb9009665580250192322426a4025995600940648c89006a0b5440882f70f1100d616a8225019232240128cab00ea00d41d380d905ee058c145879300da176c01983db0f2e34e43c840d9991200d43c1881d10260bc44058d2f0bb600cc0fa882100022664336818e806b205417b878c804b0b546558025006a1b7c2ba879910bd00d603a8cab006a0094644822502be1e642df85970f9636dc2af85150a6a1a8c2f5866f1c7a16d2012c0271956043c3cc8051004a036201accab00ea03246448225006a16ec6db83c9062618cc11b806b00ce31ca01ac187006a0b2c09585c70b962bf46ed88988257165c31286350f3204aa01ac59702a206542e385cb0b62376c01a41958f32217c439813510a1054641081510b8e35520c9c4950c6a193c3838d2a830f0b540afc2cd1029043e08782cb056e209a0a8c81d02a2208206cc82d0596221a028c39d066e014203ac0c9191208940af85bb1b1e321c6db83c900ea18cc18a8313090a001400a823701b203a40ac8591054e106425f86b716e5057e16680c9191232ac11284d5030e1f2c2d282d503262074408865501661a0c34480010cca17b424b815f0d55061e0648c89195613540c3819385860b541d388108323125436541898b4a0b0c21285a2830f10ec32341858a6a1a6a087c10f102103260138cab02f9000e2cf8d0d1a2e126c1998003019105f616a860882f310ec16d401d803a1012040c4a5010105b61fe8c1e82cf144412540c19aee0302095c8c911e6237421340758a1a01d403580050255058e17b82ef0f0900d61658836806700d40198d0282bf14641aa403f8a1a00fa0a8c8190f5220420a0c2d30ad104e654882c70af904962e286830cca049461f87990b921b4c57e412982fa0002092c229002615ec2e786a8823f30fc2e285c90d06000431d82c70fbe319c1d041138b52169c299844880eb36dc1e480cf0be2025a01fc4f500ea00fc0cf83df03fe0872088c7cf1115043e15f8880806b061401a8e3e820f188432f41038012001c16982d51085039e2dd84b48127036c13885a1034a2b741fa8243173500260498009002a023c22981028013024c0738009020e036c07082710b420a8c20380bc81cf16845fa80930012044407381070b4216ec1388027034a33741408add080e058c155811f10ad039e0888093001216ec13885a1035a069407380db190e0362073c14109f6158a042c32d03dd0026004809301ce021413885a11b6e363c170842d045d042e286806e810b039c0498271010a04a2073c0090126001c0898085022206242ff80910137041c30184ee810b044c00480930b7609c46cb83f9032a042c2ef4009812616ec00482710249002608380930b7609c400480730b7609c42d08697061e0212004c107012609c400385a101ce0024088818104ba07745fa8603068a235421f810e8013024c08380e7001216ec13880070226071404d88570555044e04985bb04e20aa2073c5a1012609c4083811304d6039c06f8111034a185c04781028227041c04985bb04e2001c08886f9055617fc04d885682233224049410382060b82087c02509d6061a085c0070b4208bc5694107986e024a07dc49f1bd503ce56480e585a62daa06ac3171ad1030e10380a0812f14f429d80a08127009c0038ac905aa001c31640838a12353a036c78f0f160e9c3c4400d867a186a005ce1d0522069430b4007999e001c00585bd072a0032022c0e70511003600682dd0017001c041800b04e21c74003400b800e16dc036810b004e168404980c305021a7c00f801d0016101c62581a7012e08cc02240c3812601b401381a70186242204bc5350a1a025a061c43f02f631f46af8b48812701b40cb86c300da069c66a8909172209d4087871307a2251a041c725001901b666b80070d7a0032023c1910fc60bc44b7401b863a0eba003cccf0036001c0238200809b0cb41c0845108962b1409c8abf075d011e61180068037001c38a801a805f066c075401b8036168463a8006803700bc66a82751212069c66b801a800f011c1398cbb000d011e026804719ae069c66a806d0b22162c13a80fb020e07ac1238338808f001c01385a1008e)))) (q (q (ReplayFast.packedGroup 6 0x16fc0df80331156110c52a8b0707ba2f8c5fa83ea813f18fc1c74033901a095c625852303da0c2c01986ea80f7054440680030282125462186830ca618ec2218a551b16345403d859d013e0cec12b861303f20e5c057407b82a2050462186830ca6125452a8d8b1a2a110c34485ed0bee20340b6836517ba0d4405188ab04ae02bc03d81a303422efa057c17b077e2e72051c49507ba34ac2558be30aaa066c199823f03e6381420f409f887e2c240a180bf02f61dec0768c3f173a04b45b940938b3e035c0aa83f480c706ec031408b85aa1bc2043cb61023a30fa039c271002a023c588403d8b7e09c40394005800a0882001c08b004e027c2e0808b04e20a440d2819b186e00dc2d0803d0a22000c08185a50146021c03780a9002e057c0bf80928153278c2128a9c813709c414881a50135028e13884e71b2e12ec70d409f8006022c051809f04e20a440d28c37006e168404385bf002e11f42b140a384e20a440d28c37011e024442b82a7055613040e2409f811609c41488c37006e069430b8d4b0b4209ac043408b807a000c112880c810f000c273403d800613aa00dc2d50b69005e13885a10b7e06040ef825d01962c62002c017000a06ba001c003003600f426f822500fb095c2888007028212542d3807d029a14540438223188207ac2e281b1111d021e00381410b4e1254417819b1892167419d8bf90b8901f6003882f0a22345422e830b014631242ce403d995613840df801b0006001c41785f7005600f4043807d0616022c0ca859c811717dc2e0843b0c5e05b417582a880fb1a6c067839e807b001c001801b0bee20bc0df819b034206a40f3803d06161694699859d087635bc0d18c1b01d2014607e825c807b144c2e0869b019e00440c2839f1616089a015c007105e3454283830b0146167421d83f90202091200ec0e903ed006e6558003000e006c289802b105e05442ce8445067600f426f82570282007424a85a7188636a434186eb0ca607e40cd8bbf044608742a0807d04061c2c04f403d800e20bc19d84e1115606fc1ee898b1b12265428a86290d0611541b88cdb069e0c2c36886f28057006c2cf8c75005500e607e8cf88057001c00d8513115600ac1858cdb021a061c344402b800e000c00d8151105e22ac27085f70b32004401580390ef615ec2348b81027100e62cf83f90be6144c2e087bd0466042c454838305d500ae2708011037e000c00d80070bee0fe42cf85c1033606a401c802b067e386c1f9402b8a262cd402480dd010200aa01cc57b1aa1006e00381b30006001c2cf83f902a2345435a8007105e0cdc1eb80030b82108427088ab096600e4185801b047e22f433886770c561934373837280730cdc1eb85a519b6141426d868306ae041a00dc1bf000e20bc008801b033607ac6208cd10071006e19b83d71a4e12c42b8865901ee193437340038006006c2f7801b0116000c0578051015e110400385f70036022c00184e1115600f411f824701860c2c0548a9b0d121bac2f68149027d030e0678240807b06fc2df80070b3a20bc03f8bbf03362e0c699816b02e2169401e830b0022062a057ca830115006e0578253003502be001808b0a26001c41781511506167419d80af09be095c0898141177e171424a819b17f102be003882f09c222ac2df81bf1316362428a868301f6171405786ea8117000c04585ef0116001c68a80c3074e1672061c6b5000e20bc19b84e1115616fc0df83d900960c2c2d2850516f21bac28a850d01f5012e2df800718921434375804b092e1454397408b9956110c0038d15105e05441d3839b027a1672028c25705bd00ae0d081a903ce00ac3728d87041617940458c0a8037006c0df85bf062234745618e0280870aa42c88446800732ac001403d8a1a383c1bd80fa803708942704003800e166441785f7000616fc26f81bf034e22ac00d8513007a010c028830a80eb36242ce40518b7e0aa413c80c28087144c2df801108d6033c66880d91616094411380a0807b001c417877b02f6110c0a883dd1656010c18587990ab6115c01e4043800e004406c857b0272186455083be80371dec0098d1503360cdc0288d2705ee0bd42d488a08007001c27081130282144412b84950252000c0a6851500360c2c66d8bf30d061a2422a86530cc206740fd84b9088206c4153877318222dbc20e804303d5006e28885f70b76045c6458437019e01d410286eb00360ddc1ba833318f5000e094800709c2044c417877b0b8a1a0c31d800301ca167419d81cc81cb110c09280e5032d000e089882f0b8a1a0c32984430b76374c001811e8253001c0a084950026066c0b740a981521952092c1130249047e08985c50d0618ec0948da90bf6047a094c00102520b1c30989cc8103020419f838304260ec205fc1130b3a22ac0a084250b8a12540b78d150d061a240cd86530bda02fa014cdc707aa00a42aa819b061a34ac45341b7903622220d9c59d074e34520d5c06b10c105461698150834f09ec0dc82a8827f35cc0038dc715960dfc063816b034d031e03f8d2d018e04fa0d3c1cf04a207fc3724115822a13fa024c1a10352012406b417382e616842e882170631048609080c0834705b41be419f82ae1baa058ccdb0d1217b433086830ca6169424a8d2b16421bec366851b097212dc05881b70635) (q (ReplayFast.packedGroup 6 0x1ca015c3fb06163394417845506a2152a010c1bf0b7e0fec56182a7019a056422640198006001c00c8043005a00ac0108075009e017403c876480bb1704001800700ea010c24a8dd314f601742bb8dcd1702034c05c8d1480bb01d42cc85eb174600343378333016e3452010c003000e014403a80e70b66125400180070042166418585c700c601744564079899220ba015c003000e00b4015404f800e010c0038075009e20ba016c6b5005901de40d896e80e704dc21a800e80a3235c16289d8805b0064028802c8087010c4f740518006001c53d80210b3220bc27083dd00a20c2c0398d630a2a2c74384407394f6008441783dd0b922c043b28b8107d501461ee85c700c2098c4f74043858a23c2016c003000e29ec00c80210b3220bc270844307ba2c245f1808907d600b42dd81a7008605ec3bd8b9d11060412021c16d06fa0d04071841e805b2afc1fd8ce501f100ae039882e8033006401584df1c1606a4028402b8022001c417800314f6008400381cb000616641ee802b036e22b42e5826280570f742cc82c50e7a1d044b785cb0332358c68886190c920ee4115816502ba183a010c7ff13c10066008802d00320054001809d000e0f2c2cc869117e201ec0154019805a110c26f80770b7e069c0df80790086105c00c82a900420c7c6f1407b858a27440fe89d8805b06fc2df8ded005901d651e89d0805b001c4178003005a01ce039881b058a172c23888d080e727444b785cb08e100b6003800314f6110c2df81a7037e1664021814b082e106400c802d01d1006613e80c5003100b60d1849906fa0fac016831f15f631846b1403b8ca2194c5f8866f0075019e45688fd00ce23c2036c6530c7612c41468410809f0cec2cc804f0c36171c47e40158b7e06fc00a406b91fa0bcc4fb40678322198432786a70ce200ea031c3f7050e2f1a030c5c70a36358a01dc51b007501762d784570b8e233402f404f809e2c842bb809f0cb1013e2cc80a5051a03d2025c2f3061a238445e88c6808327bc17988f080770eac14c403394b60cf453640318a860fac270835317ca00b605d8a750a562922015c8fd11c222b446b85d9112d00760208401088100660df825c802b137c29140038006009c015806b003a000c003802d0006002401580911912001c0478271002a0abc2ff8e0f011616940cd815f0152000c003801d00560244644808f04e2005415785ff0b7e01cc00c8488805b144c6b582668057000c013802a803b000c01380031912066c00381030b8e169400e851302be00ac00a82810062077a015c003000e0074289850d020632240d2819b186e00dc2d0802d1a96185c0a5802b021d00c66838d4b010d00b600181030b4a32240cd80070152057a015c5a519b6278c6a8868303c20bd4329806104d1007667780028037069404086168027383c63788531c35001619680c107160ba46da400380560074673802b002600c40158225003600142ba87cb033e00c4015804b04b200b40768003194a0174563402d80563124009c01306250076015804b04a6007401680330a262a640c485750f9500ce015804b04a60014015804b04a600b400e8003044a006c11f80330b7e15d43e581891536336c03f86eb0d120be42f683df0aaa05a41ea80c7076500b601582250096094c00d8c490a1a1bac361857502ae1f2a00ec02b0096094c00980050056012c1298013003a0b0c112801b047e15d43e5879919b62a6c34186eb1b1200b2009c513042e004a00ec02b0096094c00280030056089402582530036096401985750f9600ec0278013033e16fc24f82f90fd6007201dc003005608940258253003608fc01985bf19b62a6c34486eb0bda127c2a985151942304c269401f87f2167c2df8de50be6007c0d7803b083900b66ed802d022100761fc859f159e00741f9404f87f2167c2f985d3035d00ce0158225009608fc129801b0066169c2e286890bda154c28a851b1b6e1f2a025c313005501260358067043d00ce16a850e806332ac015402d8596058a015c003101a17dc025802d006606fc52a80510c5e06a42ce803106762bc45fa802a806700b4025880d028201f44558421190e02c4185402d809617042fb880d0006054452a8049037e00cc45583dd00a206a40f881ed005a08fc2aa866f1b12167403b8e3b009d01460df813b025e0bac02880d6809f0124406800300ee167c52a8151037e012c2e0803311560f742fb8d1507d60cdc5f18bd30be6070c01880ef0125012652a814118861a0c03a8a550282054462186830ca6237468a85130d1217b42d384950bee2034027807f00c622ac12b8bbf0336278c02481f880c70f7469581330aa9013e52a814102a2310c341865311ba34543bd804f0d2e22aa027cc430d161934098404b901a000c02781bf14aa012c2ce844106762f5401881a905a230c42508be68097012c5418d1480931bac19980810091012e001880d00f6013c0df807700c6066c52a85bf006622ac0258b610b4a0c2a031c03103e204bc016841c809f01ec0a0849514aa013c2fb880d0006144412b815b0ad6159468a83e9031a0cdc056830a809f29540a08495028601ec2fb880d000622ac621816f0d061a240cd86530cc217b40318b2111ba0ccc036804f1a2a0c2c3758513019e025c18e87a280f72034001815100f6) (ReplayFast.packedGroup 6 0x27dc4f785ad0a4203c452e805900ca0512010c895108221ec4388875092a148401080ea802b000464481a5035a30dc00284910b82066c004803504e2168400680031a96037c19285930926005400b80411ad219443318029859e04244fb4017806e008c43a40158012225402380ea800b000461b8c89034a0014014843f006a06b400a80db01090056138817b0302005c3024005800232240d281ad033630dc068801f006a00240068003000a00ac00a8031006637344d4802f014e0b3c477849513dd00c656e85110012013200ac001186e03446448271035a066c13f82e70006000400489a9008e00ba002c00d000232240d28271186e003c2c481ad0336007c01a80090006352c06f800b002a00140188037024e02646b486590c9a0b3c4f089f713b21b3c3f1403790820bd43ca4031802a066c0188036800b001444a4037804632dc43a4015801226a40238015006300240184033859e2712018c599006100ae436884110f62194015886880630b3c4f089f713b2041402f4015907a21b4420887b002a21a41728834803f00d4000800d0006007c018803d04e2168461b80db191200dc2e080bd08060c940cd8d4b0012290c271854306a62fd434e8bd7036a05d4019403d93ea0b3c43c4031803e00040018c37006200f4644803704e21c9a018cc89034a30dc01b84910b8209c400485a10136037c1928a83006100fe06f8044805309c42df84a3089d007e000800d000600a46448c3701b600dc05e81a5010a007a014c03f000200d413884ed0b7e30dc13885a1009609ac0058028809716fc138803d0976113a01fc035007d010e00c89ee807f003427180011912000c0bd803f016a05ec0558b94807f08fc01f4041859e27c201fc00d000232240d28271186e003c2718003007e0a9c02a811916820c1c420403f83ba060a01dcc37000100d60138000805f166407586250af2125431e840f14cd007e6a5843f0012138c01685870b720076286838b022a0482000c00d0006000437782c90e350006006880d044a00344068003003a007c673800101da034c2758b72803f000c01f88fb001a207c01d801f11a2255c460401f800600fc006881f003a007c0ea81d909d62e8462f8b5a803f000c01f800d103e00ec47d880d0aea23f4020801f15ce13e200ec00d101a000c0178035000200fc46884eb00820cec02980430bea13cc00e83de808703b40698b6d1b7a2c7a000c0350006010c020803f00a602cc000849701ee2a0c463403f859200d6006880d0006207c01f88650aea21ec2e3884f006a11c201fc00d000621e4406859f109e15d4652887b10ea125c28c872f17ea2172017c4450006110c017803b0082010c00fc00d101a15d41fc85c10b3e000c16488fd00a60064478804b0f56373400f803f000208cc24b8153118d012e1ee859908da058444b84831a5e376c32481f5000219944cc4043859223ea020c2c9118100ee16488e0805f003440680030b32207c42788790dd21bb443683dd0aea21ec017803585ee0bbc3ca8dcd106900be2e38c391ac63444349845b08b2147c2f4402d84e230dc00781a5191100ae3528309185d00a6644827102f606040bb82ac80430c1401a40198b5a146c0c986710aa607540b340158b5a16bc4334011807634aa007c2ab055238ac42b400d800e000c006871b00d217dc6df873705de172c0078779092e094c01781aa801f001c2fb82530d4100360018007001a003c13086c10032373403b400f801a001c0018cab003201dc13c8ddb0eca005446a806b0022006403b8a7b001e010200ac003000e32ac006801900ee376c3b280110006001c00c807714f61b0402085171a5e07d43ea87ad01aa199c3328333051618d43378029009622b2007c517002a0a2c00788ac80330bb417788ac802b148469880d4801f0c1418686730bad00366558019001a321c0068003000e008403a8019061600543b2800f0086148464b8375105e0cec63d400f8006001c00a8019004201d4006800f037e137c09d84d7164a325c22f838d03f6053c0ad40158032000c003802100ea00340078015009d003e003830b0b8e003c00180070eca166431286351b2620ba007c003000e29ec2e3882f0b320cec64b8d0b06ea1a1c68a400d8006001c010807500320144006800f0b76033c08b8c8b028e02841f48083005a1d92007c003000e00ac0218051004201d4185800f0eca20bc2d98d931a4a0a6a007c0030032001c006802b0616171c021882f026a04ac68a400d8006001c010807514f600ac021805d0eca145c2e48599133a003c0068d6306660dd468a83d50cfd0176001800700a200ac02180210032017404b808d105e1104270836711b501760018007005629ec010830b008601d402883f7105e0cec0c8806700da1972016c3f7081a20ba015c003000e004403b85cb0006001c010807508e220ba010c019004205e42cf8d1b0032008408d8333000e321c185843b000629ec0158043092a16b428d8b210ca22fc432d85d51b9e048c22a80708057000c0038a7b00420064643830b0b8e18bc1fc843b0b3e16640df80c9093e20bc0b6835d0fc2345428a8e2e8043000c00c802111aa001c028802b000e1d9435a802c8057001c02880070b3e346c18580430b3229ec01580611a2a0f64417402d861616bc2cc8a7b0a32))) (q (ReplayFast.packedGroup 4 0x9c40078c370b4209ac0054015802a1e52008c00f0b7e000413882a90382004461b80db01c20212008c00104e2003c2df849f055207042d082710b2635e402b8c36801f001400082710b42003c6448011034a0252008c001002230dc07080db001e170413885a1064a100c05e40118002003c04d8005002205e40074011801e001400082710a1a026c6448e1d00360092007c001001216840068003006a32240cd800f162e004200bc2cf13a1003e0068001001e00b42c38c89186e038400485a11a3602f40d2801c801f00d40078003000200240068c8903362ecc008c03d06a6004402089cb008627da007c03b006a0004138800d1912069400785871766000464481a5001a14342bf819b04e20024001803d09c6004400b8181054d005e0d2850d0afe06b406f805b1682083458286148023210443d801110e10056434826d10c900160008271000a32240d685a1034a005461b8491002e036c2404017804200041388005003e144464481ad0b42069400a806f186e17040cd8035001a000c0c08603002e0104011804707da03fc2228dca804300041388005002a00fc61b4015800232240d281ad186e001424885c10336034401a8271001216840068003002a026c06d8325084200840208d690ca2198c0148d690ca2198c01180a7059e) (q (ReplayFast.packedGroup 3 0x66c0058e0f0ef200243b4800d0e860bb4011400d8336341c39b81730daa0bc401140098006003400080051912066c0058e0f0ef235a4329866f00121e04377800f0efe35c41678742801f14640c785530eae08fc28980488017003400280030eea0004644819b1a0e1cdc00487810dde00643bf8d711ac21d0c176801300461de2002c00104e21684007800b000a30dc06d80e10c0d0016005800f000a000400882710072077a008c2710e55002e00780010016322461b80db01c20694042400b80220004004800d000600d400580150082000c00b8001186e32240cd80d11b4e29740194015912a00dc00a400b8002) (ReplayFast.packedGroup 2 0x28003195600040be8885000205f40044005804e000e00180070009002641582b5103d001600080f280071d74000c003000a001c000838710de0b3c4f44005804e000e002800109aa000a002c00119561bfa001c86f059223aa000c0030002001468387371912))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21830 : (runProg 6 (evenMask 217) (s21830,get4 s21830 0) p21830).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h44 h46 h52 h54 h64 h76 h86 h94 h95 h100 h109 h110 h114 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u22 := (R u86 Z1076 86)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s21830 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5038,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1054 86),(R Z5658 u100 100),(R u86 Z1054 86),(R u86 Z1054 86)⟩,(R u121 (R u109 Z2121 109) 121),Z3458⟩,⟨⟨Z295,Z5316,Z295,Z295⟩,⟨(R u121 Z1280 121),(R Z5869 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3858⟩,⟨⟨(R Z540 u76 76),(R Z5419 u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1574,(R Z6683 u52 52),Z1574,Z1574⟩,(R Z2767 u125 125),(R Z4268 u100 100)⟩,⟨⟨(R Z810 u76 76),(R Z5529 u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u109 Z1902 109),Z7266,(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u121 Z2951 121),(R Z4732 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5087,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z5677 u100 100),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,Z2189,Z3620⟩,⟨⟨(R u71 Z333 71),Z5343,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u28 Z1349 28),(R Z6066 u95 95),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u121 Z2547 121),Z3881⟩,⟨⟨(R u109 Z632 109),(R Z5441 u124 124),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u65 Z1692 65),Z6749,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2836,Z4320⟩,⟨⟨(R u86 Z891 86),(R Z5576 u114 114),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z7562 u44 44) u52 52),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u126 (R u121 Z2998 121) 126),Z4942⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5125 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1200,(R Z5701 u100 100),Z1200,Z1200⟩,(R (R (R Z2292 u76 76) u100 100) u124 124),Z3716⟩,⟨⟨(R u71 Z369 71),(R (R Z5361 u100 100) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u28 (R u12 Z1404 12) 28),(R Z6154 u44 44),(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,Z2648,Z4082⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5475 u114 114),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1756,(R Z6837 u52 52),Z1756,Z1756⟩,Z2869,(R Z4463 u124 124)⟩,⟨⟨Z958,Z5604,Z958,Z958⟩,⟨(R u71 Z2007 71),(R (R Z7787 u44 44) u95 95),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3060 121),Z4968⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5151 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1226,(R Z5776 u114 114),Z1226,Z1226⟩,(R u109 Z2429 109),Z3789⟩,⟨⟨Z483,(R Z5401 u124 124),Z483,Z483⟩,⟨Z1473,(R Z6526 u52 52),Z1473,Z1473⟩,(R (R (R Z2713 u100 100) u114 114) u124 124),(R Z4168 u114 114)⟩,⟨⟨(R u12 Z771 12),(R Z5508 u124 124),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1813 u100 100),Z6911,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2923,Z4575⟩,⟨⟨Z1003,(R Z5636 u124 124),Z1003,Z1003⟩,⟨Z2059,(R (R Z7838 u44 44) u52 52),Z2059,Z2059⟩,(R (R (R Z3260 u95 95) u125 125) u128 128),Z4988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5073,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1067,(R Z5662 u100 100),Z1067,Z1067⟩,(R u121 (R u109 Z2128 109) 121),Z3505⟩,⟨⟨(R u71 Z320 71),Z5327,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1293,Z5923,Z1293,Z1293⟩,(R (R Z2501 u110 110) u128 128),Z3862⟩,⟨⟨(R u12 Z547 12),(R Z5425 u114 114),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u28 Z1612 28),(R (R Z6695 u44 44) u52 52),(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R u126 Z2800 126),Z4286⟩,⟨⟨(R u65 Z840 65),Z5544,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u109 Z1911 109),(R Z7276 u52 52),(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u121 Z2956 121),Z4910⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5096 u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1137 7),(R Z5689 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2222,Z3653⟩,⟨⟨(R u7 Z338 7),Z5348,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1389 u92 92) u95 95),Z6098,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,(R Z2556 u114 114),Z3885⟩,⟨⟨(R u109 Z644 109),(R Z5445 u100 100),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u65 Z1700 65),Z6759,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2855,Z4356⟩,⟨⟨(R u86 Z902 86),(R Z5586 u124 124),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z1962,(R Z7621 u52 52),Z1962,Z1962⟩,(R u57 Z3021 57),Z4948⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5132 u100 100) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u86 Z1210 86),(R (R Z5705 u100 100) u124 124),(R u86 Z1210 86),(R u86 Z1210 86)⟩,(R u109 Z2339 109),Z3759⟩,⟨⟨(R u65 Z421 65),Z5372,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 (R u12 Z1408 12) 28),Z6166,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,Z2655,(R Z4098 u114 114)⟩,⟨⟨(R u7 Z714 7),Z5493,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6858,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z2875,(R Z4476 u100 100)⟩,⟨⟨Z969,Z5608,Z969,Z969⟩,⟨(R u71 Z2016 71),(R (R Z7796 u52 52) u95 95),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 (R u57 Z3129 57) 62),Z4975⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5163 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1235,(R Z5784 u124 124),Z1235,Z1235⟩,Z2433,Z3806⟩,⟨⟨(R Z487 u76 76),(R Z5405 u114 114),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z6610,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,(R (R Z2717 u100 100) u124 124),(R Z4181 u124 124)⟩,⟨⟨Z787,(R Z5515 u114 114),Z787,Z787⟩,⟨Z1819,(R Z7049 u44 44),Z1819,Z1819⟩,(R Z2929 u128 128),(R Z4668 u124 124)⟩,⟨⟨Z1012,(R (R Z5641 u114 114) u124 124),Z1012,Z1012⟩,⟨Z2076,(R (R Z7851 u44 44) u52 52),Z2076,Z2076⟩,Z3326,(R Z4993 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5077,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1106 86),(R Z5667 u100 100),(R u86 Z1106 86),(R u86 Z1106 86)⟩,(R Z2161 u46 46),Z3546⟩,⟨⟨(R u71 Z325 71),(R Z5334 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z6014 u44 44),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R (R Z2506 u110 110) u128 128),Z3873⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R Z5431 u100 100),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),(R Z6710 u52 52),(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,(R u126 (R u86 Z2813 86) 126),Z4298⟩,⟨⟨(R u65 Z849 65),(R Z5549 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1925,(R Z7292 u52 52),Z1925,Z1925⟩,(R u121 Z2963 121),Z4917⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5103 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1146 7),(R (R Z5693 u100 100) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2237,Z3663⟩,⟨⟨(R u71 Z361 71),(R Z5352 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1393 u95 95),Z6114,(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R (R Z2586 u52 52) u54 54),Z3959⟩,⟨⟨(R Z675 u46 46),(R Z5451 u100 100),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1706,Z6785,Z1706,Z1706⟩,Z2859,(R Z4376 u100 100)⟩,⟨⟨Z917,(R Z5591 u100 100),Z917,Z917⟩,⟨(R Z1975 u110 110),(R (R Z7658 u52 52) u95 95),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z3031 57),Z4953⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z5137 u100 100),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1217,(R Z5736 u124 124),Z1217,Z1217⟩,(R (R (R u109 Z2346 109) u110 110) u125 125),Z3775⟩,⟨⟨Z440,(R Z5380 u124 124),Z440,Z440⟩,⟨(R u28 Z1412 28),(R Z6227 u52 52),(R u28 Z1412 28),(R u28 Z1412 28)⟩,Z2659,Z4110⟩,⟨⟨(R u71 Z736 71),(R (R Z5497 u114 114) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1773,(R Z6867 u52 52),Z1773,Z1773⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4504 u100 100)⟩,⟨⟨(R u28 Z975 28),(R Z5615 u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2022 71),(R Z7808 u44 44),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R Z4979 u100 100)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z5185 u124 124),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u121 Z1265 121),(R (R Z5841 u114 114) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u109 Z2439 109),Z3828⟩,⟨⟨Z491,(R Z5410 u124 124),Z491,Z491⟩,⟨(R u62 Z1510 62),(R Z6622 u52 52),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R Z2741 u54 54),Z4188⟩,⟨⟨Z799,Z5520,Z799,Z799⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z7165 u52 52),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u57 Z2939 57),(R Z4691 u114 114)⟩,⟨⟨(R Z1020 u92 92),(R Z5648 u124 124),(R Z1020 u92 92),(R Z1020 u92 92)⟩,(R Z2081 u100 100),Z3372,(R Z4999 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5083,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1118 86),(R Z5671 u100 100),(R u86 Z1118 86),(R u86 Z1118 86)⟩,(R Z2185 u110 110),Z3593⟩,⟨⟨(R u71 Z329 71),Z5339,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 Z1342 28),Z6038,(R u28 Z1342 28),(R u28 Z1342 28)⟩,(R u57 Z2515 57),Z3877⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z5437 u114 114),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6731,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,Z2827,(R Z4306 u124 124)⟩,⟨⟨(R u65 Z856 65),(R Z5572 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z7459 u52 52) u95 95),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u62 (R u57 Z2970 57) 62),Z4938⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5115 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1167 71),(R (R Z5697 u100 100) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2241,Z3707⟩,⟨⟨(R u71 Z365 71),(R (R Z5357 u100 100) u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 (R u12 Z1400 12) 28),Z6138,(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,(R Z2635 u52 52),Z4062⟩,⟨⟨Z683,(R Z5462 u124 124),Z683,Z683⟩,⟨Z1725,(R Z6791 u52 52),Z1725,Z1725⟩,Z2864,(R Z4424 u100 100)⟩,⟨⟨Z945,(R Z5595 u100 100),Z945,Z945⟩,⟨(R u7 Z1987 7),(R (R Z7728 u44 44) u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3056 121),Z4962⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5144,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u86 Z1222 86),(R Z5750 u124 124),(R u86 Z1222 86),(R u86 Z1222 86)⟩,Z2409,Z3782⟩,⟨⟨Z459,Z5389,Z459,Z459⟩,⟨Z1469,(R Z6335 u44 44),Z1469,Z1469⟩,Z2663,Z4130⟩,⟨⟨(R u71 Z749 71),Z5503,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1802,(R Z6876 u52 52),Z1802,Z1802⟩,Z2910,Z4562⟩,⟨⟨(R u28 Z987 28),(R Z5623 u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2042,(R Z7823 u44 44),Z2042,Z2042⟩,(R Z3234 u64 64),Z4984⟩⟩,⟨⟨⟨(R u86 Z289 86),(R Z5190 u124 124),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u121 Z1274 121),(R (R Z5858 u114 114) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2452,Z3833⟩,⟨⟨(R u12 Z500 12),Z5414,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1554,(R Z6674 u44 44),Z1554,Z1554⟩,Z2755,Z4262⟩,⟨⟨(R Z806 u76 76),(R Z5525 u100 100),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1897 u45 45),(R Z7200 u52 52),(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u57 Z2945 57),(R Z4716 u124 124)⟩,⟨⟨(R Z1046 u22 22),(R Z5653 u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R u121 Z2112 121),Z3388,Z5014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5040 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1056 86),(R Z5659 u100 100),(R u86 Z1056 86),(R u86 Z1056 86)⟩,(R u121 Z2123 121),Z3488⟩,⟨⟨(R u7 Z317 7),Z5323,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1282,(R Z5871 u124 124),Z1282,Z1282⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3859⟩,⟨⟨(R Z541 u76 76),Z5420,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1606,Z6686,Z1606,Z1606⟩,(R Z2769 u125 125),Z4274⟩,⟨⟨(R u1 Z814 1),(R (R Z5530 u100 100) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1903,Z7267,Z1903,Z1903⟩,(R u121 Z2952 121),Z4905⟩⟩,⟨⟨⟨Z35,Z5089,Z35,Z35⟩,⟨(R (R u86 Z1128 86) u94 94),(R (R Z5678 u100 100) u124 124),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,Z2207,Z3644⟩,⟨⟨Z334,Z5345,Z334,Z334⟩,⟨Z1358,Z6082,Z1358,Z1358⟩,(R u121 Z2548 121),Z3882⟩,⟨⟨(R u109 Z635 109),Z5442,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u65 Z1694 65),(R Z6755 u95 95),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2852,(R Z4324 u100 100)⟩,⟨⟨Z892,Z5581,Z892,Z892⟩,⟨Z1951,(R Z7576 u52 52),Z1951,Z1951⟩,Z3018,Z4945⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5126,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1203 u22 22),(R Z5702 u100 100),(R Z1203 u22 22),(R Z1203 u22 22)⟩,(R (R (R Z2293 u76 76) u100 100) u124 124),Z3718⟩,⟨⟨(R u71 Z370 71),(R Z5362 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1405 28),Z6158,(R u28 Z1405 28),(R u28 Z1405 28)⟩,Z2649,Z4084⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5476,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z6852 u44 44) u95 95),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,Z2872,(R Z4464 u124 124)⟩,⟨⟨Z964,Z5605,Z964,Z964⟩,⟨(R u71 Z2010 71),(R Z7790 u95 95),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z3069 u124 124),Z4969⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5153,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1227,(R (R Z5777 u114 114) u124 124),Z1227,Z1227⟩,(R u109 Z2430 109),Z3801⟩,⟨⟨Z484,Z5402,Z484,Z484⟩,⟨Z1490,(R Z6570 u95 95),Z1490,Z1490⟩,(R (R Z2714 u114 114) u124 124),Z4172⟩,⟨⟨Z774,(R Z5509 u100 100),Z774,Z774⟩,⟨(R Z1814 u100 100),Z6912,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2925 u128 128),(R Z4582 u124 124)⟩,⟨⟨Z1006,(R Z5638 u114 114),Z1006,Z1006⟩,⟨Z2070,(R (R Z7844 u44 44) u52 52),Z2070,Z2070⟩,(R (R (R Z3261 u95 95) u125 125) u128 128),(R Z4989 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5074,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1075,(R Z5663 u100 100),Z1075,Z1075⟩,Z2145,Z3517⟩,⟨⟨(R u71 Z321 71),(R Z5328 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z1299 28),(R Z5939 u44 44),(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R (R Z2503 u110 110) u128 128),Z3863⟩,⟨⟨(R u12 Z548 12),Z5427,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1614,(R Z6699 u44 44),Z1614,Z1614⟩,(R u126 Z2806 126),(R Z4290 u114 114)⟩,⟨⟨(R u65 Z843 65),(R Z5545 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u109 Z1914 109),Z7278,(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R u121 Z2957 121),Z4911⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5100 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1139 7),(R Z5690 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2224,Z3654⟩,⟨⟨(R u7 Z342 7),Z5349,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1390 u92 92) u95 95),Z6102,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,(R (R Z2581 u52 52) u54 54),Z3899⟩,⟨⟨Z646,(R (R Z5448 u100 100) u114 114),Z646,Z646⟩,⟨(R u65 Z1701 65),(R Z6760 u44 44),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2856,Z4360⟩,⟨⟨Z904,(R Z5587 u100 100),Z904,Z904⟩,⟨(R Z1971 u110 110),(R Z7625 u52 52),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u57 Z3022 57),(R Z4950 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5133 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u86 Z1212 86),(R Z5706 u100 100),(R u86 Z1212 86),(R u86 Z1212 86)⟩,(R (R (R u109 Z2342 109) u110 110) u125 125),Z3760⟩,⟨⟨(R u65 Z422 65),Z5375,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1409 28),(R Z6198 u95 95),(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2656,(R Z4099 u114 114)⟩,⟨⟨(R u7 Z719 7),(R Z5494 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1763 u114 114),(R Z6859 u44 44),(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z2876,(R Z4480 u100 100)⟩,⟨⟨Z970,(R Z5611 u114 114),Z970,Z970⟩,⟨(R u71 Z2018 71),(R Z7799 u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 (R u57 Z3131 57) 62),Z4976⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5175,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1239 57),(R Z5786 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2435,Z3808⟩,⟨⟨(R Z488 u76 76),(R (R Z5406 u114 114) u124 124),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6611,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R (R Z2718 u100 100) u114 114) u124 124),(R Z4182 u124 124)⟩,⟨⟨Z788,Z5517,Z788,Z788⟩,⟨Z1822,(R Z7073 u95 95),Z1822,Z1822⟩,(R Z2930 u128 128),(R Z4682 u114 114)⟩,⟨⟨(R Z1017 u92 92),(R Z5642 u114 114),(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R Z2077 u100 100),Z3331,(R Z4995 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5078,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1108 86),(R Z5668 u100 100),(R u86 Z1108 86),(R u86 Z1108 86)⟩,(R (R Z2162 u44 44) u46 46),Z3550⟩,⟨⟨(R u71 Z326 71),Z5336,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z6022 u52 52),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,Z2507,Z3874⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z5432,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z6723,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,(R u126 (R u86 Z2818 86) 126),Z4299⟩,⟨⟨(R u65 Z851 65),Z5550,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1928,(R Z7390 u52 52),Z1928,Z1928⟩,(R (R u121 Z2964 121) u125 125),Z4918⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5111,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1158 71),(R (R Z5694 u100 100) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2238,Z3665⟩,⟨⟨(R u71 Z362 71),(R Z5353 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 Z1395 28),Z6118,(R u28 Z1395 28),(R u28 Z1395 28)⟩,Z2613,Z4058⟩,⟨⟨(R Z676 u46 46),(R (R Z5452 u100 100) u124 124),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1712,Z6786,Z1712,Z1712⟩,Z2860,(R Z4399 u114 114)⟩,⟨⟨Z926,(R (R Z5592 u100 100) u114 114),Z926,Z926⟩,⟨(R Z1976 u110 110),(R Z7665 u52 52),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u57 Z3032 57),(R Z4954 u100 100)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5138,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u86 Z1219 86),(R (R Z5741 u114 114) u124 124),(R u86 Z1219 86),(R u86 Z1219 86)⟩,(R (R u109 Z2347 109) u125 125),Z3776⟩,⟨⟨(R u12 Z452 12),Z5385,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u28 (R u12 Z1413 12) 28),Z6318,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,Z2660,(R Z4114 u124 124)⟩,⟨⟨(R u71 Z740 71),(R Z5498 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1787,Z6869,Z1787,Z1787⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4508 u100 100) u124 124)⟩,⟨⟨(R u28 Z978 28),Z5616,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2023 71),(R Z7810 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3231,Z4980⟩⟩,⟨⟨⟨(R Z270 u22 22),Z5186,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u121 Z1268 121),(R Z5848 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u109 Z2440 109),Z3829⟩,⟨⟨(R Z492 u76 76),Z5411,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u62 Z1513 62),(R Z6639 u44 44),(R u62 Z1513 62),(R u62 Z1513 62)⟩,(R Z2743 u54 54),Z4254⟩,⟨⟨Z800,(R Z5521 u100 100),Z800,Z800⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z7168 u44 44) u52 52),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u57 Z2940 57),Z4694⟩,⟨⟨(R Z1022 u92 92),Z5649,(R Z1022 u92 92),(R Z1022 u92 92)⟩,(R Z2082 u100 100),Z3373,(R (R Z5000 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5084,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u86 Z1123 86) u94 94),(R (R Z5674 u100 100) u114 114),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,Z2186,Z3595⟩,⟨⟨(R u71 Z330 71),(R Z5340 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u28 Z1344 28),Z6042,(R u28 Z1344 28),(R u28 Z1344 28)⟩,(R u57 Z2516 57),Z3878⟩,⟨⟨Z599,Z5438,Z599,Z599⟩,⟨(R u1 Z1663 1),Z6733,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2830,(R Z4308 u124 124)⟩,⟨⟨Z864,(R Z5573 u114 114),Z864,Z864⟩,⟨(R Z1947 u54 54),(R Z7472 u52 52),(R Z1947 u54 54),(R Z1947 u54 54)⟩,(R u62 (R u57 Z2971 57) 62),Z4939⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5116,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1171 71),(R Z5698 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2269,Z3708⟩,⟨⟨(R u71 Z366 71),(R Z5358 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1401 28),Z6142,(R u28 Z1401 28),(R u28 Z1401 28)⟩,Z2643,Z4067⟩,⟨⟨Z689,(R Z5467 u114 114),Z689,Z689⟩,⟨Z1726,(R Z6804 u52 52),Z1726,Z1726⟩,Z2865,(R Z4447 u114 114)⟩,⟨⟨Z948,(R (R Z5596 u100 100) u124 124),Z948,Z948⟩,⟨(R u7 Z1990 7),(R Z7775 u95 95),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3057 121),Z4965⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z5145,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u86 Z1223 86),(R Z5752 u124 124),(R u86 Z1223 86),(R u86 Z1223 86)⟩,Z2411,Z3784⟩,⟨⟨Z472,(R Z5397 u114 114),Z472,Z472⟩,⟨Z1470,(R Z6342 u52 52),Z1470,Z1470⟩,Z2664,Z4132⟩,⟨⟨Z758,(R Z5504 u124 124),Z758,Z758⟩,⟨Z1803,(R (R Z6879 u44 44) u52 52),Z1803,Z1803⟩,Z2914,(R Z4566 u114 114)⟩,⟨⟨Z997,Z5624,Z997,Z997⟩,⟨Z2044,(R Z7825 u52 52),Z2044,Z2044⟩,Z3254,(R Z4985 u114 114)⟩⟩,⟨⟨⟨(R u86 Z290 86),(R Z5192 u124 124),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u121 Z1276 121),(R Z5864 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2454,Z3835⟩,⟨⟨(R u12 Z503 12),(R Z5415 u124 124),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1557,(R Z6675 u44 44),Z1557,Z1557⟩,Z2757,Z4263⟩,⟨⟨(R Z807 u76 76),(R (R Z5526 u100 100) u114 114),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1898,(R Z7223 u44 44),Z1898,Z1898⟩,(R u57 Z2946 57),Z4718⟩,⟨⟨(R u86 Z1050 86),(R Z5654 u100 100),(R u86 Z1050 86),(R u86 Z1050 86)⟩,(R u121 (R u109 Z2115 109) 121),Z3451,Z5016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5045 u114 114) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1058 86),(R Z5660 u100 100),(R u86 Z1058 86),(R u86 Z1058 86)⟩,(R u121 Z2125 121),Z3498⟩,⟨⟨(R u71 Z318 71),(R Z5325 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1288,(R Z5872 u124 124),Z1288,Z1288⟩,Z2487,Z3860⟩,⟨⟨(R Z543 u76 76),Z5421,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u28 Z1607 28),(R Z6690 u44 44),(R u28 Z1607 28),(R u28 Z1607 28)⟩,(R Z2770 u125 125),Z4276⟩,⟨⟨(R u1 Z817 1),(R Z5531 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u109 Z1905 109),(R Z7270 u52 52),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u121 Z2953 121),Z4907⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5090 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1129,(R Z5679 u100 100),Z1129,Z1129⟩,(R Z2212 u44 44),Z3645⟩,⟨⟨(R u7 Z335 7),(R Z5346 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1387,Z6090,Z1387,Z1387⟩,(R u121 Z2550 121),Z3883⟩,⟨⟨(R u109 Z638 109),(R Z5443 u100 100),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u65 Z1695 65),Z6756,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2853,Z4330⟩,⟨⟨(R u86 Z895 86),(R Z5582 u124 124),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1954,(R Z7586 u52 52),Z1954,Z1954⟩,(R u57 Z3019 57),(R Z4946 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5127 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1206 u22 22),(R (R Z5703 u100 100) u124 124),(R Z1206 u22 22),(R Z1206 u22 22)⟩,(R (R (R Z2294 u76 76) u100 100) u124 124),Z3756⟩,⟨⟨(R u65 Z415 65),Z5369,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z6159,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,Z2651,Z4086⟩,⟨⟨Z705,Z5477,Z705,Z705⟩,⟨(R Z1760 u100 100),(R (R Z6854 u52 52) u95 95),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2873,Z4467⟩,⟨⟨Z966,(R Z5606 u124 124),Z966,Z966⟩,⟨(R u71 Z2012 71),(R (R (R Z7792 u44 44) u52 52) u95 95),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),Z4972⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5155 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1228,(R Z5778 u114 114),Z1228,Z1228⟩,(R u109 Z2431 109),Z3803⟩,⟨⟨Z485,(R Z5403 u114 114),Z485,Z485⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z6582 u95 95),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,(R (R Z2715 u100 100) u114 114),Z4176⟩,⟨⟨(R u12 Z776 12),Z5510,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R Z1815 u100 100),(R (R Z7032 u44 44) u52 52),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R Z2926 u128 128),Z4658⟩,⟨⟨Z1008,(R Z5639 u114 114),Z1008,Z1008⟩,⟨Z2071,(R Z7848 u52 52),Z2071,Z2071⟩,(R (R Z3263 u95 95) u125 125),Z4990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5075,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1103 86),(R Z5665 u100 100),(R u86 Z1103 86),(R u86 Z1103 86)⟩,(R (R Z2157 u44 44) u46 46),Z3519⟩,⟨⟨(R u71 Z322 71),Z5330,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z1302 28),Z5958,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R (R Z2504 u110 110) u128 128),Z3866⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R Z5429 u124 124),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u28 Z1617 28),(R Z6702 u52 52),(R u28 Z1617 28),(R u28 Z1617 28)⟩,(R u126 (R u86 Z2807 86) 126),(R Z4291 u114 114)⟩,⟨⟨(R u65 Z845 65),Z5547,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1920,(R Z7285 u52 52),Z1920,Z1920⟩,(R u121 Z2961 121),Z4914⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5101,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1141 7),(R (R Z5691 u100 100) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2228,Z3656⟩,⟨⟨(R u7 Z343 7),(R Z5350 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1391 u92 92),Z6110,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R (R Z2582 u52 52) u54 54),Z3911⟩,⟨⟨Z664,(R Z5449 u100 100),Z664,Z664⟩,⟨(R u65 Z1703 65),(R Z6762 u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2857,(R Z4362 u124 124)⟩,⟨⟨(R u86 Z907 86),(R Z5588 u100 100),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R Z1972 u110 110),(R (R Z7628 u44 44) u52 52),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u57 Z3029 57),Z4951⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5135 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1213,(R (R Z5707 u100 100) u124 124),Z1213,Z1213⟩,(R (R (R u109 Z2344 109) u110 110) u125 125),Z3762⟩,⟨⟨(R u65 Z424 65),(R Z5376 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 (R u12 Z1410 12) 28),Z6214,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,Z2657,Z4106⟩,⟨⟨(R u7 Z725 7),(R Z5495 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z6861 u52 52),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,Z2877,(R (R Z4492 u100 100) u114 114)⟩,⟨⟨Z971,Z5613,Z971,Z971⟩,⟨(R u71 Z2019 71),(R Z7801 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 Z3183 62),(R Z4977 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5176 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1242 57),(R Z5788 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2437,Z3826⟩,⟨⟨(R Z489 u76 76),(R Z5407 u114 114),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u62 Z1504 62),(R Z6614 u44 44),(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2735,(R Z4183 u124 124)⟩,⟨⟨Z794,Z5518,Z794,Z794⟩,⟨Z1825,(R Z7150 u52 52),Z1825,Z1825⟩,(R u57 Z2934 57),(R Z4683 u114 114)⟩,⟨⟨(R Z1018 u92 92),Z5643,(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R Z2078 u100 100),Z3335,(R (R Z4996 u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5081,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1114 86),(R Z5669 u100 100),(R u86 Z1114 86),(R u86 Z1114 86)⟩,Z2177,Z3589⟩,⟨⟨(R u71 Z327 71),Z5337,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1339 u94 94),Z6030,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u57 Z2509 57),Z3875⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z5433,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z6725,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,Z2825,Z4300⟩,⟨⟨(R u65 Z853 65),(R Z5566 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1931,(R Z7442 u52 52),Z1931,Z1931⟩,Z2965,(R Z4919 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5113 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1161 71),(R (R Z5695 u100 100) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2239,Z3672⟩,⟨⟨(R u71 Z363 71),(R Z5354 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 (R u12 Z1397 12) 28),Z6126,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,Z2632,Z4059⟩,⟨⟨(R Z677 u46 46),(R Z5453 u100 100),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1723,Z6788,Z1723,Z1723⟩,Z2862,Z4407⟩,⟨⟨Z938,(R Z5593 u100 100),Z938,Z938⟩,⟨(R u7 Z1984 7),(R Z7680 u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3033 57),Z4955⟩⟩,⟨⟨⟨(R Z188 u76 76),Z5141,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u86 Z1220 86),(R Z5745 u124 124),(R u86 Z1220 86),(R u86 Z1220 86)⟩,Z2401,Z3778⟩,⟨⟨(R u12 Z453 12),Z5386,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u28 (R u12 Z1414 12) 28),Z6330,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,Z2661,(R Z4116 u124 124)⟩,⟨⟨(R u71 Z742 71),Z5499,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1788,(R Z6872 u52 52),Z1788,Z1788⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4512 u100 100)⟩,⟨⟨(R u28 Z981 28),Z5620,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2030,(R (R Z7813 u44 44) u52 52),Z2030,Z2030⟩,(R Z3232 u64 64),Z4981⟩⟩,⟨⟨⟨(R u86 Z287 86),(R Z5188 u124 124),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u121 Z1270 121),(R Z5850 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u109 Z2441 109),Z3830⟩,⟨⟨Z493,Z5412,Z493,Z493⟩,⟨(R u62 Z1516 62),(R Z6647 u52 52),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R Z2744 u54 54),Z4259⟩,⟨⟨Z804,(R Z5522 u100 100),Z804,Z804⟩,⟨Z1871,(R Z7193 u95 95),Z1871,Z1871⟩,(R u57 Z2942 57),(R Z4704 u124 124)⟩,⟨⟨Z1023,(R Z5650 u124 124),Z1023,Z1023⟩,Z2083,Z3382,(R Z5001 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5085,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u86 Z1124 86) u94 94),(R Z5675 u100 100),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,(R Z2187 u110 110),Z3596⟩,⟨⟨(R u71 Z331 71),Z5341,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 Z1346 28),Z6050,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u57 Z2518 57),Z3879⟩,⟨⟨Z628,Z5439,Z628,Z628⟩,⟨(R u1 Z1672 1),(R Z6744 u44 44),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2833,Z4310⟩,⟨⟨Z879,(R Z5574 u114 114),Z879,Z879⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z7484 u44 44) u52 52),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4940 u100 100)⟩⟩,⟨⟨⟨Z88,Z5120,Z88,Z88⟩,⟨(R u71 Z1174 71),(R Z5699 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2289 u100 100) u124 124),Z3710⟩,⟨⟨(R u71 Z367 71),(R Z5359 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 (R u12 Z1402 12) 28),Z6150,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,Z2645,Z4070⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5469,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1729,(R Z6816 u52 52),Z1729,Z1729⟩,Z2866,(R Z4461 u124 124)⟩,⟨⟨Z950,(R Z5597 u100 100),Z950,Z950⟩,⟨(R u7 Z1995 7),(R Z7781 u95 95),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3058 121),Z4966⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z5146 u124 124),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u86 Z1224 86),(R Z5768 u114 114),(R u86 Z1224 86),(R u86 Z1224 86)⟩,Z2420,Z3786⟩,⟨⟨Z473,Z5399,Z473,Z473⟩,⟨Z1471,Z6346,Z1471,Z1471⟩,Z2665,(R Z4144 u100 100)⟩,⟨⟨(R u12 Z765 12),Z5505,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1805,(R Z6883 u52 52),Z1805,Z1805⟩,Z2916,(R Z4567 u114 114)⟩,⟨⟨Z999,(R Z5632 u114 114),Z999,Z999⟩,⟨Z2047,(R (R Z7828 u44 44) u52 52),Z2047,Z2047⟩,(R (R Z3258 u125 125) u128 128),Z4986⟩⟩,⟨⟨⟨(R u86 Z292 86),Z5314,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u121 Z1277 121),(R Z5866 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2463,Z3837⟩,⟨⟨Z535,(R Z5417 u124 124),Z535,Z535⟩,⟨Z1560,Z6678,Z1560,Z1560⟩,Z2761,Z4264⟩,⟨⟨Z808,(R Z5527 u100 100),Z808,Z808⟩,⟨(R u109 Z1899 109),(R (R Z7261 u44 44) u95 95),(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u57 Z2948 57),Z4719⟩,⟨⟨(R u86 Z1051 86),(R Z5656 u100 100),(R u86 Z1051 86),(R u86 Z1051 86)⟩,(R u121 Z2117 121),Z3452,Z5017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5052 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1064,(R (R Z5661 u100 100) u124 124),Z1064,Z1064⟩,(R u121 (R u109 Z2126 109) 121),Z3501⟩,⟨⟨(R u71 Z319 71),Z5326,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 Z1291 28),Z5911,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2498,Z3861⟩,⟨⟨(R Z544 u76 76),Z5422,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u28 Z1611 28),(R (R Z6694 u44 44) u52 52),(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R Z2771 u125 125),Z4278⟩,⟨⟨(R u1 Z823 1),Z5539,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u109 Z1908 109),Z7273,(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R u121 Z2955 121),Z4908⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5091,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1132 7),(R (R Z5687 u100 100) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2220,Z3649⟩,⟨⟨(R u7 Z337 7),Z5347,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z6094 u52 52),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,(R u121 Z2551 121),Z3884⟩,⟨⟨(R u109 Z641 109),(R Z5444 u100 100),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u65 Z1698 65),Z6757,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2854,Z4354⟩,⟨⟨(R u86 Z901 86),Z5583,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1957,(R (R Z7601 u44 44) u95 95),Z1957,Z1957⟩,(R u57 Z3020 57),Z4947⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5128 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u86 Z1209 86),(R Z5704 u100 100),(R u86 Z1209 86),(R u86 Z1209 86)⟩,(R u109 Z2336 109),Z3758⟩,⟨⟨(R u65 Z418 65),(R Z5371 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1407 28),(R Z6162 u52 52),(R u28 Z1407 28),(R u28 Z1407 28)⟩,Z2652,Z4094⟩,⟨⟨(R u7 Z713 7),Z5480,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6857,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,Z2874,(R Z4472 u100 100)⟩,⟨⟨Z967,Z5607,Z967,Z967⟩,⟨(R u71 Z2013 71),(R (R Z7793 u44 44) u95 95),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 (R u57 Z3125 57) 62),(R Z4973 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5160,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1233,(R Z5781 u124 124),Z1233,Z1233⟩,Z2432,Z3805⟩,⟨⟨Z486,(R Z5404 u114 114),Z486,Z486⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z6594 u52 52) u95 95),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,(R (R (R Z2716 u100 100) u114 114) u124 124),Z4180⟩,⟨⟨(R u12 Z777 12),Z5511,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1816 u100 100),Z7038,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R Z2928 u128 128),Z4659⟩,⟨⟨Z1009,(R Z5640 u114 114),Z1009,Z1009⟩,⟨Z2072,(R (R Z7849 u44 44) u52 52),Z2072,Z2072⟩,Z3319,(R Z4991 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5076 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1105 86),(R (R Z5666 u100 100) u114 114),(R u86 Z1105 86),(R u86 Z1105 86)⟩,(R (R Z2159 u44 44) u46 46),Z3545⟩,⟨⟨(R u71 Z324 71),Z5333,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1322,Z6010,Z1322,Z1322⟩,(R Z2505 u128 128),Z3868⟩,⟨⟨(R u12 Z551 12),Z5430,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u28 Z1623 28),(R Z6703 u52 52),(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R u126 Z2812 126),Z4297⟩,⟨⟨(R u65 Z847 65),Z5548,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1924,(R (R Z7288 u44 44) u52 52),Z1924,Z1924⟩,(R u121 Z2962 121),(R Z4915 u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5102,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1145 7),(R Z5692 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2236,Z3658⟩,⟨⟨(R u7 Z344 7),Z5351,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1392 u92 92) u95 95),Z6111,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,(R Z2585 u54 54),(R Z3951 u114 114)⟩,⟨⟨(R Z674 u46 46),(R Z5450 u100 100),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u65 Z1704 65),(R Z6784 u95 95),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2858,(R Z4364 u124 124)⟩,⟨⟨(R Z914 u114 114),(R Z5589 u100 100),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1974 u110 110),(R Z7632 u52 52),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z3030 57),Z4952⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z5136 u100 100) u124 124),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1215,(R Z5715 u124 124),Z1215,Z1215⟩,(R (R (R u109 Z2345 109) u110 110) u125 125),Z3763⟩,⟨⟨(R u65 Z430 65),Z5378,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 (R u12 Z1411 12) 28),(R Z6218 u44 44),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,Z2658,Z4107⟩,⟨⟨(R u71 Z733 71),(R Z5496 u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1765,(R Z6865 u44 44),Z1765,Z1765⟩,Z2878,(R Z4500 u100 100)⟩,⟨⟨(R u28 Z972 28),Z5614,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2021 71),(R Z7806 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z4978⟩⟩,⟨⟨⟨Z247,(R (R Z5181 u114 114) u124 124),Z247,Z247⟩,⟨(R u57 Z1248 57),(R Z5812 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u109 Z2438 109),Z3827⟩,⟨⟨(R Z490 u76 76),Z5408,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u62 Z1507 62),Z6618,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R Z2740 u54 54),(R Z4184 u124 124)⟩,⟨⟨Z798,(R Z5519 u124 124),Z798,Z798⟩,⟨Z1831,(R Z7156 u52 52),Z1831,Z1831⟩,(R u57 Z2938 57),(R Z4690 u114 114)⟩,⟨⟨Z1019,(R Z5645 u124 124),Z1019,Z1019⟩,(R Z2079 u100 100),Z3341,(R Z4998 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5082 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1115 86),(R (R Z5670 u100 100) u124 124),(R u86 Z1115 86),(R u86 Z1115 86)⟩,(R Z2183 u110 110),Z3591⟩,⟨⟨(R u71 Z328 71),(R Z5338 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6034,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R u57 Z2512 57),Z3876⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z5434,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z6726,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,Z2826,Z4302⟩,⟨⟨(R u65 Z854 65),Z5568,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1937,(R (R Z7457 u44 44) u95 95),Z1937,Z1937⟩,(R u62 (R u57 Z2966 57) 62),Z4920⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5114,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1165 71),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2240,Z3677⟩,⟨⟨(R u71 Z364 71),(R Z5356 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1398 28),(R Z6134 u95 95),(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R Z2634 u52 52),Z4060⟩,⟨⟨Z679,Z5460,Z679,Z679⟩,⟨Z1724,(R Z6789 u44 44),Z1724,Z1724⟩,Z2863,(R Z4416 u124 124)⟩,⟨⟨Z940,(R Z5594 u100 100),Z940,Z940⟩,⟨(R u7 Z1986 7),(R (R Z7683 u44 44) u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3055 121),(R Z4960 u114 114)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5142 u114 114),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u86 Z1221 86),(R Z5748 u124 124),(R u86 Z1221 86),(R u86 Z1221 86)⟩,Z2407,Z3780⟩,⟨⟨(R u12 Z456 12),(R Z5388 u124 124),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1461,(R Z6334 u44 44),Z1461,Z1461⟩,Z2662,Z4118⟩,⟨⟨(R u71 Z746 71),Z5502,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1791,(R Z6874 u44 44),Z1791,Z1791⟩,Z2907,(R Z4548 u124 124)⟩,⟨⟨(R u28 Z984 28),Z5621,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2041,(R Z7817 u52 52),Z2041,Z2041⟩,(R Z3233 u64 64),Z4982⟩⟩,⟨⟨⟨Z288,Z5189,Z288,Z288⟩,⟨(R u121 Z1271 121),(R (R Z5855 u114 114) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u109 Z2443 109),Z3831⟩,⟨⟨(R u12 Z497 12),(R Z5413 u124 124),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u62 Z1519 62),(R Z6659 u44 44),(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2748,Z4261⟩,⟨⟨(R Z805 u76 76),(R Z5523 u100 100),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1893 u45 45),(R Z7198 u44 44),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u57 Z2943 57),Z4710⟩,⟨⟨(R Z1044 u22 22),(R Z5652 u124 124),(R Z1044 u22 22),(R Z1044 u22 22)⟩,(R u57 Z2086 57),Z3384,(R Z5010 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5086 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u86 Z1126 86) u94 94),(R Z5676 u100 100),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,(R Z2188 u110 110),Z3609⟩,⟨⟨(R u71 Z332 71),Z5342,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 Z1347 28),Z6058,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u121 Z2544 121),Z3880⟩,⟨⟨(R u109 Z629 109),Z5440,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u65 Z1689 65),(R Z6746 u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2834,Z4318⟩,⟨⟨(R Z885 u22 22),(R (R Z5575 u114 114) u124 124),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7499 u52 52),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 (R u121 Z2997 121) 126),Z4941⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5121 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1182,(R (R Z5700 u100 100) u124 124),Z1182,Z1182⟩,(R (R Z2291 u76 76) u124 124),Z3713⟩,⟨⟨(R u71 Z368 71),(R Z5360 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z1403 28),Z6151,(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2646,(R Z4076 u100 100)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5472,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1743,(R Z6827 u52 52),Z1743,Z1743⟩,Z2868,(R Z4462 u124 124)⟩,⟨⟨Z952,Z5598,Z952,Z952⟩,⟨(R u7 Z1997 7),(R (R Z7785 u52 52) u95 95),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3059 121),(R Z4967 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5147,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1225,Z5770,Z1225,Z1225⟩,(R u109 Z2428 109),Z3787⟩,⟨⟨Z476,Z5400,Z476,Z476⟩,⟨Z1472,Z6514,Z1472,Z1472⟩,Z2699,Z4148⟩,⟨⟨(R u12 Z770 12),(R Z5506 u124 124),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1808,Z6909,Z1808,Z1808⟩,Z2920,Z4574⟩,⟨⟨Z1002,Z5634,Z1002,Z1002⟩,⟨Z2058,(R Z7830 u52 52),Z2058,Z2058⟩,(R (R (R Z3259 u95 95) u125 125) u128 128),Z4987⟩⟩,⟨⟨⟨(R u86 Z293 86),(R Z5315 u100 100),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u121 Z1279 121),(R Z5868 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3854⟩,⟨⟨Z538,Z5418,Z538,Z538⟩,⟨Z1566,(R Z6682 u52 52),Z1566,Z1566⟩,(R Z2766 u125 125),(R Z4266 u100 100)⟩,⟨⟨(R Z809 u76 76),(R Z5528 u100 100),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1900,Z7265,Z1900,Z1900⟩,(R u121 Z2949 121),(R Z4724 u124 124)⟩,⟨⟨(R u86 Z1053 86),(R (R Z5657 u100 100) u114 114),(R u86 Z1053 86),(R u86 Z1053 86)⟩,(R u121 Z2119 121),Z3456,(R Z5019 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21830 ok21830)
