import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s21962 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14227767368) (lf 155653) (lf 155653)) (node (lf 7449468971) (lf 1130480481410842632) (lf 7449468971) (lf 7449468971)) (node (lf 15034212566) (lf 8191327230915257237530) (lf 15034212566) (lf 15034212566)) (lf 12885426187)) (node (node (lf 5436219409) (lf 7896071256936496496698) (lf 5436219409) (lf 5436219409)) (node (lf 4362592289) (lf 1130500273559961622) (lf 4362592289) (lf 4362592289)) (lf 61030076801099) (lf 8855401011470265925660)) (node (node (lf 102265051635858) (lf 1117010363385823304) (lf 102265051635858) (lf 102265051635858)) (node (lf 48933703852041) (lf 1130500274902138922) (lf 48933703852041) (lf 48933703852041)) (lf 16577781975) (lf 92367433187368)) (node (node (lf 1324114368627277863) (lf 8855464092651374805076) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 1098997070630109380) (lf 138004682096744) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3391789) (lf 98962086887476))) (node (node (node (lf 1409359877) (lf 136353133035596) (lf 1409359877) (lf 1409359877)) (node (lf 132504104607917) (lf 1103496267042521096) (lf 132504104607917) (lf 132504104607917)) (node (lf 15504007363) (lf 7969876235535350530084) (lf 15504007363) (lf 15504007363)) (lf 7822176177757792567324)) (node (node (lf 46732801187861) (lf 963872580879171642) (lf 46732801187861) (lf 46732801187861)) (node (lf 15235342531) (lf 1130511268944838682) (lf 15235342531) (lf 15235342531)) (lf 13503584177088541540398) (lf 85770363551772)) (node (node (lf 2080595991) (lf 1117019159478976584) (lf 2080595991) (lf 2080595991)) (node (lf 42336231399437) (lf 1130517867491098672) (lf 42336231399437) (lf 42336231399437)) (lf 3162371) (lf 123156845821996)) (node (node (lf 3288670245) (lf 8412724221582542372950) (lf 3288670245) (lf 3288670245)) (node (lf 9076798002144061571222) (lf 747672311913824264) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260743) (lf 954862085505450036))) (node (node (node (lf 13221666949) (lf 131955757547606) (lf 13221666949) (lf 13221666949)) (node (lf 3557072917) (lf 1130496974353940492) (lf 3557072917) (lf 3557072917)) (node (lf 61029808136231) (lf 972881980096708670) (lf 61029808136231) (lf 61029808136231)) (lf 117658213859356)) (node (node (lf 117108525670533) (lf 1080966173606936634) (lf 117108525670533) (lf 117108525670533)) (node (lf 954875284410613892) (lf 138002668584992) (lf 954875284410613892) (lf 954875284410613892)) (lf 132507124760752) (lf 117659019165736)) (node (node (lf 11476983971) (lf 1080976068271882316) (lf 11476983971) (lf 11476983971)) (node (lf 1663175) (lf 1103500669115629636) (lf 1663175) (lf 1663175)) (lf 3195149) (lf 8412679162496524402732)) (node (node (lf 58827831877675) (lf 1080989262411497562) (lf 58827831877675) (lf 58827831877675)) (node (lf 136903762043093) (lf 909801898499457032) (lf 136903762043093) (lf 136903762043093)) (lf 3424613) (lf 9150593965840568942644))) (node (node (node (lf 81000834017446539126980612) (lf 126459138850916) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1414164371814629402) (lf 1130496974890811412) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66528037642343) (lf 1071965570348154950) (lf 66528037642343) (lf 66528037642343)) (lf 85767947354140)) (node (node (lf 118757323341960) (lf 112156226453576) (lf 118757323341960) (lf 118757323341960)) (node (lf 48933166964805) (lf 134701181108260) (lf 48933166964805) (lf 48933166964805)) (lf 1859795) (lf 1026913080728682536)) (node (node (lf 99517413531813) (lf 963886875604074580) (lf 99517413531813) (lf 99517413531813)) (node (lf 15101206733) (lf 138002266128458) (lf 15101206733) (lf 15101206733)) (lf 3293463) (lf 126455917625396)) (node (node (lf 1351106279510409228) (lf 1117015860944126048) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 745501) (lf 7969930269934786052116) (lf 745501) (lf 745501)) (lf 3375481) (lf 12483117114)))) (node (node (node (node (lf 548883) (lf 15301640264) (lf 548883) (lf 548883)) (node (lf 1450033) (lf 1103472077786349576) (lf 1450033) (lf 1450033)) (node (lf 123710025179345) (lf 999903577189629984) (lf 123710025179345) (lf 123710025179345)) (lf 737291)) (node (node (lf 1812127763) (lf 864793390150582330) (lf 1812127763) (lf 1812127763)) (node (lf 12953567408) (lf 1130517865746268182) (lf 12953567408) (lf 12953567408)) (lf 16175177933) (lf 8412724189696705167388)) (node (node (lf 18143888236557) (lf 131948912263240) (lf 18143888236557) (lf 18143888236557)) (node (lf 1663051) (lf 1130512369530224682) (lf 1663051) (lf 1663051)) (lf 1693419988264484952) (lf 8855473075661373751336)) (node (node (lf 126455112851618) (lf 1080980466318524500) (lf 126455112851618) (lf 126455112851618)) (node (lf 1098997070629994644) (lf 630578721601978376) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3391797) (lf 1080962874132201524))) (node (node (node (lf 2483134469) (lf 123159530176596) (lf 2483134469) (lf 2483134469)) (node (lf 131954281685164) (lf 137997836943368) (lf 131954281685164) (lf 131954281685164)) (node (lf 1603338648727339076) (lf 972867686445547556) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 774704904928591900)) (node (node (lf 12147925139) (lf 1026922976333479994) (lf 12147925139) (lf 12147925139)) (node (lf 55530505183301) (lf 1103500666297057306) (lf 55530505183301) (lf 55530505183301)) (lf 62129856913489) (lf 9150359772062875484200)) (node (node (lf 6375596055) (lf 136347898544200) (lf 6375596055) (lf 6375596055)) (node (lf 112713566560397) (lf 1130534360165761072) (lf 112713566560397) (lf 112713566560397)) (lf 3227907) (lf 136350985551916)) (node (node (lf 57727112224777) (lf 1008923972731666518) (lf 57727112224777) (lf 57727112224777)) (node (lf 1777753) (lf 765686710423339016) (lf 1777753) (lf 1777753)) (lf 3195211) (lf 8855401024664405458996))) (node (node (node (lf 1188972292932182020) (lf 15301640282) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 134152566751380) (lf 1103490769752735756) (lf 134152566751380) (lf 134152566751380)) (node (lf 131407143297191) (lf 909834883848290372) (lf 131407143297191) (lf 131407143297191)) (lf 126454307012636)) (node (node (lf 152834129715218) (lf 1116998268757803072) (lf 152834129715218) (lf 152834129715218)) (node (lf 1630279) (lf 138004682096672) (lf 1630279) (lf 1630279)) (lf 2023669) (lf 126455112319016)) (node (node (lf 15235113123) (lf 8855446073854818779212) (lf 15235113123) (lf 15235113123)) (node (lf 1958087) (lf 1103496271203270726) (lf 1958087) (lf 1958087)) (lf 3162383) (lf 94566456442924)) (node (node (lf 90068884532267569981440010) (lf 1080990361923141722) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15101272277) (lf 972852293282758664) (lf 15101272277) (lf 15101272277)) (lf 3391851) (lf 9150611980239078457396))) (node (node (node (lf 112160656171140) (lf 15301853284) (lf 112160656171140) (lf 112160656171140)) (node (lf 1126004372998078634) (lf 1130512368053829652) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66527500754985) (lf 8191327260602071187536) (lf 66527500754985) (lf 66527500754985)) (lf 1116978477548503068)) (node (node (lf 1269787) (lf 1080976068271767624) (lf 1269787) (lf 1269787)) (node (lf 57729796874311) (lf 1130507971215212582) (lf 57729796874311) (lf 57729796874311)) (lf 2040053) (lf 7822338313941447966760)) (node (node (lf 125906229469349) (lf 1008922871206723668) (lf 125906229469349) (lf 125906229469349)) (node (lf 131956429430988) (lf 134704133898320) (lf 131956429430988) (lf 131956429430988)) (lf 3277083) (lf 12080627764)) (node (node (lf 97318390243469) (lf 8855473108646722584676) (lf 97318390243469) (lf 97318390243469)) (node (lf 696397) (lf 855766396733489174) (lf 696397) (lf 696397)) (lf 3506553) (lf 112163071557696)))) (node (node (node (node (lf 1335429) (lf 16643981384) (lf 1335429) (lf 1335429)) (node (lf 62125695672337) (lf 1130496974085505032) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709958062288) (lf 972886377069330464) (lf 123709958062288) (lf 123709958062288)) (lf 1008923970718318603)) (node (node (lf 14161191059) (lf 102260621770810) (lf 14161191059) (lf 14161191059)) (node (lf 1597507) (lf 1130534358420930582) (lf 1597507) (lf 1597507)) (lf 15906480301) (lf 8486529180390187106332)) (node (node (lf 10537353364) (lf 1035951066443415624) (lf 10537353364) (lf 10537353364)) (node (lf 12175256454401242972170) (lf 1130522265135022122) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 2056379) (lf 810742496966901804)) (node (node (lf 26940786663461) (lf 1117009264277127252) (lf 26940786663461) (lf 26940786663461)) (node (lf 103367511432038939215151174) (lf 891787497707929608) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3391803) (lf 918833287144243252))) (node (node (node (lf 9463472261) (lf 131955623329876) (lf 9463472261) (lf 9463472261)) (node (lf 3959840787) (lf 1130485979237498892) (lf 3959840787) (lf 3959840787)) (node (lf 1099008066820260004) (lf 8191327239711350259754) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 8486313007608072929308)) (node (node (lf 117110136283283) (lf 1116994970223067194) (lf 117110136283283) (lf 117110136283283)) (node (lf 117111747289283) (lf 137999715434528) (lf 117111747289283) (lf 117111747289283)) (lf 1657386792662138960) (lf 810740297943646248)) (node (node (lf 1335331) (lf 8486457149184428113996) (lf 1335331) (lf 1335331)) (node (lf 936861435992506508) (lf 1130517868430622782) (lf 936861435992506508) (lf 936861435992506508)) (lf 3318163) (lf 864785692495446060)) (node (node (lf 97318121824421) (lf 1117010363788755030) (lf 97318121824421) (lf 97318121824421)) (node (lf 53332287348809) (lf 7969876220142187741192) (lf 53332287348809) (lf 53332287348809)) (lf 3408215) (lf 1026919677798596660))) (node (node (node (lf 11275411588) (lf 16643981402) (lf 11275411588) (lf 11275411588)) (node (lf 8120705077) (lf 1130517865075179532) (lf 8120705077) (lf 8120705077)) (node (lf 1071983720075411622) (lf 972885278631592004) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 10470015004)) (node (node (lf 1252047977422446610) (lf 9150539929242110165056) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 1468229558448218178) (lf 1130507971080994852) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 2007219) (lf 11275321384)) (node (node (lf 55528357437477) (lf 9150611993433217990732) (lf 55528357437477) (lf 55528357437477)) (node (lf 53331750395977) (lf 134703462809670) (lf 53331750395977) (lf 53331750395977)) (lf 3293455) (lf 105565196386356)) (node (node (lf 12483649698) (lf 8456585306) (lf 12483649698) (lf 12483649698)) (node (lf 6376087627) (lf 8191120057635816423436) (lf 6376087627) (lf 6376087627)) (lf 3375473) (lf 9150666023434607001652))) (node (node (node (lf 1140957193) (lf 15436071014) (lf 1140957193) (lf 1140957193)) (node (lf 69823216705583) (lf 134700107366420) (lf 69823216705583) (lf 69823216705583)) (node (lf 62129454227497) (lf 999917871512141912) (lf 62129454227497) (lf 62129454227497)) (lf 918820093004709916)) (node (node (lf 85231410240267290920763402) (lf 1008922871206674504) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 57729259986953) (lf 1130514568285077542) (lf 57729259986953) (lf 57729259986953)) (lf 8523817079) (lf 8412670153098246389800)) (node (node (lf 6641602578041397330052) (lf 1080980466318393428) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14295916739) (lf 1130525566756962392) (lf 14295916739) (lf 14295916739)) (lf 3244321) (lf 7896071253637961613364)) (node (node (lf 1062944631225090188) (lf 1117019159479009382) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332690034775) (lf 936831192845123606) (lf 53332690034775) (lf 53332690034775)) (lf 3359103) (lf 123158187999296)))) (node (node (node (node (lf 1597603) (lf 13690945612) (lf 1597603) (lf 1597603)) (node (lf 91882494649641645491191824) (lf 1103490769484300296) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 7181492323) (lf 118754235842592) (lf 7181492323) (lf 7181492323)) (lf 126452293746699)) (node (node (lf 12013756563) (lf 918836585679126586) (lf 12013756563) (lf 12013756563)) (node (lf 13624713411) (lf 1130494776270176282) (lf 13624713411) (lf 13624713411)) (lf 69826572574827) (lf 1035913683316555804)) (node (node (lf 2214846491) (lf 1035953265466703944) (lf 2214846491) (lf 2214846491)) (node (lf 1679437) (lf 1130534359763107882) (lf 1679437) (lf 1679437)) (lf 69826438225983) (lf 11543314476)) (node (node (lf 3288670247) (lf 117654858448982) (lf 3288670247) (lf 3288670247)) (node (lf 118211661586583) (lf 7305649318299359805448) (lf 118211661586583) (lf 118211661586583)) (lf 3178821) (lf 954862083089530932))) (node (node (node (lf 10000375941) (lf 123159664394326) (lf 10000375941) (lf 10000375941)) (node (lf 12550824099) (lf 137998104789004) (lf 12550824099) (lf 12550824099)) (node (lf 1892455) (lf 8781623053369664536624) (lf 1892455) (lf 1892455)) (lf 105563585773596)) (node (node (lf 12147925125) (lf 8855473085556978401338) (lf 12147925125) (lf 12147925125)) (node (lf 117111747289221) (lf 138000520839200) (lf 117111747289221) (lf 117111747289221)) (lf 132507191877809) (lf 105564391079976)) (node (node (lf 11208532131) (lf 9150548943038434689100) (lf 11208532131) (lf 11208532131)) (node (lf 1712331) (lf 1130534361105285182) (lf 1712331) (lf 1712331)) (lf 3211529) (lf 8265096202707324796972)) (node (node (lf 96768366002340) (lf 1117015860944044122) (lf 96768366002340) (lf 96768366002340)) (node (lf 66526963769429) (lf 7969885227341442498568) (lf 66526963769429) (lf 66526963769429)) (lf 3318163) (lf 98964502954036))) (node (node (node (lf 614411) (lf 15033253984) (lf 614411) (lf 614411)) (node (lf 171531867521064) (lf 1130534357749841932) (lf 171531867521064) (lf 171531867521064)) (node (lf 62129454243941) (lf 7969930297422576746566) (lf 62129454243941) (lf 62129454243941)) (lf 864776895194464284)) (node (node (lf 14563860629) (lf 105560230543424) (lf 14563860629) (lf 14563860629)) (node (lf 127008023044291) (lf 1130514568150859812) (lf 127008023044291) (lf 127008023044291)) (lf 2023603) (lf 918826688061177896)) (node (node (lf 99517145063587) (lf 9150666036628746534988) (lf 99517145063587) (lf 99517145063587)) (node (lf 12396644407632368042000) (lf 1130517869235929162) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 3227925) (lf 117659824472116)) (node (node (lf 24741897609229) (lf 1026943867457142880) (lf 24741897609229) (lf 24741897609229)) (node (lf 12765570287405265141786) (lf 81370840039444) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3482023) (lf 116560715481146))) (node (node (node (lf 3288473609) (lf 136355548954736) (lf 3288473609) (lf 3288473609)) (node (lf 1573055) (lf 137998775877654) (lf 1573055) (lf 1573055)) (lf 66528037642313) (lf 8265096193911231774748)) (node (node (lf 102814874558611) (lf 1117009263874179144) (lf 102814874558611) (lf 102814874558611)) (node (lf 57730333745221) (lf 134701315325990) (lf 57730333745221) (lf 57730333745221)) (lf 8523800663) (lf 9150548923247225389096)) (node (node (lf 8412526040113757855876) (lf 9150593983432754987092) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5973385237) (lf 134705073422430) (lf 5973385237) (lf 5973385237)) (lf 3260711) (lf 864790091615698996)) (node (node (lf 4228259887) (lf 1117024657037197418) (lf 4228259887) (lf 4228259887)) (node (lf 12913153249393756520478) (lf 882790196339834906) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3506559) (lf 131954281152576))))) (node (node (node (node (node (lf 286725) (lf 14362001480) (lf 286725) (lf 286725)) (node (lf 4228243495) (lf 1130485978969063432) (lf 4228243495) (lf 4228243495)) (node (lf 1843297) (lf 972862188887408666) (lf 1843297) (lf 1843297)) (lf 589835)) (node (node (lf 1204243) (lf 864793389076840506) (lf 1204243) (lf 1204243)) (node (lf 35738356162593) (lf 1130507970141470742) (lf 35738356162593) (lf 35738356162593)) (lf 61030076604459) (lf 1008892084881145884)) (node (node (lf 12483518610) (lf 123151745499208) (lf 12483518610) (lf 12483518610)) (node (lf 57729796874249) (lf 1130507971483648042) (lf 57729796874249) (lf 57729796874249)) (lf 136356019618006) (lf 8486529186987256873000)) (node (node (lf 1324114368627269666) (lf 9150611997831264501844) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 1098997070630109332) (lf 7231754255613330292744) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3178801) (lf 1008905279020531764))) (node (node (node (lf 2483101701) (lf 13691240524) (lf 2483101701) (lf 2483101701)) (node (lf 132504104607913) (lf 1130517864806744072) (lf 132504104607913) (lf 132504104607913)) (node (lf 15504007331) (lf 891802893152731172) (lf 15504007331) (lf 15504007331)) (lf 756690506419077148)) (node (node (lf 10182836931262867980292) (lf 8265105217603160948794) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 15235375299) (lf 1130512368456482842) (lf 15235375299) (lf 15235375299)) (lf 16175194343) (lf 9150666010240467468316)) (node (node (lf 4228112411) (lf 8456585288) (lf 4228112411) (lf 4228112411)) (node (lf 44535388872717) (lf 1103500667773452336) (lf 44535388872717) (lf 44535388872717)) (lf 3187075) (lf 125355869110316)) (node (node (lf 26940786647049) (lf 1008923971389489238) (lf 26940786647049) (lf 26940786647049)) (node (lf 9076770979996205891734) (lf 7305676339897124077576) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293511) (lf 963869282344288308))) (node (node (node (lf 13221798021) (lf 136353804124246) (lf 13221798021) (lf 13221798021)) (node (lf 1387137825643986964) (lf 1130500272888872972) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 108203214782563847118798918) (lf 7674737355146901635140) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 10469720092)) (node (node (lf 117110136348821) (lf 954868679756546112) (lf 117110136348821) (lf 117110136348821)) (node (lf 1026932878448541828) (lf 134704670638112) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 132506990543024) (lf 11275026472)) (node (node (lf 12013854883) (lf 1117004865827717196) (lf 12013854883) (lf 12013854883)) (node (lf 1827019) (lf 134703328591940) (lf 1827019) (lf 1827019)) (lf 3244301) (lf 9150548925446248644652)) (node (node (lf 58827831894059) (lf 1117018059967332442) (lf 58827831894059) (lf 58827831894059)) (node (lf 14564384981) (lf 7969930263337716285448) (lf 14564384981) (lf 14564384981)) (lf 3359079) (lf 1008905281033994292))) (node (node (node (lf 95118293049477) (lf 15301689444) (lf 95118293049477) (lf 95118293049477)) (node (lf 1414164371814563866) (lf 1130500273425743892) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 62129454243913) (lf 7969930299621600002122) (lf 62129454243913) (lf 62129454243913)) (lf 1008892084880998428)) (node (node (lf 14496743572) (lf 1008918473160097864) (lf 14496743572) (lf 14496743572)) (node (lf 57729259987013) (lf 1130534359360454692) (lf 57729259987013) (lf 57729259987013)) (lf 1859763) (lf 1035920280117641256)) (node (node (lf 95119098552453) (lf 8855401042256591503444) (lf 95119098552453) (lf 95119098552453)) (node (lf 16174948557) (lf 1130534361910591562) (lf 16174948557) (lf 16174948557)) (lf 3162395) (lf 12080463924)) (node (node (lf 97318390292645) (lf 123153758896224) (lf 97318390292645) (lf 97318390292645)) (node (lf 794709) (lf 8191291198819703324692) (lf 794709) (lf 794709)) (lf 3408249) (lf 136351925076026)))) (node (node (node (node (lf 548899) (lf 15435874376) (lf 548899) (lf 548899)) (node (lf 35737416605737) (lf 1130493675550572552) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709958062288) (lf 104460584468512) (lf 123709958062288) (lf 123709958062288)) (lf 15033171979)) (node (node (lf 10134659219) (lf 8855301948771138011194) (lf 10134659219) (lf 10134659219)) (node (lf 1581246) (lf 1130525562327777302) (lf 1581246) (lf 1581246)) (lf 16175177901) (lf 1008892085552283676)) (node (node (lf 15944730714125) (lf 136347495645256) (lf 15944730714125) (lf 15944730714125)) (node (lf 50032947060803) (lf 1130514568553513002) (lf 50032947060803) (lf 50032947060803)) (lf 16712122612) (lf 9150620980841263448104)) (node (node (lf 15436415143) (lf 1117009263874359380) (lf 15436415143) (lf 15436415143)) (node (lf 1761367) (lf 7305586267904576503816) (lf 1761367) (lf 1761367)) (lf 3178809) (lf 1116991671688036404))) (node (node (node (lf 2483200005) (lf 125358553464916) (lf 2483200005) (lf 2483200005)) (node (lf 131954281685160) (lf 1103512759717183496) (lf 131954281685160) (lf 131954281685160)) (node (lf 1603338648727339044) (lf 999890383721447462) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 98966515908636)) (node (node (lf 14295408787) (lf 1035930175722438714) (lf 14295408787) (lf 14295408787)) (node (lf 55531042054213) (lf 1130525562596212762) (lf 55531042054213) (lf 55531042054213)) (lf 62129856913457) (lf 98967321215016)) (node (node (lf 6375858207) (lf 954875277229064268) (lf 6375858207) (lf 6375858207)) (node (lf 114912724033677) (lf 1130511271360757822) (lf 114912724033677) (lf 114912724033677)) (lf 3252619) (lf 11543756844)) (node (node (lf 3288670217) (lf 9150611998930776129622) (lf 3288670217) (lf 3288670217)) (node (lf 53332287348821) (lf 7305793433487435923464) (lf 53332287348821) (lf 53332287348821)) (lf 3178833) (lf 9150548929844295155764))) (node (node (node (lf 1188989885118226436) (lf 15435874394) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1098977826827436180) (lf 1130512367516958732) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135805189808295) (lf 7969930296323065118788) (lf 135805189808295) (lf 135805189808295)) (lf 10469851164)) (node (node (lf 1252047977422446610) (lf 918839883140268096) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 56630687899719) (lf 1130494776941264932) (lf 56630687899719) (lf 56630687899719)) (lf 2056437) (lf 11275157544)) (node (node (lf 1351717) (lf 9150593979034708475980) (lf 1351717) (lf 1351717)) (node (lf 1958111) (lf 1130517868967493702) (lf 1958111) (lf 1958111)) (lf 3211535) (lf 8486529189186280128556)) (node (node (lf 11544125602) (lf 126452293746778) (lf 11544125602) (lf 11544125602)) (node (lf 16711885013) (lf 999873891047030792) (lf 16711885013) (lf 16711885013)) (lf 3457387) (lf 1035926877456089140))) (node (node (node (lf 112161729912964) (lf 15435907174) (lf 112161729912964) (lf 112161729912964)) (node (lf 1126002723126591642) (lf 1130514567077117972) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 57731273269289) (lf 972891875701358672) (lf 57731273269289) (lf 57731273269289)) (lf 918820091930968092)) (node (node (lf 50029725442067) (lf 1117004865827602504) (lf 50029725442067) (lf 50029725442067)) (node (lf 44535120453641) (lf 1103489671985922086) (lf 44535120453641) (lf 44535120453641)) (lf 2007269) (lf 8412634124301227360296)) (node (node (lf 125905424130181) (lf 1026937269984641108) (lf 125905424130181) (lf 125905424130181)) (node (lf 6107619411) (lf 138002668781648) (lf 6107619411) (lf 6107619411)) (lf 3293467) (lf 837768491569725492)) (node (node (lf 130304007577765) (lf 9150621013826612281444) (lf 130304007577765) (lf 130304007577765)) (node (lf 696349) (lf 82470351667222) (lf 696349) (lf 696349)) (lf 3187075) (lf 116561118134336)))) (node (node (node (node (lf 1597573) (lf 1032264) (lf 1597573) (lf 1597573)) (node (lf 62126769446953) (lf 1130500272620437512) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101264080) (lf 108858631045152) (lf 15101264080) (lf 15101264080)) (lf 126450683035659)) (node (node (lf 10403111059) (lf 102261695512634) (lf 10403111059) (lf 10403111059)) (node (lf 4765294659) (lf 134700509429786) (lf 4765294659) (lf 4765294659)) (lf 1080994217999302828) (lf 1026906484061798428)) (node (node (lf 10537353356) (lf 123152416637000) (lf 10537353356) (lf 10537353356)) (node (lf 12175328519691929477130) (lf 1130525563669954602) (lf 12175328519691929477130) (lf 12175328519691929477130)) (lf 2056429) (lf 9150395803058917769260)) (node (node (lf 2751782949) (lf 1008923970718351446) (lf 2751782949) (lf 2751782949)) (node (lf 122610110881991) (lf 936823494652723208) (lf 122610110881991) (lf 122610110881991)) (lf 3522875) (lf 8855355988668131672116))) (node (node (node (lf 10000343173) (lf 136353669906516) (lf 10000343173) (lf 10000343173)) (node (lf 12550840499) (lf 1103466580496564236) (lf 12550840499) (lf 12550840499)) (node (lf 1099004218327990436) (lf 999892582744703018) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 8855247889082935050268)) (node (node (lf 10537312389) (lf 102263037837370) (lf 10537312389) (lf 10537312389)) (node (lf 125907840311491) (lf 137999849668640) (lf 125907840311491) (lf 125907840311491)) (lf 1657386792662138928) (lf 8412526037910170271784)) (node (node (lf 2617548835) (lf 9150539935839179931724) (lf 2617548835) (lf 2617548835)) (node (lf 1062963875027697804) (lf 1130522266477199422) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3350935) (lf 918828888023990316)) (node (node (lf 92919941079177) (lf 1026943867054456922) (lf 92919941079177) (lf 92919941079177)) (node (lf 66526963769431) (lf 882780300735184904) (lf 66526963769431) (lf 66526963769431)) (lf 3490135) (lf 98963160776756))) (node (node (node (lf 106507) (lf 1032282) (lf 106507) (lf 106507)) (node (lf 8120606761) (lf 1103500665357533196) (lf 8120606761) (lf 8120606761)) (node (lf 1108012517094375590) (lf 8781650085962545086532) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 7527109337371195686940)) (node (node (lf 14429642899) (lf 963875879414054976) (lf 14429642899) (lf 14429642899)) (node (lf 1468229559387750471) (lf 1103489671851704356) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 2056439) (lf 7084387486198430908456)) (node (node (lf 55528894308389) (lf 1026932873683042380) (lf 55528894308389) (lf 55528894308389)) (node (lf 62127843418185) (lf 138001997692998) (lf 62127843418185) (lf 62127843418185)) (lf 3326223) (lf 12080185396)) (node (node (lf 1417261) (lf 1117024657037197402) (lf 1417261) (lf 1417261)) (node (lf 6376087579) (lf 882782499758440460) (lf 6376087579) (lf 6376087579)) (lf 3408241) (lf 105565599039546))) (node (node (node (lf 2214731789) (lf 16107044970) (lf 2214731789) (lf 2214731789)) (node (lf 11732417495893935505438) (lf 137998642249748) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 66527500738633) (lf 1071975465952804952) (lf 66527500738633) (lf 66527500738633)) (lf 8855355975473992138780)) (node (node (lf 85232590831888008332066826) (lf 1026937269984591944) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 48933703852101) (lf 1103496269055787046) (lf 48933703852101) (lf 48933703852101)) (lf 8121147495) (lf 954855487093506088)) (node (node (lf 8412526040113757855906) (lf 1117009263874228308) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14295916691) (lf 134704670769240) (lf 14295916691) (lf 14295916691)) (lf 3162407) (lf 864790090541957172)) (node (node (lf 1062946280693858444) (lf 9150666050922397696102) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 69825498701915) (lf 1071939182069088278) (lf 69825498701915) (lf 69825498701915)) (lf 3383707) (lf 125357211287616)))) (node (node (node (node (lf 106663500726404) (lf 123158993305676) (lf 106663500726404) (lf 106663500726404)) (node (lf 91882494649641645491159056) (lf 1130512367248523272) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 15504023779) (lf 130849266532384) (lf 15504023779) (lf 15504023779)) (lf 92369446043676)) (node (node (lf 14161240211) (lf 918836587021303866) (lf 14161240211) (lf 14161240211)) (node (lf 14161584323) (lf 1130496975293464602) (lf 14161584323) (lf 14161584323)) (lf 69826572574823) (lf 8855473069064303984668)) (node (node (lf 2214846487) (lf 1080989262411497544) (lf 2214846487) (lf 2214846487)) (node (lf 44535388921925) (lf 1130507971886301232) (lf 44535388921925) (lf 44535388921925)) (lf 1720444884563640414) (lf 112161729380396)) (node (node (lf 26940786663433) (lf 1080981565830021206) (lf 26940786663433) (lf 26940786663433)) (node (lf 122609976533143) (lf 738665112659066888) (lf 122609976533143) (lf 122609976533143)) (lf 3162439) (lf 8265096207105371308084))) (node (node (node (lf 11074117765) (lf 125358687682646) (lf 11074117765) (lf 11074117765)) (node (lf 12550824083) (lf 1103472078054785036) (lf 12550824083) (lf 12550824083)) (node (lf 61029942616135) (lf 999895881279586352) (lf 61029942616135) (lf 61029942616135)) (lf 10469572636)) (node (node (lf 14295408773) (lf 1035930177333149754) (lf 14295408773) (lf 14295408773)) (node (lf 125907840311429) (lf 138001460477984) (lf 125907840311429) (lf 125907840311429)) (lf 132507124990160) (lf 11274879016)) (node (node (lf 11476967587) (lf 1008918473160212556) (lf 11476967587) (lf 11476967587)) (node (lf 1712327) (lf 1103490773510832196) (lf 1712327) (lf 1712327)) (lf 3227913) (lf 8855392013067104190508)) (node (node (lf 92919873962120) (lf 123153758814298) (lf 92919873962120) (lf 92919873962120)) (node (lf 66526426865737) (lf 891787499989942280) (lf 66526426865737) (lf 66526426865737)) (lf 3514795) (lf 8412724202890844700724))) (node (node (node (lf 1155085) (lf 131956428636256) (lf 1155085) (lf 1155085)) (node (lf 1405189058732654632) (lf 1130488178797658132) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 66527500755045) (lf 936857581124190278) (lf 66527500755045) (lf 66527500755045)) (lf 864776896402423836)) (node (node (lf 14563860617) (lf 105561572720704) (lf 14563860617) (lf 14563860617)) (node (lf 15503909063) (lf 1103496268921569316) (lf 15503909063) (lf 15503909063)) (lf 2056419) (lf 954855485617012776)) (node (node (lf 125905424130211) (lf 963886874530332756) (lf 125905424130211) (lf 125905424130211)) (node (lf 12396716465226405969936) (lf 1103500669518282826) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 3162391) (lf 12080332852)) (node (node (lf 26941055082509) (lf 9150612004428334268512) (lf 26941055082509) (lf 26941055082509)) (node (lf 794715) (lf 8191120062033862934548) (lf 794715) (lf 794715)) (lf 3359091) (lf 12482986042))) (node (node (node (lf 5435957257) (lf 16107159664) (lf 5435957257) (lf 5435957257)) (node (lf 1564858) (lf 1130493676490096662) (lf 1564858) (lf 1564858)) (lf 66528037642281) (lf 8486457122796149047324)) (node (node (lf 102265051635858) (lf 117653784674376) (lf 102265051635858) (lf 102265051635858)) (node (lf 48933166948361) (lf 137999850209318) (lf 48933166948361) (lf 48933166948361)) (lf 7986798679) (lf 1008898681950912552)) (node (node (lf 1324083581899038754) (lf 1008922873220038740) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 48933972254741) (lf 138003608305758) (lf 48933972254741) (lf 48933972254741)) (lf 3309863) (lf 8855301945472603127860)) (node (node (lf 7449485359) (lf 136347898544234) (lf 7449485359) (lf 7449485359)) (node (lf 12913288357932669026334) (lf 8191264180520473935898) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3539327) (lf 136352327729216))))) (node (node (node (node (node (lf 548869) (lf 737352) (lf 548869) (lf 548869)) (node (lf 7449468967) (lf 1130488177992351752) (lf 7449468967) (lf 7449468967)) (node (lf 6510338129) (lf 90166933094432) (lf 6510338129) (lf 6510338129)) (lf 13690830859)) (node (node (lf 1543675923) (lf 8265006138411358617658) (lf 1543675923) (lf 1543675923)) (node (lf 4362477601) (lf 1130512368188047382) (lf 4362477601) (lf 4362477601)) (lf 1630363545429098538) (lf 85769021243420)) (node (node (lf 1286173) (lf 125351037190216) (lf 1286173) (lf 1286173)) (node (lf 57730333745161) (lf 1103489672254357546) (lf 57730333745161) (lf 57730333745161)) (lf 2039929) (lf 8855464068462118993960)) (node (node (lf 127004935774371) (lf 1026937271729553492) (lf 127004935774371) (lf 127004935774371)) (node (lf 9002984002601856041108) (lf 7453115184498247565320) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3211569) (lf 1026919677798449204))) (node (node (node (lf 4630585349) (lf 117661971955796) (lf 4630585349) (lf 4630585349)) (node (lf 105564995944616) (lf 1130525561388253192) (lf 105564995944616) (lf 105564995944616)) (node (lf 1876069) (lf 7969930278730879074340) (lf 1876069) (lf 1876069)) (lf 9150341751067296202780)) (node (node (lf 10182981046450943836164) (lf 963872583295090746) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1613893) (lf 1130514567479771162) (lf 1613893) (lf 1613893)) (lf 16108085478) (lf 94569274638376)) (node (node (lf 6375596059) (lf 1117024657037197384) (lf 6375596059) (lf 6375596059)) (node (lf 130306155323595) (lf 1130525564072607792) (lf 130306155323595) (lf 130306155323595)) (lf 3195139) (lf 11543593004)) (node (node (lf 2751766537) (lf 8855446079352376918102) (lf 2751766537) (lf 2751766537)) (node (lf 9076798002144061472918) (lf 7453250292487068925960) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3342663) (lf 8265105214304626065460))) (node (node (node (lf 1122313) (lf 14362329174) (lf 1122313) (lf 1122313)) (node (lf 99517816152213) (lf 1130507969470382092) (lf 99517816152213) (lf 99517816152213)) (node (lf 108203214782563847118798886) (lf 7969885260326791331908) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 123155772080156)) (node (node (lf 117110136283269) (lf 105559156654144) (lf 117110136283269) (lf 117110136283269)) (node (lf 1026937276495052932) (lf 138003608223776) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 811059) (lf 123156577386536)) (node (node (lf 15235080355) (lf 112158642487372) (lf 15235080355) (lf 15235080355)) (node (lf 1958091) (lf 1130534361507938372) (lf 1958091) (lf 1958091)) (lf 3260685) (lf 963864886713696300)) (node (node (lf 90067113590792198824411146) (lf 125352782102618) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15101272279) (lf 936823496263729160) (lf 15101272279) (lf 15101272279)) (lf 3424615) (lf 8486529193584326639668))) (node (node (node (lf 112711552966797) (lf 131956697071716) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015911276699) (lf 1130507970007253012) (lf 105015911276699) (lf 105015911276699)) (node (lf 62129454243881) (lf 972888577166475338) (lf 62129454243881) (lf 62129454243881)) (lf 1026906483658915868)) (node (node (lf 14496743560) (lf 1026932871938015304) (lf 14496743560) (lf 14496743560)) (node (lf 40136939708425) (lf 1130496976098770982) (lf 40136939708425) (lf 40136939708425)) (lf 1728691) (lf 1080956277062434856)) (node (node (lf 125905692598437) (lf 9150548947436481200212) (lf 125905692598437) (lf 125905692598437)) (node (lf 16175079633) (lf 1103500669920936016) (lf 16175079633) (lf 16175079633)) (lf 3195163) (lf 131953475846196)) (node (node (lf 97318390292621) (lf 1080987064327864416) (lf 97318390292621) (lf 97318390292621)) (node (lf 794701) (lf 693636808134836246) (lf 794701) (lf 794701)) (lf 3449251) (lf 12483280954)))) (node (node (node (node (lf 9518817198302440800260) (lf 868424) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 62125695672361) (lf 1130494775062216712) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101313240) (lf 107759119400992) (lf 15101313240) (lf 15101313240)) (lf 15301640203)) (node (node (lf 10403094675) (lf 9150449853951027707962) (lf 10403094675) (lf 10403094675)) (node (lf 12953567408) (lf 134700241584150) (lf 12953567408) (lf 12953567408)) (lf 15906676941) (lf 8855446047466539712540)) (node (node (lf 18143888187405) (lf 8456454216) (lf 18143888187405) (lf 18143888187405)) (node (lf 58829979623499) (lf 1130517867088445482) (lf 58829979623499) (lf 58829979623499)) (lf 136905708437720) (lf 9150666016837537234984)) (node (node (lf 15436406946) (lf 116556689129556) (lf 15436406946) (lf 15436406946)) (node (lf 52232775721031) (lf 7674521149379438624776) (lf 52232775721031) (lf 52232775721031)) (lf 3227961) (lf 918833286070501428))) (node (node (node (lf 4630683653) (lf 126458065109076) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 1130534357481406472) (lf 1466419) (lf 1466419)) (node (lf 1603338648727093284) (lf 882798992432857130) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 810733699665920028)) (node (node (lf 99516339626131) (lf 102261695660090) (lf 99516339626131) (lf 99516339626131)) (node (lf 55531042086981) (lf 137999044902938) (lf 55531042086981) (lf 55531042086981)) (lf 62129856716849) (lf 810740296735686696)) (node (node (lf 10625612834976808796176) (lf 8265096220299510841420) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 130305886822541) (lf 1130512370872401982) (lf 130305886822541) (lf 130305886822541)) (lf 3260675) (lf 7084387488397454164012)) (node (node (lf 57727649128457) (lf 1035945570495938646) (lf 57727649128457) (lf 57727649128457)) (node (lf 48934106603593) (lf 7453367386077380771848) (lf 48934106603593) (lf 48934106603593)) (lf 3211601) (lf 963869284760207412))) (node (node (node (lf 9740205152083120300036) (lf 868442) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 134152566636692) (lf 1130514566540247052) (lf 134152566636692) (lf 134152566636692)) (node (lf 1108016365720846534) (lf 936856481612562500) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 131951865233436)) (node (node (lf 152837887811602) (lf 7896161332227578953792) (lf 152837887811602) (lf 152837887811602)) (node (lf 56630687883331) (lf 1130496975964553252) (lf 56630687883331) (lf 56630687883331)) (lf 2007267) (lf 131952670539816)) (node (node (lf 55528894275619) (lf 1008918475173527628) (lf 55528894275619) (lf 55528894275619)) (node (lf 1071978771065159878) (lf 1103500669249847366) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 3244303) (lf 9150611975841031946284)) (node (node (lf 12483657899) (lf 131948912394330) (lf 12483657899) (lf 12483657899)) (node (lf 16711950553) (lf 8781650052977196253192) (lf 16711950553) (lf 16711950553)) (lf 3285391) (lf 1035926878798266420))) (node (node (node (lf 112161730035853) (lf 131956831289446) (lf 112161730035853) (lf 112161730035853)) (node (lf 1564735) (lf 1130517865612050452) (lf 1564735) (lf 1564735)) (node (lf 66528037642341) (lf 8781650092559614853200) (lf 66528037642341) (lf 66528037642341)) (lf 8412634117704157593628)) (node (node (lf 50031738724379) (lf 963886874261880904) (lf 50031738724379) (lf 50031738724379)) (node (lf 57730333745223) (lf 1103490771497566246) (lf 57730333745223) (lf 57730333745223)) (lf 2007253) (lf 9150503887250951602216)) (node (node (lf 125906229502117) (lf 1035944469373599828) (lf 125906229502117) (lf 125906229502117)) (node (lf 5839151123) (lf 1130534362313244752) (lf 5839151123) (lf 5839151123)) (lf 3178785) (lf 864790089333997620)) (node (node (lf 1062946280693907620) (lf 1117018059967381604) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 630813) (lf 7674737329858134196246) (lf 630813) (lf 630813)) (lf 3219847) (lf 117660629778496)))) (node (node (node (node (lf 1335443) (lf 116561923440716) (lf 1335443) (lf 1335443)) (node (lf 91880723694654925561987088) (lf 1130507969201946632) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6913040483) (lf 972891874627551264) (lf 6913040483) (lf 6913040483)) (lf 136347495645195)) (node (node (lf 12013723795) (lf 102263037689914) (lf 12013723795) (lf 12013723795)) (node (lf 5033746499) (lf 137999044313114) (lf 5033746499) (lf 5033746499)) (lf 1957999) (lf 9150611967044938924060)) (node (node (lf 86321998758028) (lf 1117015860944044104) (lf 86321998758028) (lf 86321998758028)) (node (lf 12175328519691862294538) (lf 134701583761450) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 2007277) (lf 102266124582956)) (node (node (lf 22542605918217) (lf 1026938369496268886) (lf 22542605918217) (lf 22542605918217)) (node (lf 122610110881943) (lf 74773770272776) (lf 122610110881943) (lf 122610110881943)) (lf 3277119) (lf 918833288486420532))) (node (node (node (lf 11074084997) (lf 14228111444) (lf 11074084997) (lf 11074084997)) (node (lf 12148170915) (lf 1130488178260787212) (lf 12148170915) (lf 12148170915)) (node (lf 9003074083391570215076) (lf 7969876242132420296752) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 810733703289798684)) (node (node (lf 12147990677) (lf 1008908579568877626) (lf 12147990677) (lf 12147990677)) (node (lf 125908377182403) (lf 138000118136864) (lf 125908377182403) (lf 125908377182403)) (lf 1657386792661942320) (lf 8855247895680004816936)) (node (node (lf 2885984291) (lf 963882476483821644) (lf 2885984291) (lf 2885984291)) (node (lf 1062962225558880396) (lf 1130525565012131902) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3482023) (lf 7896161321232462676012)) (node (node (lf 97318121824393) (lf 123152416637018) (lf 97318121824393) (lf 97318121824393)) (node (lf 66526426882121) (lf 7453376393276635529224) (lf 66526426882121) (lf 66526426882121)) (lf 3391835) (lf 1080962874132348980))) (node (node (node (lf 221195) (lf 125359358771296) (lf 221195) (lf 221195)) (node (lf 8120705065) (lf 1130525561656688652) (lf 8120705065) (lf 8120705065)) (node (lf 1108016365720617126) (lf 1071964470836527172) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 837755298638151708)) (node (node (lf 14362534034) (lf 1008911876090445888) (lf 14362534034) (lf 14362534034)) (node (lf 1468229559387742274) (lf 1103490771363348516) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 2023651) (lf 7822257249148155150376)) (node (node (lf 55528894341157) (lf 8855473095452583051340) (lf 55528894341157) (lf 55528894341157)) (node (lf 62128917192781) (lf 1103512763877933126) (lf 62128917192781) (lf 62128917192781)) (lf 3178773) (lf 112162266251316)) (node (node (lf 26941055131685) (lf 131949851967578) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107521051) (lf 8191264172823892541452) (lf 6107521051) (lf 6107521051)) (lf 3441009) (lf 12482838586))) (node (node (node (lf 5435957261) (lf 16643981418) (lf 5435957261) (lf 5435957261)) (node (lf 12886466746) (lf 1130534358286712852) (lf 12886466746) (lf 12886466746)) (node (lf 66527500738601) (lf 1071978764487688286) (lf 66527500738601) (lf 66527500738601)) (lf 9150503880653881835548)) (node (node (lf 85232590957989897477251082) (lf 1035944469373550664) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 57729796874309) (lf 1130517866820010022) (lf 57729796874309) (lf 57729796874309)) (lf 8121147479) (lf 9150539916047970631720)) (node (node (lf 8412490009117514285188) (lf 116556688998484) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14430134467) (lf 138003205652568) (lf 14430134467) (lf 14430134467)) (lf 3211559) (lf 8265006135112823734324)) (node (node (lf 3288719403) (lf 1080990362862747750) (lf 3288719403) (lf 3288719403)) (node (lf 69825498701911) (lf 855768595756744730) (lf 69825498701911) (lf 69825498701911)) (lf 3408255) (lf 126456722931776)))) (node (node (node (node (lf 1089541) (lf 126457528238156) (lf 1089541) (lf 1089541)) (node (lf 106114751766697) (lf 1103492968507588616) (lf 106114751766697) (lf 106114751766697)) (node (lf 15369789635) (lf 747687705076613156) (lf 15369789635) (lf 15369789635)) (lf 756690504137375772)) (node (node (lf 7748434236364146507923) (lf 954865381624414266) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15235326147) (lf 1130500273828397082) (lf 15235326147) (lf 15235326147)) (lf 69826438324327) (lf 1080949679992946716)) (node (node (lf 4228128799) (lf 1117018059967332424) (lf 4228128799) (lf 4228128799)) (node (lf 5436448843) (lf 1130512369932877872) (lf 5436448843) (lf 5436448843)) (lf 1720444884563640382) (lf 116559775957036)) (node (node (lf 2751782921) (lf 1117010363385856086) (lf 2751782921) (lf 2751782921)) (node (lf 9076798002144061571270) (lf 7305658325498614562824) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211591) (lf 8855392017465150701620))) (node (node (node (lf 13221601413) (lf 126458199326806) (lf 13221601413) (lf 13221601413)) (node (lf 1482805) (lf 1130493675819008012) (lf 1482805) (lf 1482805)) (node (lf 61029942616103) (lf 7674755366246876266558) (lf 61029942616103) (lf 61029942616103)) (lf 112160655638556)) (node (node (lf 14295670933) (lf 1080966172667363386) (lf 14295670933) (lf 14295670933)) (node (lf 125908377182341) (lf 134703328296992) (lf 125908377182341) (lf 125908377182341)) (lf 132507124990128) (lf 112161460944936)) (node (node (lf 12013838499) (lf 1026932871938129996) (lf 12013838499) (lf 12013838499)) (node (lf 1827025) (lf 1130512371275055172) (lf 1827025) (lf 1827025)) (lf 3293449) (lf 954857687458938924)) (node (node (lf 1400875) (lf 1035953265466703962) (lf 1400875) (lf 1400875)) (node (lf 66526963769417) (lf 8781541966586139164680) (lf 66526963769417) (lf 66526963769417)) (lf 3375461) (lf 1008905279691817012))) (node (node (node (lf 80999653353768227677749252) (lf 136354475212896) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638576050203) (lf 137998641659924) (lf 34638576050203) (lf 34638576050203)) (node (lf 57731273498697) (lf 8191327255104513048646) (lf 57731273498697) (lf 57731273498697)) (lf 918820090991411228)) (node (node (lf 14563844233) (lf 9150593972437638709312) (lf 14563844233) (lf 14563844233)) (node (lf 126458200121538) (lf 1130517866685792292) (lf 126458200121538) (lf 126458200121538)) (lf 2056403) (lf 963862685005971496)) (node (node (lf 125905692565667) (lf 8265105231896812109908) (lf 125905692565667) (lf 125905692565667)) (node (lf 12396716473473078755344) (lf 1130525565817438282) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 3227927) (lf 123157382692916)) (node (node (lf 1351106279510458404) (lf 1026943868799320160) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 745557) (lf 7969876226739257507860) (lf 745557) (lf 745557)) (lf 3391859) (lf 125356808634426))) (node (node (node (lf 3288604689) (lf 16644030584) (lf 3288604689) (lf 3288604689)) (node (lf 1581121) (lf 1130494776001740822) (lf 1581121) (lf 1581121)) (lf 62129453998121) (lf 954848890023739420)) (node (node (lf 10470252690) (lf 1008923970718318664) (lf 10470252690) (lf 10470252690)) (node (lf 57729259970569) (lf 1103512761730449446) (lf 57729259970569) (lf 57729259970569)) (lf 16712130791) (lf 1026913080728829992)) (node (node (lf 10847144907794660253730) (lf 8486529211176512684116) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 119311307530437) (lf 1130534363252768862) (lf 119311307530437) (lf 119311307530437)) (lf 3195179) (lf 954862082686779444)) (node (node (lf 3154468903) (lf 1117024657439916144) (lf 3154468903) (lf 3154468903)) (node (lf 12913288357382577635358) (lf 7969930273233320935450) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 11274616843) (lf 12885934144))))) (node (node (node (node (node (lf 286739) (lf 15033172040) (lf 286739) (lf 286739)) (node (lf 7449600047) (lf 137997836353544) (lf 7449600047) (lf 7449600047)) (node (lf 53332689952801) (lf 91266444738592) (lf 53332689952801) (lf 53332689952801)) (lf 14227767307)) (node (node (lf 1812111379) (lf 8486367067296275890234) (lf 1812111379) (lf 1812111379)) (node (lf 12953567408) (lf 1130514567211335702) (lf 12953567408) (lf 12953567408)) (lf 16175177957) (lf 1116978477548650524)) (node (node (lf 18143888236565) (lf 7114276936) (lf 18143888236565) (lf 18143888236565)) (node (lf 99135754527527676485877828) (lf 1103490771766001706) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 8121032793) (lf 9150611973642008690728)) (node (node (lf 11275657378) (lf 1035944469642133588) (lf 11275657378) (lf 11275657378)) (node (lf 1098995421161226388) (lf 7674476113383164837896) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3309873) (lf 1035926877187407924))) (node (node (node (lf 1409392645) (lf 14227816532) (lf 1409392645) (lf 1409392645)) (node (lf 131953275011240) (lf 134699302060040) (lf 131953275011240) (lf 131953275011240)) (node (lf 57731139018789) (lf 936838889426518052) (lf 57731139018789) (lf 57731139018789)) (lf 8486276978811053899804)) (node (node (lf 10537312403) (lf 1008908577555562554) (lf 10537312403) (lf 10537312403)) (node (lf 46734412161093) (lf 1130517866014703642) (lf 46734412161093) (lf 46734412161093)) (lf 1974385) (lf 7822194198753371848744)) (node (node (lf 4228112407) (lf 131949851967560) (lf 4228112407) (lf 4228112407)) (node (lf 114912724082829) (lf 134701986414640) (lf 114912724082829) (lf 114912724082829)) (lf 3219847) (lf 131952938975276)) (node (node (lf 7046766629) (lf 9150593984532266614870) (lf 7046766629) (lf 7046766629)) (node (lf 9076798001593970114710) (lf 7674611221371986198536) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490121) (lf 8412679166894570913844))) (node (node (node (lf 40134926016521) (lf 15033172058) (lf 40134926016521) (lf 40134926016521)) (node (lf 134152566751396) (lf 1103489670241091596) (lf 134152566751396) (lf 134152566751396)) (node (lf 127008828350631) (lf 891820485338775620) (lf 127008828350631) (lf 127008828350631)) (lf 125354795368476)) (node (node (lf 7822230220957683957892) (lf 1008911876090298432) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1026937276964839556) (lf 16442523680) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1666396739890462770) (lf 125355600674856)) (node (node (lf 12013887651) (lf 8412724216084984234060) (lf 12013887651) (lf 12013887651)) (node (lf 1827015) (lf 1130514570432561222) (lf 1827015) (lf 1827015)) (lf 3293453) (lf 1008900880974168108)) (node (node (lf 90068884532267570048622602) (lf 126450951569498) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16711885015) (lf 8781587002582412951560) (lf 16711885015) (lf 16711885015)) (lf 3457383) (lf 8855464075059188760628))) (node (node (node (lf 94568470126724) (lf 136354743648356) (lf 94568470126724) (lf 94568470126724)) (node (lf 105015911211163) (lf 1103489670777962516) (lf 105015911211163) (lf 105015911211163)) (node (lf 66527500755017) (lf 999910174930747466) (lf 66527500755017) (lf 66527500755017)) (lf 1035913683047874588)) (node (node (lf 14496727176) (lf 1035940071326974024) (lf 14496727176) (lf 14496727176)) (node (lf 48933703852103) (lf 1130500274633703462) (lf 48933703852103) (lf 48933703852103)) (lf 9224480056518695862450) (lf 1116985074618269736)) (node (node (lf 99517145063557) (lf 963886876946251860) (lf 99517145063557) (lf 99517145063557)) (node (lf 132506252353741) (lf 1130525566220091472) (lf 132506252353741) (lf 132506252353741)) (lf 3244315) (lf 136351522422836)) (node (node (lf 95119232770189) (lf 1117015861346893920) (lf 95119232770189) (lf 95119232770189)) (node (lf 794653) (lf 7010456384819777716246) (lf 794653) (lf 794653)) (lf 3473785) (lf 12885491776)))) (node (node (node (node (lf 1204357) (lf 16107044936) (lf 1204357) (lf 1204357)) (node (lf 62126769446957) (lf 1103475376321282056) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101313232) (lf 936857579513495584) (lf 15101313232) (lf 15101313232)) (lf 16643981323)) (node (node (lf 12013707411) (lf 864793391492759610) (lf 12013707411) (lf 12013707411)) (node (lf 1581232) (lf 137998776467478) (lf 1581232) (lf 1581232)) (lf 15906676909) (lf 9150593952646429409308)) (node (node (lf 86322065875085) (lf 1026943867054456904) (lf 86322065875085) (lf 86322065875085)) (node (lf 58829979607107) (lf 1103500667370799146) (lf 58829979607107) (lf 58829979607107)) (lf 16712106200) (lf 7822230229749414133804)) (node (node (lf 1384489) (lf 9150666041026793046100) (lf 1384489) (lf 1384489)) (node (lf 52232641372183) (lf 675614717875765256) (lf 52232641372183) (lf 52232641372183)) (lf 3277113) (lf 8265060178308352278580))) (node (node (node (lf 4630814725) (lf 14227947604) (lf 4630814725) (lf 4630814725)) (node (lf 3959857203) (lf 1130484879725854732) (lf 3959857203) (lf 3959857203)) (node (lf 1099008066820260036) (lf 891806191687614506) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 8412526031313100505116)) (node (node (lf 117108525670547) (lf 1080966172667232314) (lf 117108525670547) (lf 117108525670547)) (node (lf 97926090784102505085681668) (lf 1130534358689366042) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 62129454063665) (lf 7896017203845363302440)) (node (node (lf 10625756967207516225552) (lf 8412670172889455689804) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1062963875027697860) (lf 1130514569895690302) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3293443) (lf 837764094731173932)) (node (node (lf 7046766601) (lf 1080981566769725526) (lf 7046766601) (lf 7046766601)) (node (lf 66526426882133) (lf 7674728314962298044424) (lf 66526426882133) (lf 66526426882133)) (lf 3244369) (lf 1008905279020679220))) (node (node (node (lf 11342520453) (lf 16107044954) (lf 11342520453) (lf 11342520453)) (node (lf 4362510377) (lf 1103496267310956556) (lf 4362510377) (lf 4362510377)) (node (lf 1108016365720846502) (lf 8191327254005001420868) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 136349911810076)) (node (node (lf 152837887868951) (lf 8265096213702441074752) (lf 152837887868951) (lf 152837887868951)) (node (lf 1468220762355195970) (lf 1130500274499485732) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 2007251) (lf 136350717116456)) (node (node (lf 29140078370853) (lf 8486529206778466173004) (lf 29140078370853) (lf 29140078370853)) (node (lf 1712209) (lf 1130525565549002822) (lf 1712209) (lf 1712209)) (lf 3260687) (lf 1080958476085968940)) (node (node (lf 102266125508770) (lf 136347495776346) (lf 102266125508770) (lf 102266125508770)) (node (lf 1117015867454570708) (lf 1071931485487693832) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3309935) (lf 1080962874132480052))) (node (node (node (lf 1215997190170869770) (lf 136354877866086) (lf 1215997190170869770) (lf 1215997190170869770)) (node (lf 69823350956091) (lf 1103500665894404116) (lf 69823350956091) (lf 69823350956091)) (node (lf 62129454227529) (lf 1071971067906293840) (lf 62129454227529) (lf 62129454227529)) (lf 8486421093999130017820)) (node (node (lf 50031738740763) (lf 116554273030216) (lf 50031738740763) (lf 50031738740763)) (node (lf 48933166964745) (lf 1130512369261789222) (lf 48933166964745) (lf 48933166964745)) (lf 2007221) (lf 7896161319033439420456)) (node (node (lf 125906229436549) (lf 116555346821204) (lf 125906229436549) (lf 125906229436549)) (node (lf 14430150867) (lf 1103503968992739416) (lf 14430150867) (lf 14430150867)) (lf 3211553) (lf 7822284277342989189172)) (node (node (lf 1062946280693907596) (lf 9150666049822886068324) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1826911) (lf 891795196571336726) (lf 1826911) (lf 1826911)) (lf 3416479) (lf 12885639232)))) (node (node (node (node (lf 1597587) (lf 117661435084876) (lf 1597587) (lf 1597587)) (node (lf 91882494582086001678942224) (lf 1103489669972656136) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 7181475939) (lf 114356189265952) (lf 7181475939) (lf 7181475939)) (lf 1117015860944044043)) (node (node (lf 14161207443) (lf 8486421110491804434490) (lf 14161207443) (lf 14161207443)) (node (lf 13356277955) (lf 1130493676758532122) (lf 13356277955) (lf 13356277955)) (lf 62129856929895) (lf 1026906485403975708)) (node (node (lf 10537304204) (lf 123153758814280) (lf 10537304204) (lf 10537304204)) (node (lf 13691871426) (lf 138000118644778) (lf 13691871426) (lf 13691871426)) (lf 16779215084) (lf 105564659515436)) (node (node (lf 57727112241189) (lf 1035945568885227606) (lf 57727112241189) (lf 57727112241189)) (node (lf 119311441649815) (lf 6125057697579801018376) (lf 119311441649815) (lf 119311441649815)) (lf 3547567) (lf 7896161325630509187124))) (node (node (node (lf 13221568645) (lf 14362034262) (lf 13221568645) (lf 13221568645)) (node (lf 12148170899) (lf 134699569905676) (lf 12148170899) (lf 12148170899)) (node (lf 1099008066820014244) (lf 972874283515314224) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 102265050841116)) (node (node (lf 14295474325) (lf 1035930175990972474) (lf 14295474325) (lf 14295474325)) (node (lf 125908377247941) (lf 134701985955872) (lf 125908377247941) (lf 125908377247941)) (lf 1657386792259289136) (lf 9150395800859894513704)) (node (node (lf 2886000675) (lf 8265105227498765598796) (lf 2886000675) (lf 2886000675)) (node (lf 1062963875027648652) (lf 138001460822078) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3178761) (lf 954857685043019820)) (node (node (lf 97318121808009) (lf 1080987063388209242) (lf 97318121808009) (lf 97318121808009)) (node (lf 53332287332425) (lf 7674737322161552801800) (lf 53332287332425) (lf 53332287332425)) (lf 3277151) (lf 1116991671688183860))) (node (node (node (lf 352267) (lf 126458870415456) (lf 352267) (lf 352267)) (node (lf 171528109326376) (lf 134699570495500) (lf 171528109326376) (lf 171528109326376)) (node (lf 9076870067985174806694) (lf 909835983359918150) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 837755299711893532)) (node (node (lf 10134659209) (lf 1035933474257322048) (lf 10134659209) (lf 10134659209)) (node (lf 15503777987) (lf 1130512369127571492) (lf 15503777987) (lf 15503777987)) (lf 2023635) (lf 837761895707918376)) (node (node (lf 55528894275589) (lf 1035940072937799756) (lf 55528894275589) (lf 55528894275589)) (node (lf 62128917192777) (lf 1130534361642156102) (lf 62128917192777) (lf 62128917192777)) (lf 3195157) (lf 116560312827956)) (node (node (lf 26941055131661) (lf 136347898544218) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232909840411) (lf 8191291194421656813580) (lf 52232909840411) (lf 52232909840411)) (lf 3457393) (lf 112162668904506))) (node (node (node (lf 2214731785) (lf 1032298) (lf 2214731785) (lf 2214731785)) (node (lf 12886466746) (lf 1130488178931875862) (lf 12886466746) (lf 12886466746)) (lf 57731139051561) (lf 954848888949997596)) (node (node (lf 85232590957989897410068490) (lf 1080980466318344264) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 44535120437257) (lf 1130525563401519142) (lf 44535120437257) (lf 44535120437257)) (lf 8523800679) (lf 963862685274521640)) (node (node (lf 8412526040113556504708) (lf 1008922871877861460) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1744981) (lf 1103512765085892696) (lf 1744981) (lf 1744981)) (lf 3227943) (lf 8486367063997741006900)) (node (node (lf 3288719399) (lf 1117019159881777254) (lf 3288719399) (lf 3288719399)) (node (lf 69825364451415) (lf 8191120065332397817882) (lf 69825364451415) (lf 69825364451415)) (lf 3473791) (lf 12885770304)))) (node (node (node (node (lf 872488965) (lf 13691076684) (lf 872488965) (lf 872488965)) (node (lf 132503030833321) (lf 1130514566271811592) (lf 132503030833321) (lf 132503030833321)) (node (lf 15369789603) (lf 7010528450110397169700) (lf 15369789603) (lf 15369789603)) (lf 7527028272577902870556)) (node (node (lf 1220629) (lf 8265096210403906191418) (lf 1220629) (lf 1220629)) (node (lf 14161600707) (lf 1130507970409906202) (lf 14161600707) (lf 14161600707)) (lf 13503584177088541573166) (lf 1116978477548781596)) (node (node (lf 6375612447) (lf 1080990361923141704) (lf 6375612447) (lf 6375612447)) (node (lf 44535388921869) (lf 1130514568956166192) (lf 44535388921869) (lf 44535388921869)) (lf 1720444884563509310) (lf 11543461932)) (node (node (lf 7046766631) (lf 117656200626262) (lf 7046766631) (lf 7046766631)) (node (lf 8191327264458147414166) (lf 7674593206973476683784) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3227975) (lf 9150539922645040398388))) (node (node (node (lf 11074183301) (lf 14362165334) (lf 11074183301) (lf 11074183301)) (node (lf 3557187621) (lf 1130494775330652172) (lf 3557187621) (lf 3557187621)) (node (lf 57731273252903) (lf 8191327250706466537534) (lf 57731273252903) (lf 57731273252903)) (lf 116558702215196)) (node (node (lf 99516339626117) (lf 102263037968442) (lf 99516339626117) (lf 99516339626117)) (node (lf 1026937276964839618) (lf 138002265882656) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1085498367919390896) (lf 116559507521576)) (node (node (lf 15235063971) (lf 112157300310092) (lf 15235063971) (lf 15235063971)) (node (lf 1958097) (lf 1103496271069052996) (lf 1958097) (lf 1958097)) (lf 3178765) (lf 963864884297777196)) (node (node (lf 32438747504683) (lf 125351439925338) (lf 32438747504683) (lf 32438747504683)) (node (lf 123709622509781) (lf 7674755336560062316552) (lf 123709622509781) (lf 123709622509781)) (lf 3391845) (lf 8855446060660679245876))) (node (node (node (lf 81000833945388945089052676) (lf 15033417824) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1414164371814629418) (lf 1130494775867523092) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 57731273498665) (lf 972886378143219782) (lf 57731273498665) (lf 57731273498665)) (lf 954848888547246108)) (node (node (lf 10067542152) (lf 954875276826345544) (lf 10067542152) (lf 10067542152)) (node (lf 44535120453701) (lf 1130525563267301412) (lf 44535120453701) (lf 44535120453701)) (lf 2056371) (lf 92365017120808)) (node (node (lf 125906229436579) (lf 8412679184486756958292) (lf 125906229436579) (lf 125906229436579)) (node (lf 12396716473473078722576) (lf 134703731245130) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 3277079) (lf 125356405981236)) (node (node (lf 1351106279510458380) (lf 1080987063388291168) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 745549) (lf 8191264177221939052564) (lf 745549) (lf 745549)) (lf 3252619) (lf 126456320278586))) (node (node (node (lf 5436088337) (lf 864793387868880954) (lf 5436088337) (lf 5436088337)) (node (lf 4362592305) (lf 1130496975025029142) (lf 4362592305) (lf 4362592305)) (lf 66527500509225) (lf 9150539909450900865052)) (node (node (lf 12483526811) (lf 1026938369496236104) (lf 12483526811) (lf 12483526811)) (node (lf 57730333810761) (lf 1130534359494672422) (lf 57730333810761) (lf 57730333810761)) (lf 16712130775) (lf 1116985074618417192)) (node (node (lf 1324114368224616482) (lf 1026937270387376212) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 119311307415701) (lf 134706147213416) (lf 119311307415701) (lf 119311307415701)) (lf 3309867) (lf 963869282075738164)) (node (node (lf 4228243499) (lf 1103458883646619656) (lf 4228243499) (lf 4228243499)) (node (lf 15101321431) (lf 8191291202118238208026) (lf 15101321431) (lf 15101321431)) (lf 12080021515) (lf 13690830920))))))
set_option maxRecDepth 524288 in
private def p21962 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x355e038805d0096355629d85429aa709740e24d5180ae07126a7ccb3011a045a6a6c33b097516462f785909a9701dc08d812d0192330668385708bf700cc02845478afe16e42a345b5803e008c51a81e9952e07a4112452f8b7214ba2cbca8b0a322a422c9c2eb0ab701bc660804a8203003c0188117020103fe07f85390ab606fe136828a81ff333c0df80fe8a1b17bc2da41bf837e144413e82750996134c12a887510ee213428683c7079a20fc20083f7166915ce54f8ccb150515561e2840c837f1b2c051c0a3045e15540df8ccb0ae62a0c55d811b1636144408180150b262c0c0fa80571a09164e28881d08ae715cc29cc27d0a2214e43f045738512156e2888539111106fe1178555051208bc54e8555153e14440df85550a722a7a2abc511199205ec68e8a9a8aab32ec117c0a3199e08ba29cc87704de1fda117c28b045e087c392422f8fee08bc29c826f10ed14e626984cb0e4a14e40b2850b166e218c43a846d10e514e626584df09a6091c3b1825110ea14341e583cd04c720bc130c3e310b108c6227834908a5028e051822f8a221f820dfc27f1111033627c83f50a3d028e667822f153e32cc1178a9f19962a0c0e98179160606fc1188ae9199215ec2dc856110ee028c2c985970bf6020c06480cd025213e428f423184622c6c14487f7050a2aea118c4cb09be136c28981b115a2091c218876302aa218a051c0a3045f09b443b826f01ff0a2c3fb40a384c2098c118822f037e03fc6678a9f142a14e45228ccb15062aec08d8cab14ca03242ad855f0bd617342aa8579014633240158ae903662b4229cc1d903ae2b440db8b1a81ff333c54f8abb00ee352402485370a7217ac2f685730aae332457480a3148a07640eb8ad103622c6a051c51119562994051810501fd32ae2888caa9a93144400f8021148a2994655c08d021e04022f8c5f30be232aa6a3ca9b09062a926a2c19915e1350e0cc8a989917322c5024a5b811a32ca517cd4314b628bc0838a3494b704340848a5a9a87297454a810b1471086625284a70431350655f811b150d34de55a811902362a6c6658a7e9a5f34dc6978a409a7f2c2c1a08b089a7b04dc22081829a77177c2bb4d39819229fa69bc1db03ae2b3269ac5710a77177c29d4cef833633ba699c48315e103460378d0101a134c603e8079140d34be0ea8a3c9a5b21dc439849b10d534ae5788441168d330e2f68540842f330c10b4d29888210f45a94d2795322a9422083411545349664085bc9a472d2c1a38b668bb7131c2ed85bc99ff337c3134cfb99fe15da588c49913951a462a485eb0a7d18c601e806a8c4f00c403345a58c4e18c40aa86908b47144445d8499116d166e01880330229154e17380db1621148e00f8531009a05f429b800b0a46166c16845338b4a01bc29985528a6315cc2bd85230a6214dc2d18cfa8b17162c0fd851119f22a6c5848b0d142212b44e488b901de14ae03785490a9a148c29585370b3e33ee67d804c9a4301bc168854d0bbe167a68fc1e70399347609881d09a3704dc0be4d1980fe2ae268bc295071e0b5268ac01503a1344e00f80489a23136c269844e9a1f2c7c1a08b1c9a1b0d045a74d0b8092000406445878102161a10cc21900dd16162f685849a1333f40374d078bbe1572682c07d050a3312681c285158934062ae8cff8bbe153267ec54f192203222c3c06f095a08662a882190a62161a67dc00505a133e602a80571535162e04080791445095e12082570192162c2f5855a9983330429b45698b9a15a267bc51119eb05040e84c95992a0852679c21d00a133c60c7818699df00840244ced8366014265dc511197533ae0f98ce982760742673c5eb0b35149e07985650a4e152c0374ce58a2209dc13e8ce3825a01bc670ccc10ad9337e06b811099bb00c40284cdb8a2203fa66cc17b19af157c2e6857899ab0324024855b0bd614da2edc5f30bb5334e03f8b6c8b9317bc2e44cd180fe04b2667c51104f533362bd806f0a621542665c511198d05e628881cc82e705cc0088178999304dc0bd4cc78126040a662c215198701bc2c18cc18bd6152265fc105020e042453a8a590072019a65ecb5706822d8a2ebc139030d14d629a85d699770a3c13b4cb989e21474641cc830a1132de01b8050996b05a460a4cb38a22040a658c51104ed05160a1814509cd32be1e58c9e995b13b428b4cab89e2147a2c4c5ef0b1104f609e801a995313fc27483c70a19329e05a84e904660922652c0b70221328e276836f078602dc1c14ca189da08cc05e8248993f13a42864c9d89d213f4285459989b6133428b4521891a0adc19742af855e00342cc85eb0a41326e28d84b10be217cc2e84c9984d6325e09d81ca982b13bc1234c11992e30441748c14992f0bfc1768c0e9773325c5e182e91771325e6498bc505da2eda64ac5730bd6160a135c51104d5324e17f82e7177532462e6855e827f08cc123413d827a04fc2734c8f869612ea646c4d509c20e82063c01705360a74063824509cd143e274850e874b06dc028439f874a135c1cf4c8b943e0f5c5124c8982de057c00d4c878bc616fe2f785be990b124428b4c838bc232062f985f098ff0dc41b9801a98fb083c25b4c7b8282063263ccc7910060ef441c4c7987660ed44034c7798ee095436283b30d8131de3f683b30fe1) (ReplayFast.packedGroup 6 0x71c03d8ddf1bcf0cf41a38b4a9bbf0f4c1a18dde9b9f2d645b684831b9d379655a8d611471378e5288d611619378658c8d6114b1377e0e3807b00e201e41e98511067a37145ac8b2114a23584586825d0906224c03d82f116d5373e16484db09a614446e78af4838f0f4c1a181c69bbb0bdc1ac4db98506222251ec3670985071e1e981c71b7123060918055118122fe1a3834b16ad071e51e81ff038e0f541e9833d16b20bac02a812300de15342ef859f0a9217ac29b8da7117e36fa0e4c40306bd071e1e981c91bba28f40ff8055024601bc2a685df0b3e152c2f6857d0aca15242f585ab0a6e09741e98d8b1b8a0bac6e08d7108720c64186831f003a071c0e9834b00d629620e4c3d3039237761a58b62839328f40ff8055024601bc2a685df0b3e152c2f6857d0aca15242f585ab04ba0f4c6c58dc51ae20c340e4813706962bfa6e2c33d06962db26b8c2eb059e35c41ac4a3d87a60d0c6e2820702460f4c02a806f0a9a177c2cf8a3d19ee2c2c6ea8ddb99ee0cf45868dc108762c5a51ecdc5040e048c1e98dd701d628f46dcc3d5068e2d1a51ec20700aa048c037854d0bbe15dc2a485eb0a6e0b241858af11a562c7c0cd817d00060122185c05500de0c2c57381a38a9217ac29b851103a204ec565802303460122185c06f0a9a177c2cf85110882370419e81d1164204c46dc40eb80aa01bc1e9851103c635840e681d103a604c40758347168e152c2f685250a9217ac29f805515ae292c011830a81d70154037854b0bda14942a485eb0a7e28f40118dd915e228fc14a80ea9bb311040ca8ccc947b152c2f685250a9217ac29f805515b228f414a801f01d703ac02e4dd7840e0154091806f0a9a177c2cf8b0b15ca374c6eac3471611374e2208dc1067a2c326e2c3d306962c6467b8aff04da35f4091805500de15242f585371b862ca40cd8d1f068e2d5a68fcd1f05d60cf45b64d1f8a22013400f802314b2347c5714dc38a9217ac29b8b1919ee2bfc6b98d6e8a7b066c29e4db383f2080c5734dab8a222bbc5848b1d03a2066c098817c9b530cfc6d948c1811203421e9cdc507a6370c6d48895199e2cd244ac8c100aa048c12e8894918301ec6d548bd8a2614441a784ad097e230424e88bc912b0d046e98b7d169e080403785490bd615342ef859f0a9617b42be85ab06722d9c44a8dbf08762dea44ac2010522002c18b81c90632225424c835a9b530f4c6e18055162636a46678b35024637526d4cda91b85374e1a08dd3169d37561a08b4f1b62374e19c82eb16cd374657b8b7d09b6134c2888b4f1b9f115c6e5c441116d0c2e6e4805d061603ae075800c893f372c256849f1b9b0bac6c884971b9936461758d909b9b0d7c1ad83f106320b3c14883169247125c4914d919b7e0b4c14883f11b220c5a6e5c2eb07ee0fcc167835905220c6418b4b39999e2ce2012caff16ae2ca45a2819b004a0b9402648958a2222526d4c07900e201ec6d48339164235845284dc9803e018245dc5510b72173c5b1820104ba146419d8b4716c622ec25384a1117f10ec5b048bb8a2222fc26d84d31182125c22688ba9b8f2d8c26d84d30a22115c69588ba916b2d64288840f157e101c45a4dc5868a370a6c4c0791b11370e1e983d516b9370614a8dbf85d60b426dec1d30c6136c62888cf703a22bdc09d82031b622b7a29dc53b00dd36ee2d5835a9b73066c6664db783ae1cb26dacdb306922d1a6d9c51116162d6467b807b03a20bac578813b04062b646d8c06f032a008c29dc54d0a7601326d7cb7d071e2a426d6c4dd09a60b241d38b0314fe2c4c58c838f0a32267a6d5c33916cd229628888a49b532c4c58683d706722c2a6d3c005009532fe5648b39197e09740e980f7000e07126d2ca8b07ae2a1a6d1cb7d07ae32f2294c5df0a5136766b38d9c9b432cb459a834107ae2cba6cfcd3f07ae2c4a6cecb0304022ce26cdc38f0195165e67c85111b3622cc07b80890b2d366e6b1825d14fe2c4c28c838f07f9366655a810714c1365e175804a9b230c641ac418b809a10e40c7818a803b004400e8d909b2b03fc6a38aae9b27293452c83d7062b120c18a4d6783fe359a6c8c04d031e06226c7c1ff156916be29d85ae9b1b120c1ea88ac9b1707fc12e8009001603dc18781c8914b0e3c28c88a49b1306b4178852a9b0f0e3c0684d858a9201ba396c28304ba1cb26c1cd6b03f22c0a6c0c06f042e15242f585831a162c0c0ea8ad09aff33e454d8137199935f66be8205040e2ba26becaff04062ce2686cd0d16b935ee14188da9af32c0c585851907ae272a6bbc48311593336666817c8bbb06740be44c78bde17742634d75826e09740e981c49ae70654011804884e709741394d718716100c2004d6f9632078c57141e983d22a726b6c0250095184626984dd00ae016455a8b0b1a7e0d0419c838f074e103c58684070c2135ae0ff81f5163535a62418b5c9acf081c58c4d0b8506086a66ac40706bd14f629e85b90af605ec003800319a914f629e85611a1533ee67d81809acb1444429826f0fb533860378ce1025d14e629c88888aff16e42bf4ce98a222b3c6748b009ac7358c55741e38276078a6b1c25d1631358628881e50399357e348806e9abb021c0428a99199629f26adcb0104ba2c6a0f1c51103c6073a69acd350259356626d84d30461)) (q (ReplayFast.packedGroup 6 0xcec19f8b2f165a35f459c8295088201bc2a685df0b3e0b441788b3685ab001416a80eb09b6134c288833d068e0d2c1a18dc51bce2bd45ac84570882271c45589cb090609bc24c8dd711ae272411081cc917b32fc07a42d58246001407580550a220b546be806f0a9217ac29b88bd151e0cec5b38af516da1464459825d161a078c6b98adc917b048c02a806f0a9e17342db80eb09b6134c1648457117a2bdc57f8519167a272c165890c917b048c02a806f0a9a177c2bb80eb0a2222f422088ab1396097428c8b131a3a060a45ec12300aa01bc2a585ed0b5215f42b280eb16fa2db46e183391176097445ccd8b0b3b03d4295c3ed06210b56091800501d601541a2833f06922d645b38af516960a54101806f0a9615342f685df0aca167c0058d1705aa2a24189c38b0b59002e21f8b6a800b0014574800b01d601541a3834b06862cb459c8b2f08820a546e085dd0b3a17b42d440058246002c0758055068e0d2c1a18d7d00de15242a5854d0bd617b42ef85ab0b52167c0028aef15e22bfc14a88b91ae1001602a812300de152c2f685a90afa15242f5853f06860d1c07585110a560bac45f8b4712460c4c1888483000a28fa295c055024601bc2a585ed0b5215f42b285490bd614dc1a58347068603ac2958b47124622f4188452b80aa048c037854b0bda15942a485eb0a6e03ac295825d01ee0004025452b80aa048c037854d0bbe167c6e18dd70882078c2958dc1032a2b62169c06f0a9217ac29b804d00063332005c2d301d601540058b35165a04941a08349165e35f459c806f0a92152c2f585ed0a7e16a42ee800511822c0c53ec483063a0c4a460c5111ac2073452281d3063e01822eec31506222c0c18f8d611489002e16980eb00aa14440918a7d1afa01bc2a5854f0bda17342d485b7151e0d046728ad7168a002c2ee825d062a22cc28c8b5c8bbb0d3c28985dd0a320fec1a88311128a34fc6b083328bbb2d7458983111ac20c7c52a400b85a603ac53e8055024635f40378b45151e152c2f685650a9e17342db8ce515ae0c042a685df0aee0a4400588c107160b7421c85dc9183048c4608b3d15162dc41cb85ac968b152c2f6857d0aca048c02a8cbd1b86362c5a24ce582462bdc57f851907f6101c5594ad78682152c2f685a901d62b5c5a28ce50a322432672c12301d601546724b458a9617b42d48565024603ac02a8cbd1b860c4412e831906360c7c07a8b4514b2041401e806899cb36c45ae831516252cf628c83fc95af15242f58537000a06740264a8f81d6136c2698511169e2bbc5ab84570a3222cc4e889cb04ba125c58489d503c6073410f8ad7032a1c0253ec12300aa14441a28349168e2bbc101806f0a92152c2f585ed0a7e15942be85a912460c440028d8b147f2c246b081cd1496074c03049238406015418c831b063e2cf45258d61007a2c246ba806a917b048c02a80051b160134584819503c62b5a45cc315063e226e5728d61147d225e12e88908b2f14644e542d385d60b24075805509b6134c2cb8b3515d2049444b8b391afa115c220806f1396271c2a4854d093217ac2ef85ab0b3e0d7c1fa82d2912f03ac02a8345165e0a5444b8dc1087e2cda44bc59d0b3e17b42ef85a90a9a0c44037831f03fa168e5228d611605165e17580550246225c6be806f0a9617b42b285a30716165c07585ac8b2f0154091806f0a9e17342db854b0bda159407580e90a22165c6d78db103c607441c78a7b0262376453e45a38a9a177c2cf85490bd614dc17585a29133152c2a685ed0bbe15942cf83d3059d225e1a28123069e03ac02a8513081e225c03781ff040636a457b8ae5156635842038333147e0c7c49d4897868a0bac075854b0a9a17b42ef85650b3e0f4c1678dbf071616b4449c893087e2bdc1c78a7c91272dec1c78a8e8b5b035409180550a220054041808b03a203dc079825d1b310f4e09180eb00aa002414a80f704ba36a2075c3d301d601dc03d833d1581168e0258005059d162e288811904f62aea0e3c3c5082503ae28881c707a60d1c075827b165903ae28881c707a60cf4075827b166107262a685df0b3e15242f585ab05d60a546e082cf08820e2c5738401095a0722075c1c707a60d0c288858b0b5a071c1e9834b167203ac17585a28b5b0f4c1a181c70a22162c02a81c707a60d2c59c80eb040203bc037854d0bbe167c2a485eb0b560bac14a8dc1059e0e2c200840306be126c49145a38a22120c449458b84f62cba075c1c701d6162c67b8cbb1605162e1e9834b067a144c07584bf05d6071c59c8343068e03a426d84d30a22115c13b81cd03a60c2c0778541088222f457345418a22168c45c430b8a8201541858b1f15e2066c25682168a8307ec1028ae684ef01145808ae5033611042c540eb838e14440758cf704f62c0a075c1c707a60d2c59c8343068e0cf402a84db09a6115c2a082770b5a03ac6b08ae5040a374c69b853281d703ac08c8a388b5b144c02d831f066616b213bc511161634ac59781cd0b4609dc11088b88b5b144444c889b093a225a2a0c1c707a60d2c59c805501de03b42d6854101d635845818ae5040a339455a40eb838e0f4c1a58b39068629040758a3e8b5b071c1e9834b16720d0c5858af101d708140754541803e0a5418f805f0a8615042ef85ed0b3e16b46b841c787a6) (q (ReplayFast.packedGroup 6 0x226467b8d8306960d141a48a3f168e2cb4584806f0a9617b42b2857d0b52362c18ec31d0621226600e8897000a03ac02a834b069228fc5778b2d0406066c03785490a9a17ac2ef85830aee226421c84a5094e359410d489995de346c6d54897800a0d2458e45ad9622271a2c5c4ad04ed150616484d309b6115c58d8ae716522c94169c5190882272a0c5c0eb0a22224200ec34f000a03ac289818b19ee007465d84bf07a60b4c0918a3f16722c0c1a184ad06bf2cbc24189cc85a703ac002818b19ee007465d834f0a2612fc1e98d9d05d6015403785490a9615342f585ed0bbe14dc2d585650afa167c16983fb04ba2ce4256835f07ca0d6a1fdc0eb00aa144407b88af0002001c026820d03890f4e2888d5b165222b4459830b893222ba169c34f0a2612fc5818b01163212b44ea89cd0a3212745898dc106862c2a00ec51106960fec288827b00390726592838f150100761a2834b03160bac00280eb00aa07246b5806f0a92152c1e985eb0bda10e429b85ab0aca129400e84a706be0d6c18c82d316ba2cd418f825d14aa03d4082806885a715342ef859f05d603ac56b8b2f052a162c16741c9868a0d2c0c58cf705d60014075805516062c4c58081f90b59062e164834f000a03ac26d84d30a26062c25f84570392048c59c8277095a333c58d427793aa273424e89c88393001465d800503160c2c13b81bd00aa01bc16484d309b6115c1a78513097e0bac075889711320b4c57b8ae915fe0d0c12e81c91a56150244cc2c909a6136c22b851115ce356c59484411155225e0de8005061603ac29d82d315d22d1457f42d380aa01bc2a585ed0aca15242f5853701d603a40cd82d3009a11040008b391ac603da29dcb1b168a2ca2185cccf1af909de28980050a2203a41a782eb031609dc0e681d1027607cc0e980190592015403785490bd614dc2d5853b112e0d341858aff0336347a44bc2eb05920c5c18c832906b612b401242778592134c26d84570a2612fc13b8b188a772b9c6748b29026637620c5c5110696062c1fdc27b147d062e288827b06960bac07580550a22062c59a8db1112d062e1a282eb000a015428883fb0316074409d889915d22c6c56881f70336008c29d489985d6001407580551b6616b6037854907a622642f584390b561294253835f0b170fd448643fb868a0bac00280551ad601bc2a483d30bd610e42d584a5094e0d7c1ad8ad706322ba45978b1b063e0c6c0cd8217148a36f4595418b868a0014075805516022c0c0fc806f0a9622642f6838b071e15942d68a7e800b162c288827b07f6062c0028cf701d622ee6f388bb11ae2a3c5b88b4516792dc6598833b16592d16288825d0a3222ca547c8bb16da0cec5ab48d7961a0cec58448bb867e0d245a543fb8a2209ec0c5800519ee01541fd859d1b3a01bc45d88d7166122ee2a585ed0b52062c2ce800519ee03ac02a8a8f112a0cf41a18dc5062a2d622cec34b067e2d9a1fdc18b000a33dc07580550b3a3674037854b0bda16a41fd8b030a572cc459c8339062a2cba1fdc05500de152c2f685a90aca062c075851107f6097445980f701ea14640048b6d067214ac45d43fb8a9e17342db854b0bda16a40c5800519ee03ac02a8dc3161a146419c83fb16160a541f283108b3b01541a2833f16b22cc4586829503fe0974037854b0bda15942d4859c967b14445a78b1316fa0d0412e8d7716b92256075805516fa2c4c44a831516b9225e44b8b128317144413d818a94fb33040974315852a0c524ccc9d1136a0fd44cc48b98a2222cc45383f51141062e0c588b9024628fc1a38b2c9173062c0028cf711723674075805500de152c2f685a9167a2c0c5968b39068229f45974b3d800a33dc45c8d9d00aa01bc2a785cd0b6e062c1a780eb0a2614445a285dd1182097445688b3093212ec45748c19baa2c4a2eeccf70a22146445983fb04ba101c55a418b8316162e091858a8317001467b88b91b3a03ac02a806f1182152c2f685a903162cd459c8343165e0a542ee418b800a33dc45c8d9d00aa01bc2a685df0b3e152c2f685650a9217ac29b88c105d603ac547825d01ee0024000818b1b7d2a3e67b8b13068615342ef859f19ee370c6ed8b0a918322e402a88c116722a3c21d8b36951f01bc2a685df0b3e15242f5853705d6369c6df48c180aa01bc17580eb0a22225c2a785cd0b6e03ac6e18519080b10141fd48b9800a33dc075805506960d141a48a3f11822cb45848b4704ba07fc037854b0bda15942be85a9117128fe0918125166923061a5800519ee015451f806f1182015451f806f0696001467b80eb1246070e1a78407081e070a51fc2eb068a0d2c0028cf701d601542a4854b07a617ac2f684390a6e16ac2b284a5003a129c1ad835f147e2cd45898b7b04ba06bc07b8001009928fe18c834507a610e4252854d0bbe167c17580eb151e2b5c5978b37052a0c7c0d782cf148a0fd451f4ad781d6144444c825d07ea22ca547c319068a0f4c21c84a505d60d3c0758055160636d458b8899063e06bc1fa8a41147f1c0410f806a9247363c55d48c1966a07fc58941c38a22229c4dd89b5038609c458143d38a9a177c2cf854b0bda15946e08dbf07a62cba002c51104f6001216accfb00dd001600282d51662230446bc33d16692306092800505aa2cc457480550672) (ReplayFast.packedGroup 6 0xb3e002834b02560d1419f818b0a220b3c578830b154a2d7410180570a650b3e002834b025614441e98ccb020600540e882cf03fe15061018ae4859f0a5402c82eb067e062c023806f0a9a177c2cf8893059d0f4e002834b02560cfc0c58a990406011c0d1c43f1559002e19f818b00162cc40028573153e352407f834506960d245978b350a822cb2005c33f031600141a5812b06920d141e981ff00ae0cfc288806f0a9215342f585df0a6e1574005889503462a9c2ce8ccb020616b45444895800a14445518103002a023453488918042177667880488347001428881a3154a2d746658103150e16b60418d9a80170f4c02b81ff000a0d2c095806f0a9617b42928349068a0cfc2d6858b15ea002c5ac45ad80ae001407f851115462bbc5a38103026e0c3c041808d001a0084534458b800a0d2c09583450a22068c5528b5d0a67332c0818a870106361a1e9c33f0a660f4c67b8b0d000a2a6c6658a7f0a22040c0468a61004203fc1a2834b06920c2c589852b0a830c3c29dc2eb071e012c1678ce70a6d06ae0028511153e06ac58143d38a6600141a2834b06920f4c295830b0256080c005453380e201ec6f1400b80b20014037854d0bbe167c0d18aa70b3a002c6658d17151114ae0028511154606ac58443d3800a144454c81ab15c90c2e0028511154a2c2c0d5cd150205068e00280ff061a03aa095c12702562a2c6658aaa81d70164175804700de10e42a484a50bd6129c6dd404780b214cc6e04005999e001403c807715720c2c075800500f201c403d81a30356136c2698339008e2ce4597833b16e2120c59b844d0876271a023c0eb000a01e4038807b034606ac19c830b0a220974456833d008e2d146b4404781d6001403c807100f6068c0d583d30a220cec26584db09a6144c02386d7036210c45c0844d0a1622a4455845b11610f4e18580eb000a01e4038807b034606ac1e98b3906722cbc241833b07f72ba459c84db09a6115c5968441138d0f4e075830b04ba0d7e28887da8617001403c80771572001403880771bc906ae2888b2116622db46f1825d168a22b45b3848306862d620d1c33f000a062e03d80771581011e00280eb0a22011c44840258506220a00ec28d001335943f74005800a32ec00e80eb004a33dc45d81ab034600741e98055031600140128cf71b0601bc2a585ed0b5203ac29581ab034600741e98055031600140128cf71b0601bc2a585ed0b5215f42b280eb04ba03dc07a8009000e021c08281c503a6075c0ea830b0a2203ac12e88b300aa0cf419c88951b2614640338a75007e2b8a185c511116622b428984bf06162db20d5c1a307a601540c58005004a33dc6c1806f0a9217ac2c180eb16322c0c6c1828904fe06ac46c88db0932086a0d1c01d07a601540c58005004a33dc6c1806f0a9617b42be856503460d7c19f8b3086bf0074075805504ba03dc07a8007010e04140e281d303ae075419f8a6d14a22b7401f8066834733dc19f8b0c804b00940d180eb003a06f445d43119a662bfa0d1c025003a2dc4012801d03462bbc19d8af483470f4c1af8d7d034600941af818b000a03ac58c8d3f0612375c59e8519051a35ec55a41a383161444188402587a601541af8d7d00de15342ef85770a9617b42be85650a9217ac29b818b0592068c012825d15d22ce40cd84411a35009626984db08ae001407580550a2222b445980f701ea22ac0038087020a12740e28a75004a074c0eb804100ce29620d1c4d306be136c16484571afa0f4c0c580eb00aa14440d18ae916062ce40cd8441138e33344e581310932085e0e781d3042d068e1af83d300aa35f4037818b07f6068c57243fb81d6001400e835f07f6134c26d82c908ae0f4c02a8d7d00de152c2f685a90316144419e83390a760c4618881cc8a772c6444a84411af10fee26984db0592115c2898af5097e2db422085ad13910f4e091811915750d7e1af833f000a00740758511166209741448d6511050d7e19f818b003a144457a8b0d1662080c0e681230623074c56b418b8316001465d418b803a0014590818b06762c720c5c0051636048c02a818b1652081c037854b0bda16a400e8b2101d60c4467b8b010a760cf444a431196420cf42a0418b800a007419f8b20803b001465d83d3069e00142898897097e0074075818b19ee36741af812306210d7e59c8b2d160612b41a0835e86230154037854f0b9a16dc2a585ed0b5215f42b285490bd614dc67b834f000a144c44b84bf003a03ac07485110b160d1c59e85dd197a2c646b18d8b06220fea2c5c51116ae2c24256825d115d062e1e9834f000a144c44b84bf003a03ac2c58347147e03ac00e8897069e001428984bf07a6162c1a08d7d00aa14440c58b3915d22cbc256819b139a085c24181d316230734581418b81d6007444b834f000a144c25f858b068e14440c581cd03a62b5c57f889915ed2b5e02a80eb03363594662418b80aa01bc2a585ed0b5215f42b2834f000a144c44b84bf003a03ac0748511167a226465e8b191ac6362c0c58311915e0d4c1884899895a14644ea458b89b6134c5ab84570b150f4e1a780050a26225c25f801d01d62c6c58e8b2907a6001467b8ae7037a081c09180eb00aa14441a381d119d22c9409881950a3233344e8849713a9225e288827b003a00140758055112e)))) (q (q (ReplayFast.packedGroup 6 0x1bc00280ff19ee15242f585370096120c4488a60809715242f5853714ea008402481ad1701011e0238023001635f40258ccb0432008c6be800b008e0f4c025c005155e065454e8aa515462a6402c804b068e04aa025c19b00f2001407f851100de15342ef857705aa05ec24b8131042d011e011800b000a03fc0238cf7032a332c0c58523080a06542888103011a359c29580eb161629ac02b802100de15242f58537040e012a075cd6700b201bc2a485eb0ada14dc00280ff0a22040c0468cdb020a0cf4075848315920a0c096452b832a144408180831996001407f852b00b201bc2a685df0aba0d6429884831b5e032a298cd9b16250d661ac8a908a572c2c5438b5d00ae361a291cb1f1602120c59440478046002c6be80471996086400580231afa011c1e9c5110206020c00a8ccb031614440e883d2808f00145578aa51532011c2208059000a2a740cd807905a91286002851103a204c4666817d025614c4103c2eb040d0c4629e8a848433049c08e8a78831701dc03c8ab8808f047454a402380160014288833f06960d240c5812b0046040c00a808d03a20c2c0238b1d168e29a402c802100de15242f5853719de01246788aee808f002c2888023020600540e8830b011a00141a5812b067e011c0c6843904310c2e6b58d83160108661888b6b161a2c8402b8d8881d7062c5308b0d0042365a023c5110016008c081801503a202340418ccb000a0d2c095833f031636cc185805700de15242f58537008e062c57a8a6d19de2c82023c00b1b6600141a5812b067e062c2888023020600540e88ccb01060c2c02b858b0039008e002834b02560cfc0c58349153a2a945538aa303f20164075804706320c6c18f8439154228d401e806b03a609fc10c400b800a03fc0058023153e15cc59c8d490942015c1008483165e0d0459683390686062c5988b3505d604a42ad44a1804606aa0cac0051b29008e00280ff0046065467b84a1151e235c2418523168e0cec5ac44a1801633dc2508511020600540c684db09a60b2422644a1800a03fc5538aaf0672351a0cac0050046081c095800b01fe14446be8195151e0b3c6658103002a020c0e888d709061284291c34106722d2a250c3d303160cec5a342cf954e0cec5514207800a03fc288833d1b8a0d0c5538b590206120c00a81d116190656269800b09b60b2422b8023000a13740ca833916da2a9c57a8b670882332c28c8a89074e0e3c4d64195800a04ac0058d7d01fe14440ca8ccb0206005404181d107a601dc1038ac909062afa103c4d309b60b2422b8b1304e2081a0cac00501fe14445578a99154a351c02c81e31ac2074454b8a35026201c46ec40238016001426d84d30a220654291812b059e33dc6b3802302060054046818d09420d0422644a1887233dc6b38005025601ec07f852b00ae01bc2a485510bd616e429b85cf0a66120c6868b610a3212a4250453380f629d45c080210606012a295c513069e12ec58c8b13162e14642548303124d0b3e00281950a4604ac0058d7d059d148e00280ff117e0d1c1a1852b09062d1a167c07b0a22008c6658103002a020c0e883d306120d0469f82cf15090f4e00280ff0616015c037854d0bbe15741e9848301922a1a185c30b00b201bc6808d38804701ec00280ff0a222a8c55783411a8e2a940f18d61039a016454b8a3503a601bc011831f0d220182188c2eb00f6011c1858a6b00ae00842ad419589a6002c0ca804d0a22040c00a84db059211340c6404d8a22040c00a81d10106332c00280ff009a0d0c1888405824e2a445438359890629fa188cd6700f6001407f835904e2015c037854d0bbe1574188844107a70324548435980f6011c18582cf150d013666584d30592136c22b8511020600540e88d670106005c175807b069e001407f84dd02560d341d3831706320f4c0268dad00ae01bc2a485eb0b560d6c1ac8407080a125c564440593960fd44cb43d3800a04ac6b38b1315160b3e02b8d08809b359c175807b000a03fc026827100ae01bc2a4854d0bd6177c2d5859f06b237341f880d1152109c658c844115c9013616484d309b6115c6b3807b040e015c0264207963207a628c8870832b01ec00280ff155e081c0ca8cf719f2351c1a1812b155601bc28c85490a9a153c2f585df0b9a16ac2cf85b71b9a10120cac005155e081c17582c900f603fc26d84d308ae2a6422081951a8e0d0c55581a90b2d065600281e31ac22a5c51a81950a4506a60028aaf1532110416484d309b6115c103807b069e04ac1a68aab0a321864026c06f0a9215342f585df0b56167c6c8400b867e062c0058b31000a15cc54f8d49068a0d2c1a48b2f166a2cb414a853a8017002c19f818b000a134c28884dd068a0d2c1a4812b03520134553859d16b2332c081805915120e9c041838f133e228413880d0835300141a5812b06920cfc0c585110a562a8c02b81ff1996040c0378a85010633f2026c005069604ac1a2833f03161444026830b154a2d7402b81ff0a6501361678cf7000a0d2c095833f031614440268ccb02060054041818d0872370402385a103fe17345898a7f0abe366a026c059059e33dc1758005069604ac19f818b04122a6c0ff80eb008e01bc18c831b063e10e42a48aa1146a12942f5803d00d614dc10f8221155a16d40f481a90099) (q (ReplayFast.packedGroup 6 0xd240258aab15462a945028aa7146a04a418f8a77074e0e3c40b404b80160d241a585131ac20cfc199851103a206f400284d309ba012c50a8b2f1662168c59a8b2d02520c7c1eb8a83074e0e3c49a404b80aa012c19f800b0a2207340e981d11ac2078c1a580ef0252062c5788a87168e2d645268b5d040602241c7807501a1062e1a580551ac20cfc28881d1026200440e681d303c6062c044819507ae33cc004419596ce2d3c56f8a5500c30a54014831f00ea018400685290a85062e28983331b4a2a24518812b863e2062077c00501de287a094c01509a6137409480d481df00145068a23141628041018029063e01d4026cd5f00c1002e26d84d30a22002c0258d95024628fc5978ae916062ce41a3848308ae2cb41fd844101de22da025c04b153e0d2c095404b869628fa005c00b1b2a012c026818b165e2ce424181948347001450a82c91b42014401980310b3628bc3424195859221341a38da08317144412e818b16c61f9428c834716b9062e164825d0a221f6c3f083d7090622fc5be404d8096002c26984db08ae01345978ae9165a2ce4220848310d50136269800b09b6115c0258d950a220974026804b0016365412e84d309b6115c28887e10fbe120c57f818b16ad012e0058d9516062c2c58c804b05920d1c0ca419b959a04cc0bd41959626367c28c88528097136c2698b0908ae09c41ea884a8017002c0258aa5069229dc26984dd06962a8c1d38aab071e0f4441b404b8016066c1a484d3004633e426e834b074e06545978b2d166a012c541419586960cfc12e835f1b4a068c0448b4716ba06546c341a387ae3694562859d011201fc684419b96160d2453f84d309ba0d2c58483a71626012e1c783d7106d002e005804b1b2901365788b4716c611043ef404b809a002c0118cf903360d1c19e804b15e22d1c0ca8b6300de15342ef85771a79012e269800b09b633e4026804b03360d1c22b833d07de008c28881a315d22cb459c844109060fec45b80ed19be1a620d1c51104ba068c1ea88ad09062b2403f806f0a9617b42b2857d1179068e6e78d228337066c164833b03462cbc5ae8b6304ba146445a41a3881e068c59a83d51679068e1eb88bb03462aec59c8407090626d20d1c51104ba2d1445384071591066e1a6834f03362cbc5ae8b6304ba14646e3419b83362cd45be825d090637420cdc4d309b6115c1eb88bb03360fec2418b388337144412e8b4511562bfc0c5c43f1701012e00284db09a614445068a15143e28b412e8483115a322c1a384571b96286a005c33f0046002c553804b1529002e19f804d00460d2c1a4800b01d606540c58ac500fe16720cacb5900fe2afa0c5c25d00f2103c26984dd07ae22e4094c0db073903ae598807f157501e60028a0700fe288a026c04d153633e455a8b0b1632008c26d84d300f201bc03f8b0d11ae0cf419d82711626115c6bc407996320014508854d0bbe167c03c8b1311820cf414a8271161a154c16840798a9e17342db854b0bda1594581851907ae0c4c1fe404d867e2c340118ab5009701fc0054023804607fc0fe8ae880471504581400b86960cfc67c806f00160a2c011404785d23352011c34900de15342ef857700462a6455181370346060a011c06f0a9a177c2bb854b0bda15f42b2834b0046063c6648ae915e22bdc1eb800880470d241a5822503a6008c12e8ae9165a2cdc09b843f0305008e0e28007026e03dc57883d715ed00866ac84a48017153c2e685b70a9617b42b28b0316162a6c5868b13156a0f5c203831307f1001666780050a22002c0108a9f163615cc66581030316005400b808300462cbc1a08317165a0d1419c8343063206ac0e88d9d16722cd402b8129033601ba011c005004215cc54f851102060054005818b1a9201640118ae919ee0c2c02380ea8047001401085730046011e08d8aba8047002c0108b1b000a2a7c2888103011a29940c58cef0a6e17ac2a481f700b201ba010c00b000a008c0238cf706160d14010811d0432332c54a402186820c2400284d30a26144426e8021197a343c5518d3f00f2332c0818057002e0c5c19c8343063201bc5a584bf1a1a0e9c2a484ad113214642f589af0b560fc41ae40218682134c28884dd009a012c66d81030316005c041808d062e0ce41a18319074e0654010819b00de015c53f86111625066e2a4854d0bd6177c2d5855d03362a246cd8b6683370bac256835a80432c6453a8b6d00ae00842c94195820a001407f8b25150207245318b0116522c8428c88a50042015c17581c11aae1d140328a4280970014025404d800a332c025ca9d19f201e403785490a9a15442f585df0b7216ac2cf85cf000a2abc54e80790a260ce41a18aa7097e2aac24f8898808f008c0028047068604aa023c00b1b66008c1a08309000a011c6878aa315de01e46658310808f002c01183450682134c26e80471996013419c834315122db45b383a70a320e3c42240479b660d141848005155e2a7454c8d2700f2066c6bf8005155e0c246938a990682134c26d845706720d0c2508aa70352184a011c00501fe008c0238cf7032a332c2028023008e33dc0ca85110206023400a800b0316359c0258a6b1616008402b80eb80de15242f585370bb9012e011804719ee06542888103011a0054005818b000a03fc2918d6700b2) (ReplayFast.packedGroup 6 0x33740c5404b803a0cf40258005143e002c0d181c2839b334c564404b803a0cf400581a30096070e28984bb036a0a2c115404b99ee00142888a2d009628420d1c34b003903be0da80898256061a023c005142201e45118a1b145207fc14a82e91a4100760058cf719f2001451f801d142a2cbc5818abb166a06d41eb80471672367424181a3165a0c542d485ed0a9601bc0398cdd1489011e59a8005142a2aec67b833f06922cc40758b2d0386101c037854f0b9a16dc1fc838f071a2a0c06d8b32803b002c67b8511003a2afc5ae8b0b04ba011c5b1851905160a044474047800a287c5ae8abf09a6144426e833f0692103c5ac88b5080e229c1fb88a3073a036c1d3401d801633dc00e828b008e2b14589825d05020222023c3d7008e09745a2808905022b22023cb19156a146414088da803b28fc0058cf719f2132c2698511067e00741a480ef036a0a2c112822b03a6129c28580f7008e01fc55a8ac504ba0f5c458888304aa1b5a07bc51115822d9c58683d704ba0a04441404780de15342ef859f0a9617b42be85650a9217ac2d584cb09a6142c2888047158a2c4c5bd8b4f04ba362c1748281111a0b4423486d2808f0f5c07b8ab51612011c58b40f784ba354c00380f681df07fc4918b13161a0f5c0e140d18a222b3456f8ab104ba0f5c068401d800a284412e80ee8017002c00e8a9d152a01f454f811d15322a9402c8db300de15342ef85771a86155a00ec01d15d2002c58d81f7165e015455d811900fa073459c806f0a9217ac2c181e3050a066410d84ad067a2cc20f1cb2f166a0f5c59c8b1b09b6134c28984bd089e2cdc2558276839b2c6c55d807d02320a3457481f7050a06640e6834b1669073602a851107ae331444188d903a60704588406180c209bc41141298a220974094419190da127469640ed8a22148c6ad853881131444441888907ae120c5be401d80160a340448db30246015400e8af1163e2d8c55f828300fa07340768b5d032206a2076cabf16c6048c02a85110a3201bc46d888f0a9203b42f5856d0259073658f8abf05062d8c14685130a222c2c12e8889111e065424c833d097e222a0c8c511067a07340e981e70b0e33140c88adc803b002c1ea801c839304241ea865a8353144c2888ceb039903d60028511145a2844503848304ba36e2044c0890a22074409d81cd03a6002c6d9812300aa03d45788b1f15b22afc0c8828300fa331207ac00b011214440e8813b02620d2c14681c5067e103c07a8af5156606a457b40f580aa048c6d981ad0a9a177c2bb85490bd6160c0c18439094a129c07a8ac515be01f40c88d0a838b144455c8b2507ae0cfc2078b21080e2354453826f13750226005851101122c7c585825d051209fc3e941958a22220c4478b5d07ee0fcc44085551109022619f8088822b144c28881ef0226045412e8195038a0f5c5628db714a9071628888830e5e0a0c0eb8a38832b144455c8a43164a04241eb8654822b2c045208ab51626042414183d70cb5009600285111422284c5038c8b04ba0092044c08915ca09740058ae70a220a34559828311060f5c1a58af681eb0f5c00e4089801606546d9828d022a0d2c09180550356097409b81ad0a9617b42b2857d038a074c3138cff020a03d407880891b4906b60d68b21158201f403741ad80de020468c41ab881e2c0455a8b13161a06a614183d7080e23520cacdb3024601540028a231422284c040806f0a9e17342ca8123000a281c141827283172cc45978513148a0ccc089831f021219c2095c01100a104a62418538822b144c1998113022a09740304115961a2ad4520831f021218f2077c40f000a14446458a251446281c068c407114d018628887e10fb60c343eb404b84ba3632005c513001635840258061153e2a9454c8aaf146a03441648347067634441678aab06662ab418f8519087a255a068c00b00c2012c5578a99154a2a7c6b084db09a6144c22b8aa30882062c43883330a320cf455540618096144c0308b3901a20b241a3833b1a2236845b884bb166e12a413b40d1801606f403085a303c62b44014804b165e01546be851103a204c4596829501a22a0c0448121001a14942f6854b00de01cc55d40d195d2012c59c8b2d0882134c26d8457000a285400581bd0b462cbc28881d11ac2144c094833d06662cc406b831f022a28bc33740618096002c6b081bd0a26018416483470676344425d80d116c22bc45b18b591a1a12a421e851913e9034628984bb066603440c58d2d093a125c43d40d196da37846d1812a80c3048c02a804b0016358426d84d30a26115c06880ef067a0ccc0308b631a56212c1ef881c80c3144c6b083330a2207340e981d109a6136c22b8131037a01846b081bd031606a444d819515e9062e0c5884a835311045a58a4b032b0c7c40f849d1045062e435830d1039018602a8a9116da37846b78b5701120182077c4d30096136c22b80ef16c634ac0f48b5c81df012c02a812301a2134c26d845701de2bfc5778af715f60f5c21d884a81df137426983a707aa212c41b8d291b5e2d5a068c511001607340e98d6103c6034419e80ef01ae04541458a2f0a22194431b826f0c71034602585110016074409484d309b6115c0028a0d145a286c64582d31449012e288800b03a2358400284d30a26137419f83330696))) (q (ReplayFast.packedGroup 6 0x17642e541a38bb2171a0cdc5f30b85065e2e6858e832b17b40ca400d8a5a00320cac5250019012603b8048832313ac218418b89de092a0c1c4ed070505e6275842e827f13ac21b413189d610ca095c4eb086904a62768388822b13b41c2410189da0e0207fc4ed070d03de277824881eb13bc12640ed89d2142a075c51104d10346184801c814713f464f407d89de04fa002c005144501e60028a1e80df00145084061800a28a2026c48d0a2d012669a8048809716142be404789220cba00ecccf0011002e29f85eb0ac5002600285130a22002c074801d051203fc0048a1f165e2c7c13f87d3009633dc58581c1008e07bc0f6803119d9012e0048abf0012007458f8d4515e20a240058ccb150e2cbc13f85110fa6180409381f901d203fc03e804b161605e40e98d04809733240e08c94808f1444012c7170e2a09bc395400980b2002c074801d0512011c03c818f001215cc55d8b1b023600945748cf703660c2c5818ad103aa3412012c28501d215cc08d805901fe14440fb87d31a0a074c0e081791605002603c818f00160074023805901d203fc144851300120c340128cf703660c2c0f6804b00de01345588ab504fe075438b404d824e0c2c07480ff05120134655806080df144455c80f716010186093806e809701640254025801600741448079008e0094030406f8a2201f41418cc500de1f4c2a681c10bbe29842ae8022804b332c07480ff01a236cc08084cb09be136c289851119b6040c00a8083011a045c124806502f205dc217832b0146049c0648d010049028e08a8a7e80f3002c00e80470252002a030c28d00b2063c07480a300120c3c030404d81ea06a402682831a5e3312026ca43159e2c040ec8029009901866d9804b0a22040c041808d00c22acc5588a5d026600ac0bd800d0a5e15ea030c5110206023466d8105024e36cc030807d0506338a030cae714c62b3c0998cd90045012e6658a79150229ec08e807d050633140e981d502f229fa023c005142a284c0fc8ccb000a284c6988a03140e049c141805919b60414671402580b206b2011c0850191007600580e9000a0074012818f045e06d40118a14804b002c002802502522852012c01d001603a407f81870256008e00e8cf70016001450f8a110046120c5164023800a281c08e805919ee14441a4833f008e10e40c680150205008600b800f05890076005801d165e14440258059157603a42b9811b01fe008c581848316720cfc075806f0a9a177c2ae80790191007600585110096132c0058ccb09be134c00e81830a16136c010844f036e091c145818f1afa00940308a5b01c603b45788abf16c62b645358b610502090421e877681db332c07480ff099613741ac80d1024e04c41b38cdb022e0cac1c383cf0716033c2af85cd0af233240cd406189b6134c00e844f09be132c0db824701d203fc030818b15e22d8c56c8a6b16c203b4120843d0f99062e03080e901fe034466d811700ca08a2030c513195607c411440259afa002c0748ccb01fe144c03081f1195600946a08abf15b22a1c5358281010a095a0c1c00b003a04a602881018066144408040ed89320642068c0d10011009602c8359024e03b42418a75039a021401240ed824e2b9455a8b19161a2b3458b807f087a065c16a402580b234241ac40218016007419f8025031e06dc010821f02f20186145800b01d203fc288802300c22afc07b8b0a80c3002466580e901fe144c02c830d01da04540938061066632ac0988cc90af616e40944131824e2acc52f8acb1aba0a0412b41298aa2158403780c9010a297403f8a6c822b144453c80f785021f4c0e0871681db136c26585130862134c2858ae5156a34dc5868acd162e01fc1408133199a1fec22d87f2804b002c288804b004903461868060804b002c00e851301a20a2c012822480c301843f440d18016007401ac035074901e60418cb2803b03a407f80050a22283450f8a070406047400e8a2d09062844025c1d1002a32ca00ec059000a144419f807900de15342ef8577003a060c098813703a2284200ec005069228a421f8a1a80170074552800b19ee36541a48aa3052a2a7c54d81ff19f20cfc5538aad05d22a5408e807f00de15242a685eb0bbe16ac2cf82d108721294253834b19aa2aaa012ccdd03e100760058cf719f20014289801d004a28545978b1b1606012c59c848301a2014401980350062166c0f68d2f145e18a2068cb3919ee2c0c58d8005142a144c0d984bd166e2b440f684ab03aa1d3a025c33f1576046458d807d19ee0c2c1a48b2d00de152c2f685a9052a2cc41a58b3507ae0c72012c01d051a002c67b85130a22009458f8abf16160a0c12e888f111206541a58b63093212f44454025803a0a340058cf70a261444012804b01ee09740688051036607b4076812915922b8c0ea872c81ef048c1468cf7061633e45808b19156a01f414180f7006201440c781b3162e12ac6c040f7956a044c0e48a4080970cfc02540f580fa01cc52140d18a26144401980310b3600dc51783350caa195c18686528097002c00e828d004a33dc1858cf9069604540d581c50062103c67b812300a2063c0d9800901ee03441eb808103aa340c662402599ee00145098025069603d200ec01d067a012c597800b19ee2c0c0d18b390906001450a81b51576) (q (ReplayFast.packedGroup 6 0x269a336c78f07be1eba335c7b907b61f0a135c1cb04d5194e32983db07ca251232dc85507b6212232bc2530d8d195605b80fe8ca725341ef89ba8c6f0f6c1f288ca8c5311cc1de842b0c33321c2844613816e14c2308c4ed0be7122429245f185fe0be41768c428bdf0a9407f45ed87920e022f5c41f02b606422f2c48708a9177e05d801a8bbb177433a83e50d1d17761f683e7129517662ec83e507ce19b22ecc94707da1a222e7c9dd07ca254a151c48705460c5a2e6c82707b620a22e5c73707b61ce22e3c81507be209a139c48b04e517162e283db07c219e22e2c96907ce19da2e1c97307b625e22e0c21f03e5086624482188b77122c2924575890e15d22d1c3eb0b4516e61ee83e9127916de1ee83e3108d16d623987808b670f8c1ee89b88b5b0f741f187ae8b570f741f483e3127516a61ee83e31375169e26484cd0899168e1f186448b430944327459f827e064415d82d48513088c144459d877a1df22cdc3e30d1d12fe11184be8b2f0d9c207459586ce12ea291c4730a45164e26c80ec85470a8c14c81788b1f20cc2bdc57b0ead16360b281ec8b1709b4144458788fe119c381458584a61b322c1c2530d95160623684730f110ce619c83368aff0fd44ca40c1857203022bec49d137915ee12887ea8aef09443f9437586ea006a2bac51104ed11160c984448ae7134c28b45638ac61e622b5c4790a1115a624d8461197112c62e984b08acf0d5c258456589ee126c28d456387b61e6a2b0c3f318e9157e1f983f512b50bbe1d983bd11d903c617780f08abb275c4fb892913620b2c1f88c5c8ab7010c162454d8a9a0392221c2cb0885156624c846d0a75155e24c8cb88a8f105c263451d84a21fda0d4c1a90bee1472218c49b08610eae1db83b907562402203cac716f2101c5b441f9876e0ee43c5400383f2000a0cdc45903350c1e27b8306810f0d3c2a34027810e009a1acc2f106b110be22d842e863b0dac18e455588b20e2a029c07100a50a36104828c8aa708241474551827206222a7c1b10bad153604580e68a970f741f583e90cd5150623785408a9311bc231847913d5151e17581948a8b1514230847b0dc51516373846512410bbe1778bb881e30bbc5e280f117910f663c288f301421992177c2ef07b1150e2a0891d08f61b822a0c47d08f21c1a29fc2ad05561b6229ec45908de11b44904203923a101448c417b8266080c0bd41ff89ce07fc211c423003514ee2788c830a3514e6135827a8a6f026c081419b882a0e2c24d819a838b00f4033417d8aea05f2096c073025906560ca82f705fa316a0cacc430606311a052c2fd1675015e02b81370329009e013810b014900b60e28566801700b400545338922019a298c1790a5f138407f435985d20d6222ac41b02f10c1e24d8442835706ac18342ef85de0bac1788c6a825f122c28b40d1823604ba03cc0d100f111465df8321170d0f661ec83010606317a1eccc59060a316a1acc2e3175d089620d819083eb138426a83a2835706ac2f441ef88aa1354228414589e2146a079c48702f101d61ac8c14801701d4092810b07ae0894005805d810e042c0794055828a061a001c25d03ae000c02a8001000e07d2001c56b0ad215fc2a281ef000601720fac1f507b1008e09380228a5b0794295c14103950e6604b839901a914a62778c848a4f044c08b808d02051496288851685870dc416145238556146620b84288a2713c428440398226044401c806a86b706440bc804306b507860a8820b03c1142e1448209096513760f185d4803f046400f44cb879a327a256cc810a3912ae0b484a189c630521dfc3bf0619127e20b842a88af03d421cc035051d10de2438516886b04e40d8818882931bc437482a90db5051e0a3814909cd10ce05c80f4886313dc28e413b8276073a217c47308da247a202c46108ce116c48d43fd8be217821fdc4b307f314d42f343d983ae01742a38d50842b0264081404b83ea08540258d5087ab024c06a43d384ce073a1e8c065022d0e961d283d10d6e11c43e443d188f611b435943a58fa21ad423a87c6871b0f34287438b882a10aa0cdc445033616f21c4c0b501ed0e1e05e80f6870b136407b4383893214721c0c413058f0cf420642bf857e004c163435f96ea145a1aec03d06520d6e14c82c086b3138c095434d89fe327a18ec3f707b10c56119818a862708cc07b431182d203d2187c4e1032205e4021829b05810c361b7818286170adc095430989de145a16ac41f00350b4e111828e85a313ac02640c1818203fa167c41f083a006a150c0c303150a7605b818285070884147427789d6145a075c23301d509ce11084be84e3030c07a422f84ce09ea0e1c059038504b6096822f00b909a6018806884af091c113417582e605d411a80f6849b132428b424b85420a7c273424983fe0b02123c4890a2d022e04580d4845f330c2b7422983fe0b1200fc01f02120122112c32300bd086e065800d9922003210cc4e90a2d085e195806a840f0a5c16241ff853a0a6c27341f7865a145a063c0590a4d010602080c683df015c6a941e980f63772029c0531b9103c61808c9280ab015407840f380aa03ca02ec05300b9017e029805e83cf17942e241e38bca17020e6c5ef0b0107262ef858c838b177c2ac41c38bd636120d6c5bb0b6506ae2dd85a68353) (ReplayFast.packedGroup 6 0xf743b988db02aa13c434285aa8d4b1a941e0472d8e5a09443b1472d8a3a1de2388c3dd0e711a961c4857a8d0b11cc462466d87ba1ed21fdc79518290ab624c83fb0a2507fe15681fe8887125c22144b18b7e12c232dc303141118a61ee873087830f042d4c5a907ba0f7c40a45a9904e15de1f4881887830f04428855387ba20ca1e0c3c1018113162a984b287830f341b0c361082507fe15588ea818303040ff865a843315dc3af40c1843221641e084e5098a03041d4829c818316a406084c504321c840aa885f0da613c430885ab08da216a2d4c0c1098a08641e082330cda1f0a262c5cb04331a1410c8ca311210ac616986ac8433030410c82b1098a0f6c39f874907662282262c3db1116228c3d942b184320ac406084c50e6a1c7c39583f30ab2094c35244c587b6222c3144219878208cc38883c104660ac4060821907b60fc43c687910f7207742ac8898856303041e0823304770f6c39c423988de1e2a060c219078216a4272823b04721314060801b056219521e0c72d10b21cec65187810e5a1cec399872102aa0f04236885b0c221b4a1e0c3c10b560ea43d7c0b70f6d1e06396821910b9108e28084e70842108a39dc72d0b97172c41447338e5a22a439d87330f791cee454873b0e5a22ac45288a90e5a22ac39d87810cdb328c3d787a507ee15643df86110cd9229665188a491571ccc454c3890e5a1e6a452c7a5076a1e0a3c0c7810e5a1ccc3e1489b856203fa3c0c72d0abd1cee39682190f821ccc2d4472d87b61cb2393c6a705a61cea352c72705a61a920eec15103b91cb63968ca3113518a620b81550c5220122dac5b50a26178c2df85230f01226635882d30f691cb644c83890432226c39688531142228e1d9883691432134278871f0f6705542d5846d109e184421b472d8f221ecc3dc83f10ab21ed4308872c913722641c4887b0f32213438f84f1082e0554314888e8d5f0b4c357473587660ee439a489987b60864428488b89ea20da3cac15902ce006a3a3c2510f71170e3b482510ff916a62d485c2866f122419b45c38432170a39cc7ef04a21d6a2e5c3dd108d077623a85aa837b06f40ee45ab8a12321c24f45a9843216ca2b3c2ad0acd12b625685d08acf0aac47142198432211c1ee84d71051157e2d4897a8a371d1c1ee8738843332a40ff821909ae222a10cc4d70ace22641ed83e30a2216ac2e5855f043205543ca851b0bea16fc64e855512d9226626b887a8cd70f8c4c645678a2219ac65383f10ace0864396456787b61ecc3da851b093217dc29a85670f0119ae335823301ee030c43d48979a4a127a44ac14b0315159e23785668a3720dc27c851b09322132449c3f307ea266a448c3e30b991cde1ed83e30e6d1ad61f986b4835306a4242c41709091e561f1879491170f8c445488f87c60f6c477488d87b61ed2388c3db0e21137626e84b68f330f8c3cc488b87b625aa3ccc3db0f3122262498516910b0e841a383a2910705a403e488184660e223cdc79b07ba1eba43dc3db07c625d2438c20f096507fe0ff86790b5520e641c83e307ca24ca41cc97907d2252a411c41b0261207624382248fbf121c09f45ab8b561f7a3fdc2d30d851f96008801905811f7e3ef83e507b624aa3efc92d07be25a23ebc8df07ca23c23e9c16b027d1aae35582550ea11f36279882c8f47107c0ad812a8d7321741db88108b3b094c35f43b18762233a0fcc1f90f161f041db879e83f31ae40fc859c8d731e0c1dd879a87630ef446143ad90520eec40343ab84a2094c35c42ef875a0eac17783b08f2b0f6c4b843ad8f461e541d647b782220f5407147a392ba25e41da88f08f2b0ebc1dd88fc875b24541d689a6876325941d888f889af02dc1e584d703051e463db83b30f451e3e20c849709091e3627a87588efb1df43c687670e5e0f943ca478d87ca1e423bec3e50f251dde1198733818603da1f8c7330f720fc43d6473387ea0fcc3d1472f893214ea396c3e507b61e32329c2390476006a31bc35718f910de1f283db10310ce6367824f0ff50cd619c8334878313d441c437d89d610da0ffc1ff194610021b4c3cb0a1d07fe3298637056e0f043bb872d0aea0da41ed83e503fd0b561aa8351121107fe15e82b5056e13ac28889431282238416a849906ae24d41fa83b118da31a4252837d083613f439781fe8e5b18dc15b8677078118de3be8777078215d433c874f0cee126439683f509f2146c2fb853507ca18dc3c784b48c6f0f943998209041e0a3c31b478f86ae2382396c4c50e5a0f9449a477d87b60f023bbc3c10aea19e41ed86770e9e12643be83e50eee14ec23c88e08eef0ecc3bb477d87ea0f943bbcca312691d3e1f289408e8b02dc08b46b587ea234a329c6790ca50f0635a884685ab0af415a84eb0a220dbc1e0830d015e0b5427f801b0472139a35ac6790d691cbe11d84e68e5b0dbc1e081008e2b217412887f08e07123415b81788daf0fdc28d46d3908e1ad61ef881a8d17123415b813e88ab123415b84548cfb1a2c1f183e70cf91a2e4bb83eb0d1519e627586788d230f8c1ed896e83ff144400d823903fd135e26b8cae8d1f0a6418b468990b21a161ed884c8cf31234292467787ca0f6c49f457f87e615fa262c4c507be0f6c4a544c593720f944a14243898a090a33ac9c307b6276a338c3f707e6))))) (q (q (q (ReplayFast.packedGroup 6 0xa3c01a838103f22b821bcc3a9013e039a163c379058d07e612081f8858f13a427684ef0b1d01ee03d873a81430b1c050439b8a2a12ec26484cf191e0d241ce42c787360ea416382d309d213b427783b0840f13ac2768206858f14541638c8f08150f6619e8c8e87730f74485439b87360de41bdc4eb09d213b41bd439b89d613b41bc839b08e611e44c0439b89d613b4479846d11ed0dee4c1898f08de23e2050c0a106f61b6a050c4e901420e6c1dc86f907761b721dcc4eb09d20ee44d5847712010ee627583bb08ea23fa1cdc4e909da1ef44b240a187521b6c1cd83d907760ee436d84ef0d5a028430e43d9873613a41d486db09de1adc05086250773027c1db439b87521b6c1cd847508ee027c27484ef0f16028433483b7822e3374073439b87521b6c04f84eb09d213b4277839b07760edc18285410f92276c4f780a10d2a045c2098cdd06ce0afc50b439b89d613a448e83a90db6027c27584ed09de0ee437887d507360f6408b8cdd01c11f561d484eb081a243a378c3a909d61324267839d07fe243a36dc4eb09d213b436d86f1130611fc47946f189d213b423a847711f11b6e27584e909da1bc437a84730db51ef627584ed12be11d43774383912e0e0a047c08f00351cd6247816d0449137615b810088c71374216444388c6110a0fec03100d500ee01d806a83ef148c1dd861883ab123c39a410b891a04fa083c1071526043451941078216041c51b41518e0e1adc0aa86a8829f053c0a887c8826b11dc4f7411d823a2f9a04bc09701a9012e09a81d50095015e0fe805682fb046c53e80c8800b00f410b806b000a07da0a0c141030d015e02b817c8f0326141e489dc8ed71fa412887548b27164c60a44ab82d2121c25581908aab1d2400d80a901ed12c624c84b1093d142e24d838b0aaa16fc13685d30a151d1e05e80f48d6b11b415583bb085a321c2b545f7892a32e22ebc1a30bed06ae0d585088aab10c46928554837331ec0dc44c5893213c4145826d070617dc29a84c4836706cc2eb459185ca313212fc59104bd17162f182a50d69066e27b819a8b47168c2e2430b891a0c2a065c11b01951cee17b8d6c8e6b0594112472787d220ba35ac5bf0859184e0b08c148be7192c1f5882e8b33052c216455d890e06421fec3c903050d8e0b0807c86bb192c1f0884c85470f24206409387fa144a03ac48700ea024c0b484a0812701d424382a3012601940b285c081270a8c049825d86ce121c647840e839f0d0404ec33b065d024e151848701260adc3094093890e01d41ae8179083a138c27085e50be617ac0e782a30b321d1c00d80a70e76024c04e80d3079e0b7412e85c30ab9097620083cf04ea1c9c38a86b5189e30c46008c3f18e2317412e82e30ed61ef2049c0a7090e05e4049873509aa1384243878106c60cba3e9c23b0e291e061a08343074d1cee26a84e107520bbc06988848e4f19c439d8727187d1cd61e780e286bb01d41518747090e17ac159801b014e17cc2cc84eb0e6a0d7408b4747890e0aec3e94599890e13ac11185990a2e130c0bc832b0fa917ce15184eb0be51ad63a386b48e7f107415a81788e6b09d439a42a389d6121c03a878105461cfa3c0c2230f011c5638a875c8ed70944137876a86cb0d9426146b98fae0f8c1f488e2815b02b435c474784a20fc2338c6710e8e26e23fdc2b506e203fa3f1c04302f101d603a848709d6145c3eacd4f02251f0e14c801a8197021406547b386920e9a03ac07509d6121c3c6c517199e0a2a2bac0c301fe0eb627280f6865302dc18bc3c9025102b61d683bd0f1901d62ba87b30652121c18b8075007602b218bc329090e04fc18b8329090e00ec0b8841f02f11ef6443846710fd1ee608181108f67006418b8013090e0ca420e812b02e20e2426f83088f2309543684317890e13ac03287910a2e0c5c13a80088f5f0cec1a484c08f230ca4243841d025605b419c455d880215723c6c801100e0ee4408478189860cfc25e40ad99121d24056477984de1f5239dc8d107c623722afc87b0abd02b605680f6894312840c8468f815a006a194c68f0e760ca43184749846a08dc00d4217807a085a39dc48709d61cfa347c0650d1e1cea3a3c3f513391cfe28b8cb100111cee2438cdd09d601e428b47358012145a2aec55d13cd1cc605a80f4876307e41d882510d731ae441943b18762232446883b711b90ec61d883bb0772231a393c26f0fc5023e047809109cd1c3e37a83e90dd90ce61d583388d570d5c16a88e086730ce43b343ab87561aaa352c49919350d860ee80c107520d82342c367082515ee1ea811083bb07742bd8ca30f5d054e0aa81530d5118a626c8c9e8af703041e481dc8aef0a5c16e423984721f42253c45d13e50f06239847508da1b920eec6290af60f040ee84d10d0a129c2f98576894f08cc25387310e1e094c39346858af60774119868483bb15ec1e086a503ba1cce38e83dd0e3d077639883dd10a613c40ee87fa8e6320d427881dd05a61afa352c57b07121a161e086a507ba1a12352c71d10621d5c41a815508da13c42d54685909e214c23685b58aae0ab4146c26d051915de1ee85768af715ec2da82330e220f022bdc3c10b6a08cc2bd45b58b6a18a641783dd109916d635283dd0c520f0435283890e8e09442da46298d4a18a41e086a50712) (q (ReplayFast.packedGroup 6 0xf1c26085490ace271429987008acf0fd42bf85330ded15264d986fb0a6706c440e437f8ac6222c29e83a909ca15241e3856706fe25141a889ba86ff14f42be893b0a660dfc03a83ed0d0514ce15285e50a6515f61fa83511269159e44585648a9315242b2c3a90bde06aa2b1c67113ad15261ab8353127514ce4d982a9127502ae05585de81770f2c1e183c90752139429080bb01fe0a9429e899906fe20dc1fa89c5038e275a1bfc9b3034a264c0e389b481770dfc05d80b7066214cc197413788b204da163c2e9058d0b6628082d8845706d4115453f88e6161a144c0550a9e0a2407a802c853f0a5c14f80fe8a7b23ec48683f5120501761a0833b066500b639c8850804f01740168026827b328c07e403f807e04f2297c0bd0619147624880c0853b0f2414e44918922149228cc3c908251346247821d0b1912763b287f904a221e224bc307092e126424d851d0f95125e24b849d10d9125e28e87ce860f0c1c4f9849d13f10c1e24c849b13e1064e2e1887c82f727dc4fe849713f5008e0c9802319ae05ea09bc4150aca175c1834057826e015a267c629182910ae0fe80de848705542df8589048610aa21dc2a5038d0ffe13780cc833f067c21d4049823601220edcbaf063e2eb20a4c1db02921baa190c01500321f9414082c4829305240ed82a70dc1076e29f814883af0c8438d81db03ae307a190c323064230f20c4c1b503110dd60e0878e812302441ba439f87fe104419d839e898702f40c184a789ca0dc41b98795031510f604680fc885f0f2c4f342d58d560b544a041a58ce2279a0cfc19f034907c60f88549085e11cc23389e8885f152421789ee887706940ce8193173510be2128549094d08be11784730c3110864e2857d137d058e24581630b81101e09884e30315101615c80fe85b3108416c844c87e30fac33043c7936e224c4ea43b186de1372186c3c306190e9e0c583a5854a16621cec21d051d0e6e2bd80de845f11cc2164107820e0fac3784203892203020f8c203085e14f449241418282153c0f8409b845e0a1a04cc09901360e5e223844b09cd0e4e0da81ee828f051c0e840a18916087c05043838fe609bc3ee437b86f610f421f8b5486f72bf421d8aec8443087c27484ef04420ce20d7c03d040d069e0be82e9060628620d2c1a5183a06bc5cb41a5834a069c5d043798eba1c840aa885481f7026407d42c785d60b7c5d942b185ea3162148c3cd078e1002142c3eb07da24c20cac4d909c61132084c2f10329000e0848002850312342cf41f7891a05e20f2c1610e61073e15b852f0615071e23984f5036f186428c415d88e607da083c59b0cfd039e20f815d061502860b081ec801b13a427684ef001a0904050825101ce06dc2ed810710620b4c2c7410789da13ac415846d038e13b44008107105106de27584ed119a0b1c4af828b05a609b44b1896708da13c41c1896081cf039c1ee883681cf071c27683e30b95028605084e909da039c4b288d10bb613b427481c712f20b4c47c898f06f6041e1ab8b6881cf13a442181c709d216ca065ccdd01bd028613e84e909da13bc421858f038e16ca006c4e909de00343d584ef09d2071c3e084ed09d213bc1f1879e801b028400680cb09de0a3c3b8828109d61e9c27684e90efe11cc083828501ce2b0a083c4ed09de13ac3d3877f08e60a3c3b8828109d22c8c073c3cf081e0fbc38840cb89d613bc3af800d0142145427780cb08e611b4261878881970a3c28a84ef09862c9c5638b6916e60a141e2876d0dde1dea006c09f09de041c00680e706f2032c1e285ac819713bc3ac400d84fa0ec402781b5036e09f405084eb09d213b4277858f0ebe17fc3a9847305562dcc57c8ac715c22d0c06d813300560b145468291010a003406541078142041c0f282b10992133c1c9804f039e036c1ce8b7305b618920e7c40f09d61324276851509de133c1d3820705b6073c3128563080e2d0c2b387ba8727103c27584e90a2a13bc3ae8407074a12ec1cd80db0d590ac620784ef0ee21e9414582b104da1eb41f8809283cb041c207809f09d213b407380df03ca0f3a158c4eb09de1e9c34a84750d5d079627584ef072e1b6c0f283930f0a11d41588580872713ac277847308fe11e435982d30f8d079620784ef02fa101c3c1417d944e19a45b441078142027c37c810701ce0e5406f410789de041c1458750820f09e41f784ef02fa036c1a5834316ee2d6c083822f161e120c3b1417d813e038c1c983c507de09ec1a58343020e05f407e81170182087466e417d8a2a13ac27484ed09de003c00b808300a20b14169832f080a2b1c5b48a8d0efa01fc0be410784da027c27584d109de044429c81e5020e18b4317863508e6024a0f2c1e50c4d1be605084ef0ee20a2c13684ef07de1be4388c0930f591be628a8c8f0d290a06140827f156d014e6aa80528de30f9c4bc46ef86ae1dd236dc4ef09da1b6c3b746dd8e22163a36dc3dd0ee5101627584cd09921014226842f10c11ab626484cf06961eca34ac4eb09de1e9c23687a88cd30bac5a8462589d613bc312878508b61e1a312c4eb09de11cc23387c48bb713a4276883309da16741bc440b84a61d721d8c4e909de0ce21bcc4ed09de1d5a163c4e909da13bc377896504a61e5a0fcc5db0851028616380a1075213a427684ef06f2) (ReplayFast.packedGroup 6 0x226c023808707960f242ee8265070e139444d8047010e0f0c00e84f5102e0fb4320401d81ea059c132838709ca226c023808707920ea40a5801d0bb214242e28288811302241c3823709ca007405e80f501fe010c00d87fb02e9023e047809513d611dc490409588d6117c48e408f8dce1c1c22e870a811b020c5e2859118b5022605e80f5070e137c14781eb1959021e05e838709ca060a041c087058e2eea040c5dd008f02f465180278222045c1ea842a803b08d41c3400b891a0adc298400380060cec22480ef0981000e224801d0366022402781b5030a000c00d82db06820cec1a3802709de145427684e9065e09a40fe8105014e103c0f683cf19ea03e40054027811206d41a080970676013c0c280030036111c225801d011e0264013400b8036020c41180a300160bbc0238081189630d45ee8c21048212bc0a387c6810302045f08c6918c6309412084270f620f5c5fe408185ea203c25484af1871011e61b8c0318d631cc6388c65010207ec1eb8125018d009e0888269008e189a005cc7f0245000e04481b50682025c0c2804f00360b6c1a3833b003a000c06b80db07320f5404a80a3082204541cb82ef14de2d6c5b78b4114a62d940058aa880070cec00e8341066202240da8097030a013c00d82db068e111c22581b3004e037404780ab011a028c208828f027a0bbc13c852b16462b0c5a08a53161e2aa408c800303ad009e0c2833b0682025c16d834701c6009c071844b01da0512013c4ed004e31fc1cb4145881e0f3a0a1c4ed05de2dca09ac1350782150c48d847f0e0904d60a18925026a1c320a1c5410a8611c4373413d8a2a06cc0f982210455025e65d8008803b06cc01b8297003a04f4183814301ae036c04b81828287007416d813d806e06cc2bb80d7031a0c34190401d806e06cc077801d18f615dc1a3833b06921ebc0c6801502860c8409e836f07860e8429c84ff061a02f41cf8287028a0adc0f88193005a07442b08714828b0a1c0c9802d028a074438a849d07e60d54636401d806e081c14b81b3060e0d04028818518fe0c7400e8396863b31fc055802703050c1e16282c1091a089216ac90b07b62452158c2e305610a866288c5f05be31aa001c073000500f627a803c851331fc07f42738d82210c12a87ec824f1fac12a86be824702ac08a412190ce1b1c12a87f2823b186c31c82550c9d046608c81210236049c5fa4119823a04640918be8823b04745f2426582c203d20b1c1630ce60f9c4a440fb84ca03ea11cc8e712620aac4a7421598aa30b42418c48835706ac646408f8066023a0fcc3ed07d2197a0fac8e507da19920e8c497032505ee183817a836f0d9c0db41c589ca0dc41b98795054106de19981c5065d06b61d480e283570d1c0fa41a58b4218aa038c0711a25058e1f283ed0d19051e2c08238828b0d340a0c76b104103a61c1886881771d741de875280db025406a405589b2137c2728146804f138c26c83c305ba009c0a18230807b13c44224027804e0f0c055833b06820f2c1e483a9045a0b2402a80bb028213d41b5806d07b6245c01e83f70a420e4448785470b6101b601383db004e0f241e183cb015601540a0836b09ea0ea405d82dd06920cec1a0822d09ca0ddc16480e901fe0a940368781082e11cc0fc406d89ca0b24290806d129a058c4f240e986d613d41fb83910b6206b428684c70bf20514240831d07c203a4088864482830ea405d82dd06920cec1a084e505920f6c4d488fd09e205044d0852100da24dc4d2816388f20d4c2b2414188e617bc0db40bb81760f6c4d140bb85ba0d2419d82c909ea0dac1ed891313c60fdc1c881ad0bd214242b5847313be01b44ec405580aa0f6c4f0405586820cec1d4822d059201541b583db034a10bc27c83df0722252c2d885210a8e276a02ac3db134d00f61ef88e2804f02ec1e180ab06820d1c16e834906760f2c1e483a909da009c4868903121600f40368905120e242c48684c102821b7c23a80548283138c26c844f09be13941118279051101b627184d906fd00f648489070932156463689050a420b52013c0bb078602ac1a0834705ba0d2419d83cb07920ea41e38027137226d401e89b708f21cba01ec9b5007a015629d84e309b2113c2608c67090630cc0e881cb0a5a194c2458163028100f627184d908e611fc22785490981009e1e483c307960cec1a482dd068e02ac05d83c70752138c26c81ab10a2009c636853b05ea0c0c6298bcd089e13040da8cb6804f0f0c1a0834707520f241e5833b069202ac05d82dd078e06ac4288027091212ea013c0ab09da01540e8835109da015410a853309ca0ddc13d8563004e14f403682730e721d2401e80fe8ac7048c08c8c0880db18c432a806c86a32f8c5ed835117bd14f65ea8bd706a22f42299cbf717f62ffc1a8c48306a224fa02ac4e309b2137c27282330e72113c260822300a906ae1a38349067606ac4e789d306ae126463641ab86820d1c1a4833b09ca0b2444585330a4203fc15281ab139a266c0e389c0835711e41ab81aa8a670b54636867709321d3a1e3c4e50592267c4eb89bb09ea0f1c4ea847906ae15921e3c3a909c6136427289d101fe0a940e389c506ff2074227854f098102ee1e180ab06820b741a4833b07960f2427184d9059202ec29e856306fe11cc23f8479089e))) (q (ReplayFast.packedGroup 6 0x1aec02a820683570154115403f856e00fa069c0d3035508ae021880a840f1414169826483ab0a9c11c413d8086202c230880e827723d423088f680ab119c02a80430ec2119c23c804310da0b4c12887f480ab010c02a86bb08d2202a02ac47f08ce1b22021c13b027a010c02a85050e6a3284049413b8a0a04ec02a82648277015409e820703aa0a0c09d420780aa1414132805506c604f6021813d00aa1414134811908aa08ac103431186e6322209ec04300aa1414134813d023109a602a82690a0a01d4021813d88aa04f2134c04304d20dbc02a80430a0a024c308813c84d3015428280930182010c308826882c7141424e406f8f260fb43194055808617b402a847908fe01bc0b181d50d9906ce0b48730815f02bc1888cb5056a08d4058416380aa01bc021841b0e0611e40b18027994602dc013406f88e607cc02ac06f00aa075439a836b0755015603781b300aa11cc1e1410982120d645d582f5176d0dae141806e86470fb41f08818828b325c0a2431d84a218e2066c3ed103501be03780cc84bf05a4044406f890e2074251806e845b0f9c30d40cd863a010c1b7831d073e010c191847319460304074872310c62154434883b0fba0e2406681c1045a097c2fa432388e6086218ec04303660c74239847f07920d4434286eb07be1bf218ec47304f3191c1f38854836711cc1d0413b901e11ec35d40438276200409d804308f220c20d2c36b082504ee09d831c82e30f141c0413b808611e4040c3dd109d010e040881d008604ec282858f02d207e423f86be8277020440e813b02d2010c282807507d604720a2c27901d504ee0218505010201d41f58139834a18e2098c7ed04a21d62037c4bd0a9e04c2021c28300de020402182230a0a01d40d983230289010e0408487103a010c0af818707e104c625d833b03dd010e0408487103a17940218171027213ac2b9813080df0a0c040848709d6149404085e5103a11fc1e0806f0446141403a85a30646171a037c13b196e1bcc35386d5038201bc1be43c18102141403a83c104460f5c191854a878311fc1e043f18262134c18443c18102141403a83c087af020428280750b450f061f5861a81031414040811908e607ce23c88648103141c04081f305060f0c3f9825100aa1d7a0f9c08107820f5c0f943c185060206040880901020fc441583c1025f13bc1c480b5025e1cc21f8c081074308641cfc47f05a60e7a040c4730a0a024c0ee83a10a0a11cc0498511010205121d0c3a103e711cc0f943a185a60e821d8c3b110550d8e282828302310156277816106c6028402a8c1487af1414239811901260a0c1b181f8878f20241dd882a87871b1c23f8808874311cc1d043c187d6191a1d8c3dd10910e861cf847504a61e121cfc6bb08e61b1a1ccc1fd022d0a0639b851a83ef0acc0fb4131883608c2085c48d050102be0b48130807f1234005810b015e00fa1cbc3ed12a90e461f188f4870f1ba41f6862087070fa430f41318262101c1bfc41d083e02c2167c2cf0a0a15143728469123d0b3e23f847908ce1c2215ecc7f01560ff209fc00f057a04fc01fc73f09d605e427084db09aa00fa142c14508ce0a1209fc13f03220af416740f380360b3c15980f2850304fc159828086ef0f0c1d841ed8a2207b21b7c4ed016e0f240ff8129082616ec1b5c217022d0d162888080852f0fa433741b7861a12241a281b683f714fc0fd853f052e1b8216dc0e30bf60392062c4a305b61132058c0c501610ae61b88c7f01560ae40944355996e0382189c3dd07c6229a186c4890b2900fe01f80fe816302c400d41f9861a1f9a09ec3550c75046609e811881230c4c1198c1502b2059c2778511012202a42114119901e204c08c81d1898a20320a2c1d103f104660498119028a328413241198126099408c831283af1e0c1f3862c836706cc1f581d6836706cc32f409381260a1a1aac3ed0ffd0d461e484c28647122451e4093810e024c08c82650e6213bc1c4812f89be04ba0dfc80107c6201a097c117025e091c01d406580ca044a0d4c3ef0b2d030e24c81c10351024e4088287027a0c8c06181bf0125081e3ff83e5100d024e4098ca30bda200c4038c7907ea024a061c265050e0c8c061820701ed051e2728388828b05140a343318222331c071432390020c761ee8804861b095435d42c7816a0b1a09ec13d10110b1e08b811119ba0b1a183c3b911f10b1e66380de852f11a448c401d817a007404442898cca0f9c48742878c760f84402426984d20fb41f388e284d3198c1f2865c84cb07cc40842418c3a0fb436c40d781ae114418d8323170908ae05b83c9022e104c10b812883e707cc3f34207846e040c65241ff853a02dc29b811083f711d422d86e283f307e446f41f384a21d4a0f6c12f03b9076e248836083af0f9c47841d187d60fa432e41b387d60f8c331418587d223aa0bac0b507a1051e32f83e111dd05161ee83f0827b203c2368810824b23e40ff891c824702fc34741198fce045405a8752822b094440840d783b62e0a063c4590a15026620c8442812f12dc1fc8508812b05b424784a0810f09ec145408189120c22023c41508b210a200ec38701ea08dc3ca808707920e1c27282651136011c00e82d30102058c23685d88103021c1e583c9070e139444d826501010076132838709ca) (q (ReplayFast.packedGroup 6 0x2860c180a08233038407380170a0a12ac03a80fd823a0fac09340e9904a0ed440040cb81c2005c05a81b30222045c1ea80ca81c30384073c017015a012c07380e901e5039e00b80ad0096039c1bb80f281cf02b400b804b07921414073813907da0502025cca301f9005e056801700960ec405680170232012c14b803b878a02d4094803b06c20cc2094c1750b510466056801700960a5c056801700960ec400b8043024604ba025c3c903ea02f409482a501fe09a4143804b106e0f8432040ff83ea046200bc2190a0a005c36e8505194603fa00bc0ad0a0a04c427a815d0a0a005c07fc0ff027104be05a87310222052c1ea81ad0b55005e28283c9194602dc0988129002e0992056c505031602b411c80e9056e1a2c38a833902d6056c1f38c7f0caa04e2066c64507c2211a056c505035203340db80ac819b06a402180cd0b460984398814b0b5613cc09783e30fe2215c12a80150d8904be3f58255032903360d4818b008614bc05e8123012204bc13c85ab019a22520dbc52f18f106a628287d2832b1afc00a87cc824713d42828273002a048a0c5c4370da503a605e80e8830705b4095415d8b1e057413240e18a0a1b7201dc3c5016a045c08881fd01c2331c01d83148257123460a84e3046e08d409582b30576006a08cc0bd0af60462097c0bd012203341c440e7891a039c07e82b7025e0cd20a3c63307c21ed2073c0e7057213720a2c48d056e13743d182b881ff0f8439c40e9856e03a4048831101fd04be313854c801313bc1a284890b2e145c13a8343001104661e4812906a20d52031c11700c60f4414e83c9058604a207ec0b707921eda075c07d01d6052c0de40f3864618f41ef864281d30c2c1bf81ce804b193432080250c9103362728240818b141408c408f83f6023a00ec25f003902fe1b38336813310740fb409186e2226a040c0110641012e1da81c6807b0334437402589f6026200ac015004a184c26f8528804b00540b0874703ca028200ac01502d206cc3a38225091a028200ac01505a603cc00a80430a0a009409783510126012c1d483c5007a0284284830d0bc612541ac81a90a75012e34280a0804b09d40218505004a012c01e85a30e62052c17783cf188203a42d582628097009400a85010b460e2427180c4804b02f4297802518f2010c01e85090bc616fc0408279094e03fc44d804a8103071444d80be809709041d34025808614bc63c80af0a5e00f428485e30b7e02f41c48731038a195405f814b054a0a7c21681950b9e03a42fb4017876a10ea00ac015008600940a2804b002e14242f185bf0086219441883eb0c9a1cc40a5849f10e5005e00b883080970d440a280430096219428485e30b7e02043268731074a15d2040c3e710b5012e05e83a90306051c0c54025802a14bc0408830802f0ebc42040158a0a046404881b7002a006400b80250466220407e826a804b021c079820f007a063c0218211004a087c1a8804a843f010c01e85090bc232043f088590fee0ffc41f4211876a0eec1428c78841f00f41088087041d08460218233194201f41c4814b042214242f185bf043e127c4c283eb0d2d08461da83bb12cd083e01e820f10d208441a8883502ba21da108c0430a12179c29a885f0e5618dc3fe420f876a0eec63c835112cd07061f08852818719ac4f140918a0a04640c78043062602440fa836f01860d8c2788025009717cc41788630e62052c35a40258a26178c2e484f10aae126415680e9004a121410885ab041e0704025436386c60daa061c36f03ea02441dd836b09e20f1c3ec871d105e1fac13780c286df0244043436b83ea20d21b1c3dd10a50d662df8869043e148c41a43138a5e08e2167c50501590a5e14b83eb07ba190a14bc82707c218fa144c0bd075a0ff2142c351104909a632383e11091098641583e310a902c6058879501e9090611a80b1080a1d22115c281045609840e08312845708ac0e0889d07b6227a11cc5b70b9908ae3488976843f26341f586a0802b1d2400a42078b0a1d9200ac555002a0fea0fac0bd077d06e61f0884e836f059c21941ab8c7e0ebc320418b83161a341f089b683170ecc1f38680828b13d4420413f8b7224bc1ef896a824713cc11c40cd8fea09443b040bf817e059c0ac80cc817f305407a80bf0e9103363a4812301ed02be05783e7019904f631c83eb0fd504ee3c887fc81e7051403e40af8c7a0f9432240a18a9620541f6863e80ab0e1c1f58382808704fc23080a1027a010c02a80f311d204f402a80430a0a02840f882cf015e0fa409d40f38a0a07c407982ce827f08ac09ec0a10086015428281f1059e06cc23c80a108ce010c34d80550a0a07c4167839701e705a409e810a814301540978055014212ac09f80f3031611a4120418b808604fc40540f380aa028424380f2814304fc02180a10316116c0fa418b8cce0fb447340a180aa04fc2828093008602840db818b08b60a220c5c91119420e4209fc0550086028409f846708e6141403a88608143028404a81fa814302840b0821f037104fe0d5846708fe01540218207090e1cfc09f87490d9205a42f5818a847313d441e418b8162062a103c46708e6010c43041ab88ce010c0d58285052e19ea0d5c1b70b4504f611b8cb481e712840b7815f01e6005c2aa405580aa04f402a81ab08d2) (ReplayFast.packedGroup 6 0x734075404b90a20f6c42e83dd07c220cc025864e82930c6c0f4414581b220e207fc3c9057a31fc07f40ab8792051204cc0b7056e0c5a005c00b083e1c0a005c0990156002a0a1c7c3066504e60cc8c3a824711c427b849b0246175425981a1027104ee09b838a804b174c2fa8024826f16f42df8c810ba60092095c35308c503ee256887081d30fd409b40258936009421840c38af2065c12c40c1854a08ba04fc01500c7010c031828f05060874103812b0211018e050806307020ea40ee808680c7028404f802700c5027e0508361010d01c63cc879a80c7018c16980fa80c70284038811700b60b3c061828f0a26178c0e680c10412018a038c09f00e20a3a061c85f0186178c28483e301d1030e2df80c307c6127c39e81550f4101c610482cf00e2178c289855e80e304ec131855f055a01c207dc0f507c603ea09dc2430e650496269824c81d313c441a40a180860282065c505027601dc0c940a18142070432840a1819a0284065873901d20f8418e40cb819a005409283a901e60a5c15185190d0a0fbc1a780cb09e204a435282068197049407983a90d0a0a5c28c834f05460fbc278839d01d2050c06583e1193612643254143909a1c7c42781550961049600a829701e6049409482a307921a141f7872f040d049614b81430a26178464085e70a6a13c409280ca828703cc244822306ce12fc24a858b197104e60cc819a82571314094c5830ec5033606683e707b6190a092c51905460d3c1f784b7051a147a091c41503c6079c222838a82331d5412986bc82131b441298768820f195c3af410189d2050a07fc2b5020103f606e839881b3022428280f30b5203f43b5804b01b103f607e848f09d61e3204dc4d1043a026c65240fd81e6009c2d440fb8b3a1d5a07ac40b0d8902ee05d82530d8a0ef435d40e98c560f843ad40e78cda1e72038c79d07c61efa029c05300e103661f2871481131cc400a8505011201dc07e408980ee022400440d186da0aba03ec07d0249032e0dc864c818f24e41f48964816b0d246a640ad80fa02b423381d480ef01dc4408077071201dc11b80b50f7102e621083dd12fa261424d898081630fac35140ad88ce11cc4be40a9815a17c40548c4d05ce311a056c2a10562312c1748c4481530bcc1708c5a8123263c24c899080fb01f4048898280ef01dc050c289071a005400480cb12e60f8433f407780ee168a048c2a70556254203ec2a9055624ca03bc0bd0e8e03dc0ac84d9046e01cc65780b101221772039c0150011019e16f8c54802b00541c4807d048a08cc11b87b90029018e11581df0501005603181710029018e00e85a280c3305c1758c12803f018400f830505f20bfc5d74061803e018417d82f3178901865d983011899005600a845700c1005605a8014803f007c03182f505ee2f22031cbc305fa31aa030c015016a046202ac6a908ee1d3200ac01d002900ce5e5819d1855007e6288c4b06062ec200ac015003e10e4019401f802a13bc08c80550172305426c823501da138c2ae84df04fa0a0c169828b030e03ec033819f048e0afc0a4801f008603a4376401f981a2fe45e9801f1765015608c843d002a0a2c1418245193209ea019c0f500660b4c028403b840201cc670401580c202a402a8077018e00ec60a81bb046a063400a8062807701dc06380a9029605a402a80ad0076005405040ad8d3a0fac4c4403b815a0fac01d40a98a9a02a402a8c15046a061c0cf862307d61bca054c28f044e0364054406380c61a7a054c05501420f3403bc67d00ab0154030c43900f9015603b8061182a08d402a801500d306340dd405580c2305411a8187033e01a4095805480d301dc03080f50172305411a804304fa0a3c0c380a9033e0afc0348149051630345e98bb301f6007c5fc40a9982a137c277852904ad0186068810702c205640b38077002a010c030850509de046464b82450152140c11440a98a0a04640548015008613bc06280610a061294094808d0a2e124c19280ff042a0b94073410780ee0a3c11380d9851e010c091407780ee01f603e808680ef01dc068c095051e05a411340778272059c0ac8107051e00d40d8854d04fa0464201823d031e096c0e48571021203640ae81f102f6129460d8bf3179e01dc068415d823202a400d82d703de0cfc1a5840e820f0424083413988720a3c08481350246089a097c18511f1048e03081228253092c00d412383d60c2208cc0f700db01b406f4109818e168a046c109011903fe5e08ba909062f3a074c3df0dfd039e6308c57090630ba070c80b08b22022065c3eb07ba1a1a063c28f079a133c01a854c815b261c4bf80c71319018e031801d803a1d1a050c69f00c70fac4c5403b8d261a840638698802f02dc0314009802e0d7400b800901961fda004c0e1002e028443b87f70086218c05680ff016a05d4417803b022e1c941b0883f00b600243f083af10e609bc28985690bc621ac0e6801503c21b2a070c017103e0284025872681971cb412a81b30d9502b600b872c81431a2400bc0e7002e0a5a012c27f0965005e0568025078a005c07080b503660eda012c0e70086141407081190196048c05083eb0356047431d8509002a179c0d180248143038409180cb002e039c08c80a110621c740748127100215ac00a88830bc620b43ec85c906e9)))) (q (q (ReplayFast.packedGroup 6 0xf2401940b9804a0f6c3ae40b38792154a031c0f510b900ce1ee8756804b0094053885104a600543ad40258fde09540258025109200cc42380b9099500ce3f782550096093c3ad806309b203dc05e803280c7100c031403387c6209a012c7ef04aa012c64e87ef049e1d6c429818f04aa012c42580c102da154438f8025109e01042878ca9108e0a44059880508d600ca012c7ef0416093c3ad885309ee119424d80fb004a09b413781cd01d61f6a060c7ef049e1d6c12a8593009502e642984fd1096048c26c84d309d2213c3f7824f0eb60e2432183ed048e2062030c3cd00c102ce1fa8836806700cc6158035027102a612986c2814f0da404dc38d0471001e00386c08127088c01e401d803a024c12882550bfe01dc2fe401d8c02024c04f860d0c1200741ee83df07b6181c30280ab0c15007604d801d07ba181a04dc5fd0126094c2ff406b864e01aa049c093071a183a049c09300ce0f6c30a409380ce185a036c239013e032c278850501421094651806d00ee09c43bb857518ee052c060809280db141404f823b00d9026610c8866812b1d0c04f8740811b0e0411c408b843a1d2a041c86f013e00f203fc723013e1ca2003c007108501ee23782a9025500ae01583aa809b01343e8400f99520f342a6805105b6003c06a40798082002a037c00b008201bc1298067102101be00586bb012a0b4c08a406d813e1c52033c0610a1d018e64f8061879608e202fca2700b32d4402bc2e51685013e021886e8083121c02084d304ed0106243805f02f2097402783c900b20b041ad8191061e0f141e6805709d601d403c84e7008201b202fc4db06f901663f18190809f013c2064057809e097424384eb00ae06443ef84db09c6135401b82a30491015e243803506c9013e24383d8809b039c026806f0a0a127402787c7009a081c04d8026809b01343e3804f80c6058a026c04d111a1efa026c099028d006600c801302ed012628280a1024100ee03d85af029100e65398a710a2d00ae03181068047163c03b8126803713e424c86d6800f094c3ac40058262210a000c00501a20cf4000834706963044003801b05e20ba45c9401b981e0c0c5c8400581a20cf400083470696304c60b806105ce2e5460c81b5006a036c06e8005180e30145f58bd90046302a000c34b01a20cf40008347006a087400d850f070202a401581fd0e8a051415f402b80360e04000850f04460d1c1c98035005607c424681910216034c200402b81a2000419e8347003602a41c0803b00720b9c0158b7516e6013201ccb6916d600e201dcb5316a200e628b851d065a149a015c0d104460cf41a3803500560e04287821d00ee0312015cc29184e0b9c611401b8002001e145800581a2088c19e804f068e00d410e8343072606d400280fd000e042c65980dd022e036c0c7810304ce0a440f8801b0a2e2d445388b5f151a2b8457c8b1516fe0a5422080850056015a00dc1f10a2a0cb410181db079202e4630806718dd001e10e80d1009e0d1c1c98223067a001407c8086800b00d466f800501ba0442002c0e30152029c05b8081003600e414d83810a1e042c08981f1065a04941d182ef02020d7a000c34701a20cf4000808b01e10006068833d020a063c13e80e1000a01240008d4a800b09f41a180d104460cf4145834b01be038408d80b70166029c072821d000e2f1c5df8a2100b2017c046808100d2006c64e82d9079e100c13d80050226099c5c3803b174d017e5db8bc7031e153c5cf8bc503de10fc102886d030211e4061400784fa0d0c068833d0696038408d8105031e01fc66885710ada341c69d805f01060ba40038ba103622e6a003c0cf01920b2c003817e81072ef45da8b99038608142a78b9c80bf09f4082834301a20cf41a580e1023633442b6807f043a017c5de8bb5038608141008b9d0a562e8a02fc27d0686034419e828b01be038408d80b70166333c10e82e90106035c02f811281af00a45c4408385d2289c10e806b0a2e0cb4041405f820a043c5c48cd10ade330c03f805f025a0c6418f80d703b21f941e98ba481c303845c68b8b05d22e3a070c0e117da0bc45f840e185d60c0c5f7408b872a022c1cd40d18446002a062c379018a0d5c0aa8808818b21e40318864814705cc570804782a2011c0a781530e25011e383814f0e99002e02380a302c2002c06880c501b21ffc0b283ed0c76009c1f4880081a3002c02388eb07ca24542f6812e8017011c00580c5077223e42f682d480170344005880f1026074402180d181a2011c18340d1807e0a1a051c00b002a1d4a04ac0ed071a0da426984e9009a1ae2023c369071a06fa005c80f012a002c3a98115071a231c1f3865907c6135c461400b8ea604541c68807008e0f9440487ff07c6002c40040478ea604541c688071026180c21280a302ea202c070834d09ee105409d8137004a200c1f1823f029a055c02384c707ca03a416680d0822b04543f34095902601dc0fc88110d7605a4403880f012a20240918182812b05a440380770d76203c0fc8811012a0564232818282b305a440387e7101e01dc35d821303f2204438c81590307202c051c0a302eb0f2c4474159893613dc0ac416980ee07e41c6881082b303ec012826d02b21de20b3c16d011105563a981550e31058640882530d75057604f800882b3) (q (ReplayFast.packedGroup 6 0x13a427684ef00dd000e14780030692006400980110006007427584cd099213a422981f1044212e40028a19169200d40068020800b13ac274801103e2004c11180048033004c0088003003a002c1a481b514320ba419f8a208027004400c800b09d613a409a822100860152008c011003a03bc513401180060064005803f09d613a4277801100260d245a88005043a025416580830e950016005803f09d213bc01b80048027133426482308023000c00e834916a2289c66e8035067e01c2001c01d007e13ac27484ef0006007c0478a2716fe0144008801303120b7457c8b51088200ac437401f8006007400584ed004a10d40da801f144e00c40408068804b000c27584e90a2a00a405a81f1004a0122014c0030032002c27584e9005207c41bd822110de11cc3a540298006006427584e909de2d445bf8af9088200f4041808a804b006427584e90012087403f4003803a13ac26684c909d213bc22785a7003e000c5138135008608840b980471411000e02880130005007e28a801d09d613a427681b5036228ac5138a090086007c02e82bf00fa285a00fc043003a0d0450e84eb09d206bc2968a17141e109c24189ec803b007428a8341003e01740d7809c803f13ac27682bf007e00741a08045001613a401c802f079e100c19d801f0606021459f401f96be2da401d8b42803b003c0228019001613ac276801d057e0c6400f817d0656014c52b401f89d613b415f83190032002c18182f116920cac0298a48803b011401880588033002c01f84eb099a132427684ef03a6007400c8173006a156c0d8823105ba00ca00ec1d3004a00a400f833b003900e618282fb168500be5a082fd16e5007600e800b005e085c019c05f006300c40528a1880630b8c1788a16805f295c52482f113fd007627584cd099213a40da833b08a600740178a5703e213a4277822309720dec01e402f806201aa00ec4c9099a114c27584e9003a07c425c837b009d0076005803f09d213b428a8ae114ae2be45a88b5f042e04cc14a8b4305c200bc00e401f805200940e985150066012c00f81b503fa00e45798b6909d6133426484e909de2d24229843f012607c200fc04b004a00cc005801f14422d241788b6880970094014803303a6002c00681a7003f06bc1a3800b007e13a4276840f079e007a006c5150c4e07f40068039868206bc197400d836a002c27584cd099213a42778453001a2d440f88223007a117404c400d801600fc27484ed0a2a13bc17482e716e60f3c06e840f007200040068037859600f2019c00b09d613b428a8a4f0066291c15f805d0666292414c82eb058a00dc4ff403380160bd452b4029804a074c014800b00962da452b8cdd02fa289c0d780328097002c27584e909de010c0238a3b15b6337432d4029804a074c27584e90052012c09a84b90676169a025c1d3009500a600584eb09d20cec0478b5114ae337410b8057144d00960e98061004a00a4025c4eb09de00ac025402989d6133426484e9011e14ac118402580c2016c0e9800b09d613b428a802900ce018c010805d057e01e40428025142d021617e82f5144101e627584ed0a2a016c0e980610052019c031802100ba0afc005807905f20bd45b280f301ba045a03cc1d3167e0bfc5a080fd01e5008600584eb09da14545a482f506062cec0108a1880c7002c01f84eb099a132427484ed0676018c59d82fd05f228645a681b5079e114c0f880bf0159019e014806706762d42033c02900b6002c27584ed0a2a2da45a8805d057e2d0c17b82f3144e03cc07e8b728053002c01482f105ca018c5a1402980b6002c01f84e909da1454033807115c200a45138063036a2d0c57c82e1052604cc00ecb73079e037420480db00722de45638a8d023e02141c7801c80e3002c27584ed0a2a2da451382df1686008615f8021010200dc0a1406780160bb417182c900b613ac26684c909de018c50b8ad3168206d406e845315d6299c08b8abd087e04342d2406389da02040e5406180b6002c27584cd099213a4276851500c20afc010805d00c6019c178808100e232dc0da803708a61f0c0f88043066621bc25c837a80e3283c0ec8a0880df163c1ee802c80c3016c005851500c201bc02e806305c6019a037c4eb09d213b403e815d027d019e57081d91629018e56a81d9160d018656981d91609012e27584e909de028a024c4e9094a05ec5bf403f89da05c411c403385ee2d0a012c303167d002e053881100160574404400b80f200944048811001601bc0048075002a075a012c06d10210006000828e803b007410d400f801e012c12a8025007e1f9a007c033031e02cc0078238804b00cc012818f00c2012c12a8063058e0054024808902de057c07f813c80c700544408ca1027901861c6802580ce00fc0c7804b00da095401287f902421fc403a83e7023900fe00a8032804b063c012806700e20054031806100960f9411c83e7023200fc315407180ce009423e818f0672012c065825502ce13c43f8871706ae0ef41068096804b063c0128015005601843b3836900e100960c78025024201b402540b3995e02f41c240258472009442f8855195e048c27e8856804b0f6c0124061847a00ce030803307010186019850f016500ce0308033016700940c783db00c500ce019825301660092019c0250172) (ReplayFast.packedGroup 4 0x88c00c80048007003c00180090bda00741ce870e8013000c11e8009002e163a004c23d000600240098028801308f40124003804e08f400f838107520f24004806f003e003c005828f0042000c10481530dda01ec366402180060082014c3e90281009e11e8087004b07fc037401f8cea00441ee83810792260a001c00303b5002600181ec800f001c004801f00471234001878c800f16a4003801f01b2056c0b580ff000e007c2d480d902ca009c0574007808601cc09480730a0a0ce40038109001e008c2da86cc804701cc282800f003e010403a822d01e9001e282807300160ed405d8171000d007e012801f0a0a00640114025804a028405b802500da02841e48329002e0692012c01f0a0a086403b8120803f027c134801f0bda004404f83db10a9007e00a802b013e21a404f82d3001607cc00f85130bce14d404f82d304720a3c0008209081e0d3c25b88648043000c169828b199e222200fc3a90119007600183d1190a296c032401987ba004600c801109ae026c00cc8510032214c00e82d3109e010c262884c803b003c05480150d610066007802d00ee1b0a009c0030921004600880a710a1004614b80cd002600443ad80f304a602ac361401381422122006c0770019004603b800f0d85003600786cc800b02444c540038006))) (q (ReplayFast.packedGroup 3 0xcc008801b07ba009a001c00f0016000c16980128017001c01080250007000c11c4007802a004a001c00b0026008c006804d0006001a005c00b07d200ba00fc0030471004e009823d00dd004e00c80770025005e007801f002d009611c80410069007e1f48024803300640164013801e007a004c0090022004c1ef8030806b000c00ec01107c20072003c0350015000e0038002806b001c0584033800e031a018c007104100be0038958805b001c3cf402b800e21d2014c00710b9009e0038990804b001c3764021800e1ada00fc0070d9d0076003864e802f001c37a400b800e263a004c00706c219e400f4005800e) (q (ReplayFast.packedGroup 1 0x60038019003a00040018009002d000e04380128003004c00f8239051e0a2c000840f005605c4104800504da0d3c19f8b3905a2000c25a85d11902) (ReplayFast.packedGroup 0 0x1000608e2000c3690001000e1c68001800217b400883db0051))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21962 : (runProg 6 (evenMask 217) (s21962,get4 s21962 0) p21962).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h27 h28 h46 h64 h76 h80 h87 h91 h94 h100 h103 h109 h116 h117 h127 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u39 := (R u103 Z1977 103)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s21962 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5444 u27 27) u91 91) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1145 7),Z5956,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z7392,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,(R (R Z4319 u27 27) u91 91)⟩,⟨⟨(R u7 Z344 7),Z5512,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1612 28),Z6192,(R u28 Z1612 28),(R u28 Z1612 28)⟩,Z2731,Z5026⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z5678 u100 100),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1836,Z6452,Z1836,Z1836⟩,(R u121 Z3058 121),(R (R Z5171 u109 109) u127 127)⟩,⟨⟨(R (R Z942 u3 3) u27 27),Z5776,(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,⟨(R Z2183 u110 110),(R Z6712 u116 116),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3528,(R (R Z5355 u100 100) u109 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5462 u27 27) u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1223,Z6010,Z1223,Z1223⟩,⟨(R u121 Z2547 121),Z7542,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4911⟩,⟨⟨Z459,(R Z5551 u109 109),Z459,Z459⟩,⟨(R u65 Z1701 65),Z6264,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2850 u39 39),(R (R Z5053 u117 117) u127 127)⟩,⟨⟨(R u7 Z716 7),(R Z5700 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1931,Z6516,Z1931,Z1931⟩,Z3317,(R (R Z5215 u27 27) u91 91)⟩,⟨⟨(R u28 Z981 28),Z5796,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2238,(R Z6816 u116 116),Z2238,Z2238⟩,Z3647,(R Z5381 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5478 u27 27) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z1302 28),Z6056,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2632,(R Z7792 u116 116),Z2632,Z2632⟩,(R (R Z4957 u27 27) u91 91)⟩,⟨⟨Z484,(R Z5585 u127 127),Z484,Z484⟩,⟨(R Z1760 u100 100),(R Z6332 u80 80),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R Z2929 u116 116) u128 128),(R (R Z5093 u27 27) u91 91)⟩,⟨⟨(R u65 Z849 65),(R Z5729 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 (R u71 Z2016 71) 103),Z6614,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,Z3373,Z5279⟩,⟨⟨Z1032,(R Z5825 u109 109),Z1032,Z1032⟩,⟨Z2271,(R Z6872 u116 116),Z2271,Z2271⟩,Z3778,Z5401⟩⟩,⟨⟨⟨Z270,(R (R Z5494 u27 27) u91 91),Z270,Z270⟩,⟨(R (R Z1470 u30 30) u61 61),Z6124,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2671,(R Z7832 u116 116),Z2671,Z2671⟩,(R (R Z4994 u100 100) u109 109)⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z5655 u100 100) u109 109),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1820,(R Z6394 u116 116),Z1820,Z1820⟩,(R u121 Z2961 121),(R Z5132 u100 100)⟩,⟨⟨Z901,(R Z5757 u117 117),Z901,Z901⟩,⟨(R u103 Z2058 103),(R Z6668 u116 116),(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z3428,(R (R Z5322 u27 27) u91 91)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z5848 u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7163,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3858,(R (R (R Z5427 u27 27) u91 91) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5448 u27 27) u91 91) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1182,Z5974,Z1182,Z1182⟩,⟨Z2485,(R Z7458 u80 80),Z2485,Z2485⟩,(R (R (R Z4339 u27 27) u91 91) u109 109)⟩,⟨⟨(R u1 Z398 1),(R Z5517 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6216,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R u126 Z2812 126),Z5036⟩,⟨⟨Z654,(R (R Z5684 u100 100) u109 109),Z654,Z654⟩,⟨Z1871,Z6468,Z1871,Z1871⟩,(R (R Z3092 u58 58) u64 64),Z5184⟩,⟨⟨(R (R Z966 u67 67) u87 87),(R Z5783 u117 117),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R Z2188 u110 110),(R Z6729 u116 116),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3564,(R Z5360 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5466 u27 27) u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z6024 u116 116),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7562 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,(R Z4933 u117 117)⟩,⟨⟨(R u76 Z469 76),(R Z5560 u109 109),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1724,Z6278,Z1724,Z1724⟩,Z2884,Z5071⟩,⟨⟨(R u7 Z723 7),(R (R Z5707 u100 100) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1957,Z6532,Z1957,Z1957⟩,Z3321,(R (R Z5220 u27 27) u91 91)⟩,⟨⟨Z986,(R Z5801 u127 127),Z986,Z986⟩,⟨Z2242,(R Z6827 u116 116),Z2242,Z2242⟩,Z3663,Z5387⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),(R (R (R Z5482 u27 27) u91 91) u109 109),(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6074,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2658,(R Z7806 u116 116),Z2658,Z2658⟩,(R (R Z4961 u27 27) u91 91)⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u27 27),(R Z5596 u100 100),(R (R (R Z514 u3 3) u12 12) u27 27),(R (R (R Z514 u3 3) u12 12) u27 27)⟩,⟨Z1765,(R Z6348 u80 80),Z1765,Z1765⟩,(R u121 Z2949 121),(R (R Z5097 u27 27) u91 91)⟩,⟨⟨(R u65 Z856 65),Z5735,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u103 (R u71 Z2022 71) 103),Z6634,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,Z3382,(R (R Z5291 u109 109) u127 127)⟩,⟨⟨Z1049,(R Z5829 u109 109),Z1049,Z1049⟩,⟨(R u76 Z2281 76),(R Z6879 u116 116),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3803,Z5406⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R (R Z5498 u27 27) u91 91) u127 127),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1495 u94 94),Z6144,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2675,Z7843,Z2675,Z2675⟩,(R Z5000 u100 100)⟩,⟨⟨Z599,(R Z5660 u100 100),Z599,Z599⟩,⟨Z1824,Z6416,Z1824,Z1824⟩,(R u126 (R u121 Z2992 121) 126),Z5138⟩,⟨⟨Z905,(R Z5761 u109 109),Z905,Z905⟩,⟨(R (R Z2082 u72 72) u100 100),(R Z6682 u116 116),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,Z3446,(R (R (R Z5326 u27 27) u91 91) u127 127)⟩,⟨⟨Z1114,Z5854,Z1114,Z1114⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z7193 u80 80),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3863,(R (R Z5432 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5452 u27 27) u91 91) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1198,Z5984,Z1198,Z1198⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z7470 u80 80),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z4595⟩,⟨⟨(R u65 Z422 65),(R (R Z5524 u100 100) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1659,Z6232,Z1659,Z1659⟩,(R u126 Z2818 126),Z5042⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z5688 u100 100),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R Z1893 u39 39),Z6480,(R Z1893 u39 39),(R Z1893 u39 39)⟩,(R u126 (R u121 Z3157 121) 126),(R Z5200 u109 109)⟩,⟨⟨Z971,(R Z5788 u127 127),Z971,Z971⟩,⟨Z2210,(R Z6786 u80 80),Z2210,Z2210⟩,Z3591,(R Z5369 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5470 u27 27) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 Z1254 57),Z6036,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2608 u116 116),Z7682,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4947⟩,⟨⟨Z476,(R Z5564 u109 109),Z476,Z476⟩,⟨Z1743,(R Z6296 u80 80),Z1743,Z1743⟩,(R (R Z2899 u54 54) u64 64),(R Z5080 u109 109)⟩,⟨⟨Z811,Z5712,Z811,Z811⟩,⟨(R Z1972 u110 110),Z6584,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3326,(R Z5239 u109 109)⟩,⟨⟨Z997,(R Z5816 u127 127),Z997,Z997⟩,⟨Z2247,Z6859,Z2247,Z2247⟩,Z3718,(R Z5391 u109 109)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z5486 u27 27) u91 91) u109 109),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R u28 Z1407 28),Z6084,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2662 u116 116),(R Z7813 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R (R Z4965 u27 27) u91 91) u127 127)⟩,⟨⟨(R (R Z519 u3 3) u27 27),Z5615,(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨(R (R Z1788 u3 3) u39 39),Z6368,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,(R u121 Z2953 121),(R (R (R Z5101 u27 27) u91 91) u127 127)⟩,⟨⟨Z877,Z5741,Z877,Z877⟩,⟨Z2041,(R Z6646 u116 116),Z2041,Z2041⟩,Z3388,(R (R Z5314 u27 27) u91 91)⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z5834 u109 109) u117 117) u127 127),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R u46 Z2297 46),Z6979,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3826,Z5415⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R (R Z5502 u27 27) u91 91) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1568,(R Z6162 u116 116),Z1568,Z1568⟩,⟨Z2679,(R Z7849 u116 116),Z2679,Z2679⟩,(R Z5008 u117 117)⟩,⟨⟨Z620,(R Z5665 u100 100),Z620,Z620⟩,⟨Z1828,Z6428,Z1828,Z1828⟩,(R u57 Z3019 57),Z5151⟩,⟨⟨Z911,(R Z5765 u109 109),Z911,Z911⟩,⟨(R u121 Z2117 121),Z6692,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3471,Z5343⟩,⟨⟨(R Z1127 u94 94),(R Z5864 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2402,(R Z7285 u116 116),Z2402,Z2402⟩,Z3880,(R (R Z5436 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z5456 u27 27) u91 91) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1206,Z6002,Z1206,Z1206⟩,⟨(R u57 Z2518 57),(R (R Z7484 u80 80) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4707 u127 127)⟩,⟨⟨(R u65 Z430 65),(R Z5538 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1692 65),Z6244,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2827,(R Z5047 u117 117)⟩,⟨⟨(R u7 Z707 7),(R Z5693 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1924,Z6492,Z1924,Z1924⟩,Z3231,(R (R (R Z5210 u27 27) u91 91) u100 100)⟩,⟨⟨(R u28 Z975 28),(R (R Z5792 u109 109) u117 117),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2230,Z6799,Z2230,Z2230⟩,Z3632,(R Z5374 u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5474 u27 27) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1279 121),(R Z6044 u80 80),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2613,Z7729,Z2613,Z2613⟩,(R (R Z4953 u27 27) u91 91)⟩,⟨⟨(R u76 Z480 76),Z5578,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1756,(R Z6308 u80 80),Z1756,Z1756⟩,Z2914,(R (R Z5089 u27 27) u91 91)⟩,⟨⟨(R u65 Z840 65),Z5723,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 (R u71 Z2007 71) 103),Z6600,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,Z3352,Z5270⟩,⟨⟨(R (R Z1018 u92 92) u116 116),(R Z5821 u109 109),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2254,Z6865,Z2254,Z2254⟩,Z3756,(R (R Z5396 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5490 u27 27) u91 91) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),Z6100,(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨Z2667,Z7823,Z2667,Z2667⟩,(R Z4979 u100 100)⟩,⟨⟨(R u76 Z576 76),(R (R Z5628 u109 109) u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1805,Z6380,Z1805,Z1805⟩,(R u121 Z2957 121),(R Z5127 u100 100)⟩,⟨⟨Z892,Z5750,Z892,Z892⟩,⟨(R Z2052 u39 39),Z6656,(R Z2052 u39 39),(R Z2052 u39 39)⟩,Z3415,(R (R Z5318 u27 27) u91 91)⟩,⟨⟨Z1082,(R Z5839 u117 117),Z1082,Z1082⟩,⟨(R Z2321 u61 61),(R (R Z7080 u80 80) u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3830,(R (R Z5421 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5506 u27 27) u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),(R Z6176 u80 80),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127)⟩,Z2683,Z5014⟩,⟨⟨Z631,(R Z5670 u100 100),Z631,Z631⟩,⟨Z1832,(R Z6442 u116 116),Z1832,Z1832⟩,(R u57 Z3030 57),Z5163⟩,⟨⟨Z916,Z5772,Z916,Z916⟩,⟨(R u46 Z2149 46),(R Z6702 u116 116),(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3503,(R Z5348 u117 117)⟩,⟨⟨(R u7 Z1137 7),(R Z5869 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2423 u39 39),(R Z7375 u116 116),(R Z2423 u39 39),(R Z2423 u39 39)⟩,Z3885,(R (R Z5440 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5445 u27 27) u91 91) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1146 7),Z5964,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2454,(R Z7393 u116 116),Z2454,Z2454⟩,(R (R (R Z4323 u27 27) u91 91) u100 100)⟩,⟨⟨Z387,(R Z5513 u109 109),Z387,Z387⟩,⟨Z1614,Z6200,Z1614,Z1614⟩,Z2735,(R Z5029 u109 109)⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R (R Z5680 u100 100) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨Z1837,Z6460,Z1837,Z1837⟩,(R (R Z3069 u91 91) u127 127),Z5178⟩,⟨⟨(R (R Z943 u3 3) u27 27),Z5777,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨(R Z2185 u110 110),Z6723,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3545,(R Z5356 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5463 u27 27) u91 91) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1226,Z6012,Z1226,Z1226⟩,⟨(R u121 Z2548 121),(R Z7550 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4917 u117 117)⟩,⟨⟨(R Z461 u12 12),Z5552,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u65 Z1704 65),Z6268,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u103 Z2857 103),Z5054⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1937,Z6518,Z1937,Z1937⟩,Z3318,(R (R Z5216 u27 27) u91 91)⟩,⟨⟨Z982,(R Z5798 u117 117),Z982,Z982⟩,⟨Z2239,Z6822,Z2239,Z2239⟩,Z3649,(R Z5382 u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5479 u27 27) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6060,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2634,Z7798,Z2634,Z2634⟩,(R (R (R Z4958 u27 27) u91 91) u109 109)⟩,⟨⟨Z485,(R Z5588 u100 100),Z485,Z485⟩,⟨(R Z1761 u100 100),(R Z6334 u80 80),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R Z2930 u116 116) u128 128),(R (R (R Z5094 u27 27) u91 91) u109 109)⟩,⟨⟨(R u65 Z851 65),(R Z5730 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 (R u71 Z2018 71) 103),(R Z6622 u116 116),(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,Z3375,Z5283⟩,⟨⟨Z1038,(R Z5826 u109 109),Z1038,Z1038⟩,⟨(R u76 Z2272 76),Z6874,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3784,(R Z5402 u127 127)⟩⟩,⟨⟨⟨Z290,(R (R (R Z5495 u27 27) u91 91) u117 117),Z290,Z290⟩,⟨(R (R Z1471 u30 30) u61 61),Z6128,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2672,Z7833,Z2672,Z2672⟩,(R Z4995 u100 100)⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R Z5656 u100 100),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨Z1821,Z6400,Z1821,Z1821⟩,(R u121 Z2962 121),(R Z5133 u100 100)⟩,⟨⟨Z902,Z5758,Z902,Z902⟩,⟨(R u103 Z2059 103),Z6672,(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z3441,(R (R (R Z5323 u27 27) u91 91) u117 117)⟩,⟨⟨Z1103,(R (R Z5849 u117 117) u127 127),Z1103,Z1103⟩,⟨(R u62 (R u46 Z2360 46) 62),Z7164,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3859,(R (R Z5429 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5449 u27 27) u91 91) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1193,Z5976,Z1193,Z1193⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R Z7459 u80 80) u116 116),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,(R (R Z4343 u27 27) u91 91)⟩,⟨⟨(R u65 Z415 65),Z5518,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z6224,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,(R u126 Z2813 126),(R Z5038 u117 117)⟩,⟨⟨Z657,(R (R Z5685 u100 100) u109 109),Z657,Z657⟩,⟨Z1876,Z6472,Z1876,Z1876⟩,(R (R (R Z3119 u92 92) u116 116) u128 128),Z5185⟩,⟨⟨(R (R (R Z968 u67 67) u87 87) u91 91),(R Z5784 u117 117),(R (R (R Z968 u67 67) u87 87) u91 91),(R (R (R Z968 u67 67) u87 87) u91 91)⟩,⟨Z2189,Z6757,Z2189,Z2189⟩,Z3581,(R Z5361 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5467 u27 27) u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1233 u72 72) u87 87),Z6026,(R (R Z1233 u72 72) u87 87),(R (R Z1233 u72 72) u87 87)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7630 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,(R (R Z4937 u27 27) u91 91)⟩,⟨⟨(R u76 Z470 76),(R Z5561 u109 109),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1726,Z6284,Z1726,Z1726⟩,Z2885,(R (R Z5073 u27 27) u91 91)⟩,⟨⟨(R u7 Z725 7),(R Z5709 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1963,Z6572,Z1963,Z1963⟩,Z3322,(R (R (R Z5221 u27 27) u91 91) u127 127)⟩,⟨⟨(R u28 Z987 28),Z5805,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2243,Z6856,Z2243,Z2243⟩,Z3689,Z5388⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R (R Z5483 u27 27) u91 91) u109 109),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R Z1339 u94 94),Z6076,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2659,Z7808,Z2659,Z2659⟩,(R (R (R Z4962 u27 27) u91 91) u117 117)⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R Z5600 u109 109),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1773,Z6352,Z1773,Z1773⟩,(R u121 Z2950 121),(R (R (R Z5098 u27 27) u91 91) u117 117)⟩,⟨⟨Z864,Z5736,Z864,Z864⟩,⟨(R u103 (R u71 Z2023 71) 103),Z6636,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,Z3384,Z5298⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R Z5831 u109 109) u127 127),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u76 Z2284 76),(R Z6881 u116 116),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3806,(R Z5408 u117 117)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R (R Z5499 u27 27) u91 91) u117 117),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1498 u94 94),Z6148,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2676,(R Z7844 u116 116),Z2676,Z2676⟩,(R Z5004 u109 109)⟩,⟨⟨Z606,(R Z5661 u100 100),Z606,Z606⟩,⟨Z1825,Z6418,Z1825,Z1825⟩,(R u126 (R u121 Z2996 121) 126),Z5142⟩,⟨⟨Z906,(R Z5762 u109 109),Z906,Z906⟩,⟨(R u57 Z2095 57),(R Z6684 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3447,(R Z5328 u100 100)⟩,⟨⟨Z1115,Z5855,Z1115,Z1115⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z7200 u80 80) u116 116),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3866,(R (R Z5433 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z5453 u27 27) u91 91) u100 100) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1200,Z5988,Z1200,Z1200⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R Z7472 u80 80) u116 116),(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,(R Z4631 u109 109)⟩,⟨⟨(R u65 Z424 65),(R (R Z5528 u100 100) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1663 1),(R Z6234 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2821 u117 117),(R Z5043 u117 117)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z5689 u100 100) u117 117),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R Z1895 u39 39),Z6484,(R Z1895 u39 39),(R Z1895 u39 39)⟩,(R u126 Z3197 126),Z5206⟩,⟨⟨(R u28 Z972 28),(R Z5789 u109 109),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2220,(R Z6788 u80 80),Z2220,Z2220⟩,Z3596,Z5370⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5471 u27 27) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1268 121),Z6038,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2610 u116 116),(R Z7685 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4949⟩,⟨⟨(R u76 Z477 76),(R (R Z5565 u109 109) u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1744,(R Z6300 u80 80),Z1744,Z1744⟩,(R (R Z2900 u54 54) u64 64),Z5082⟩,⟨⟨(R u1 Z814 1),Z5715,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1974 u110 110),Z6588,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3328,(R Z5260 u109 109)⟩,⟨⟨Z999,(R Z5817 u109 109),Z999,Z999⟩,⟨Z2248,(R Z6861 u116 116),Z2248,Z2248⟩,Z3722,(R (R Z5393 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R (R Z5487 u27 27) u91 91) u109 109) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z1409 28),Z6086,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2663 u116 116),Z7816,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4968⟩,⟨⟨(R u76 Z523 76),(R Z5617 u109 109),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1790 u3 3) u39 39),Z6370,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,(R u121 Z2954 121),Z5102⟩,⟨⟨Z879,(R Z5742 u127 127),Z879,Z879⟩,⟨Z2042,(R Z6648 u116 116),Z2042,Z2042⟩,Z3390,(R (R (R Z5315 u27 27) u91 91) u100 100)⟩,⟨⟨Z1076,(R Z5835 u109 109),Z1076,Z1076⟩,⟨(R u46 Z2299 46),(R Z7014 u116 116),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3827,(R (R Z5418 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R (R Z5503 u27 27) u91 91) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1574 u27 27),(R Z6164 u116 116),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2680,(R Z7851 u116 116),Z2680,Z2680⟩,Z5009⟩,⟨⟨Z621,(R Z5666 u100 100),Z621,Z621⟩,⟨Z1829,Z6430,Z1829,Z1829⟩,(R u57 Z3020 57),(R Z5153 u117 117)⟩,⟨⟨Z912,(R Z5766 u109 109),Z912,Z912⟩,⟨(R u121 Z2119 121),(R Z6694 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3498,(R Z5344 u109 109)⟩,⟨⟨(R Z1128 u94 94),Z5866,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2404,(R Z7292 u116 116),Z2404,Z2404⟩,Z3881,(R (R Z5437 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5457 u27 27) u91 91),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1207,Z6004,Z1207,Z1207⟩,⟨(R u121 Z2535 121),(R (R Z7488 u80 80) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4906 u27 27) u91 91)⟩,⟨⟨(R u65 Z431 65),(R Z5541 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1694 65),Z6248,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2830,Z5048⟩,⟨⟨(R u7 Z710 7),(R Z5695 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1925,Z6500,Z1925,Z1925⟩,(R (R Z3232 u61 61) u64 64),(R (R Z5211 u27 27) u91 91)⟩,⟨⟨Z976,(R Z5793 u109 109),Z976,Z976⟩,⟨Z2233,(R Z6804 u116 116),Z2233,Z2233⟩,Z3642,Z5375⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5475 u27 27) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1280 121),Z6046,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2619,(R Z7730 u116 116),Z2619,Z2619⟩,(R (R (R Z4954 u27 27) u91 91) u100 100)⟩,⟨⟨(R u76 Z481 76),(R Z5580 u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1757,(R Z6316 u80 80),Z1757,Z1757⟩,(R (R Z2925 u116 116) u128 128),(R (R (R Z5090 u27 27) u91 91) u100 100)⟩,⟨⟨(R u65 Z843 65),(R Z5725 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 (R u71 Z2010 71) 103),Z6602,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,Z3353,Z5274⟩,⟨⟨(R (R Z1020 u92 92) u116 116),(R (R Z5822 u109 109) u127 127),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2256,(R Z6867 u116 116),Z2256,Z2256⟩,Z3763,Z5397⟩⟩,⟨⟨⟨Z247,(R (R Z5491 u27 27) u91 91),Z247,Z247⟩,⟨(R u28 (R Z1420 u12 12) 28),Z6108,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2668,(R Z7825 u116 116),Z2668,Z2668⟩,(R Z4983 u109 109)⟩,⟨⟨(R u76 Z581 76),(R (R Z5631 u109 109) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u103 Z1808 103),Z6382,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u121 Z2958 121),(R Z5128 u100 100)⟩,⟨⟨Z894,(R Z5753 u109 109),Z894,Z894⟩,⟨(R Z2053 u39 39),Z6658,(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z3422,(R (R (R Z5319 u27 27) u91 91) u109 109)⟩,⟨⟨Z1088,Z5841,Z1088,Z1088⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7115,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3833,(R (R (R Z5423 u27 27) u91 91) u109 109)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R (R Z5507 u27 27) u91 91) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),Z6180,(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127)⟩,Z2684,Z5016⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5672 u100 100) u109 109),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1833,(R Z6444 u116 116),Z1833,Z1833⟩,(R u57 Z3032 57),(R Z5165 u109 109)⟩,⟨⟨(R (R Z938 u3 3) u27 27),(R Z5773 u127 127),(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨Z2151,(R Z6704 u116 116),Z2151,Z2151⟩,Z3505,Z5349⟩,⟨⟨(R u7 Z1139 7),(R (R Z5871 u117 117) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2425 u39 39),Z7385,(R Z2425 u39 39),(R Z2425 u39 39)⟩,Z3886,(R (R Z5441 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z5446 u27 27) u91 91) u100 100) u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1148 7),Z5968,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 Z2456 46),(R (R Z7409 u80 80) u116 116),(R u46 Z2456 46),(R u46 Z2456 46)⟩,(R (R Z4327 u27 27) u91 91)⟩,⟨⟨(R u1 Z389 1),Z5514,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1623 28),Z6208,(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R (R Z2741 u54 54) u61 61),(R (R Z5032 u109 109) u117 117)⟩,⟨⟨Z652,(R (R Z5681 u100 100) u109 109),Z652,Z652⟩,⟨Z1838,Z6462,Z1838,Z1838⟩,Z3071,Z5180⟩,⟨⟨Z947,(R Z5778 u127 127),Z947,Z947⟩,⟨Z2186,Z6725,Z2186,Z2186⟩,Z3546,(R Z5357 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5464 u27 27) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1229 u72 72) u87 87),Z6020,(R (R Z1229 u72 72) u87 87),(R (R Z1229 u72 72) u87 87)⟩,⟨Z2560,Z7557,Z2560,Z2560⟩,Z4919⟩,⟨⟨(R Z462 u12 12),(R Z5558 u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1712,Z6272,Z1712,Z1712⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R Z5058 u27 27) u91 91)⟩,⟨⟨(R u7 Z720 7),(R Z5705 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1953,Z6524,Z1953,Z1953⟩,Z3319,(R (R (R Z5218 u27 27) u91 91) u117 117)⟩,⟨⟨(R u28 Z984 28),Z5799,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2240,Z6823,Z2240,Z2240⟩,Z3651,Z5383⟩⟩,⟨⟨⟨Z141,(R (R (R Z5480 u27 27) u91 91) u127 127),Z141,Z141⟩,⟨Z1322,Z6068,Z1322,Z1322⟩,⟨Z2635,Z7799,Z2635,Z2635⟩,(R (R Z4959 u27 27) u91 91)⟩,⟨⟨Z486,(R (R Z5590 u100 100) u109 109),Z486,Z486⟩,⟨(R Z1762 u100 100),(R Z6340 u80 80),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u57 Z2946 57),(R (R Z5095 u27 27) u91 91)⟩,⟨⟨(R u65 Z853 65),(R (R Z5731 u109 109) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u103 (R u71 Z2019 71) 103),Z6628,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,Z3376,(R Z5284 u127 127)⟩,⟨⟨Z1044,(R (R Z5827 u109 109) u127 127),Z1044,Z1044⟩,⟨(R u76 Z2275 76),(R Z6876 u116 116),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3787,Z5403⟩⟩,⟨⟨⟨Z293,(R (R Z5496 u27 27) u91 91),Z293,Z293⟩,⟨Z1485,Z6136,Z1485,Z1485⟩,⟨Z2673,(R Z7838 u116 116),Z2673,Z2673⟩,(R Z4996 u100 100)⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R Z5657 u100 100),(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨Z1822,Z6404,Z1822,Z1822⟩,(R u121 Z2963 121),(R Z5135 u100 100)⟩,⟨⟨Z903,Z5759,Z903,Z903⟩,⟨(R u103 Z2064 103),Z6674,(R u103 Z2064 103),(R u103 Z2064 103)⟩,Z3443,(R (R Z5324 u27 27) u91 91)⟩,⟨⟨Z1105,(R Z5851 u127 127),Z1105,Z1105⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z7173 u80 80),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3861,(R (R (R Z5430 u27 27) u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R (R (R Z5450 u27 27) u91 91) u100 100) u117 117),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1195,Z5980,Z1195,Z1195⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R Z7466 u80 80) u116 116),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,(R (R Z4347 u27 27) u91 91)⟩,⟨⟨(R u65 Z418 65),Z5519,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z6226 u116 116),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,(R u126 Z2815 126),Z5039⟩,⟨⟨Z663,(R (R (R Z5686 u100 100) u109 109) u127 127),Z663,Z663⟩,⟨Z1879,Z6476,Z1879,Z1879⟩,(R (R Z3120 u92 92) u128 128),Z5190⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),(R (R Z5785 u117 117) u127 127),(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨Z2194,Z6759,Z2194,Z2194⟩,Z3583,(R Z5365 u109 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5468 u27 27) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1235,Z6028,Z1235,Z1235⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7665 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,(R Z4940 u100 100)⟩,⟨⟨Z472,(R (R Z5562 u109 109) u117 117),Z472,Z472⟩,⟨Z1729,(R Z6288 u116 116),Z1729,Z1729⟩,Z2888,(R Z5076 u100 100)⟩,⟨⟨(R Z779 u12 12),Z5710,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1969,Z6576,Z1969,Z1969⟩,Z3323,Z5222⟩,⟨⟨Z989,(R Z5810 u127 127),Z989,Z989⟩,⟨Z2244,Z6857,Z2244,Z2244⟩,Z3690,(R Z5389 u127 127)⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R (R (R Z5484 u27 27) u91 91) u109 109) u117 117),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6080,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R Z2660 u116 116),(R Z7810 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R Z4963 u27 27) u91 91)⟩,⟨⟨(R (R (R Z517 u3 3) u12 12) u27 27),Z5608,(R (R (R Z517 u3 3) u12 12) u27 27),(R (R (R Z517 u3 3) u12 12) u27 27)⟩,⟨Z1779,Z6356,Z1779,Z1779⟩,(R u121 Z2951 121),(R (R Z5099 u27 27) u91 91)⟩,⟨⟨Z873,(R Z5737 u127 127),Z873,Z873⟩,⟨(R u103 Z2024 103),Z6638,(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z3385,Z5301⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R Z5832 u109 109) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u76 Z2287 76),Z6882,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3823,(R Z5411 u127 127)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5500 u27 27) u91 91),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1553,Z6152,Z1553,Z1553⟩,⟨Z2677,Z7847,Z2677,Z2677⟩,Z5006⟩,⟨⟨Z609,(R Z5663 u100 100),Z609,Z609⟩,⟨Z1826,Z6422,Z1826,Z1826⟩,(R u126 (R u121 Z2997 121) 126),Z5146⟩,⟨⟨Z908,(R Z5763 u109 109),Z908,Z908⟩,⟨(R u57 Z2099 57),Z6688,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3469,(R Z5340 u100 100)⟩,⟨⟨(R Z1124 u94 94),(R Z5858 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7273,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3868,(R (R Z5434 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5454 u27 27) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1203,Z5996,Z1203,Z1203⟩,⟨(R u57 Z2509 57),(R Z7479 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4643 u109 109)⟩,⟨⟨(R u65 Z427 65),(R (R Z5531 u100 100) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1672 1),(R Z6236 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2825,Z5045⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5691 u100 100),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1897 u39 39),(R Z6486 u116 116),(R Z1897 u39 39),(R Z1897 u39 39)⟩,(R u126 Z3204 126),(R (R Z5208 u27 27) u91 91)⟩,⟨⟨Z973,(R Z5790 u109 109),Z973,Z973⟩,⟨Z2222,(R (R Z6791 u80 80) u116 116),Z2222,Z2222⟩,Z3610,(R Z5372 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5472 u27 27) u91 91) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1270 121),Z6040,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2611,Z7708,Z2611,Z2611⟩,(R Z4951 u127 127)⟩,⟨⟨(R u76 Z478 76),(R Z5571 u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1746,(R Z6304 u80 80),Z1746,Z1746⟩,(R (R Z2902 u54 54) u64 64),Z5085⟩,⟨⟨(R u1 Z817 1),(R Z5717 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1975 u110 110),Z6592,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3335,Z5268⟩,⟨⟨Z1002,(R (R Z5819 u109 109) u117 117),Z1002,Z1002⟩,⟨Z2250,Z6863,Z2250,Z2250⟩,Z3735,(R Z5394 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5488 u27 27) u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z1412 28),Z6092,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2664 u116 116),(R Z7817 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4971 u109 109)⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u91 91),(R Z5625 u109 109),(R (R (R Z545 u67 67) u79 79) u91 91),(R (R (R Z545 u67 67) u79 79) u91 91)⟩,⟨(R (R Z1791 u3 3) u39 39),Z6374,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,(R u121 Z2955 121),Z5105⟩,⟨⟨Z882,Z5744,Z882,Z882⟩,⟨Z2044,Z6650,Z2044,Z2044⟩,Z3412,(R (R Z5316 u27 27) u91 91)⟩,⟨⟨Z1077,(R (R Z5836 u109 109) u127 127),Z1077,Z1077⟩,⟨(R u46 Z2304 46),Z7024,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3828,(R (R (R Z5419 u27 27) u91 91) u100 100)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R (R Z5504 u27 27) u91 91) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),Z6168,(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,⟨Z2681,(R Z7852 u116 116),Z2681,Z2681⟩,Z5010⟩,⟨⟨Z623,(R Z5667 u100 100),Z623,Z623⟩,⟨Z1830,Z6432,Z1830,Z1830⟩,(R u57 Z3021 57),Z5155⟩,⟨⟨Z913,(R (R Z5767 u109 109) u127 127),Z913,Z913⟩,⟨(R u121 Z2123 121),(R Z6696 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3500,Z5345⟩,⟨⟨(R u7 Z1132 7),(R Z5867 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2407,(R Z7298 u80 80),Z2407,Z2407⟩,Z3882,(R (R Z5438 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5459 u27 27) u91 91),Z35,Z35⟩,⟨Z1219,Z6006,Z1219,Z1219⟩,⟨(R u121 Z2541 121),(R Z7499 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4909 u100 100)⟩,⟨⟨Z436,(R Z5543 u109 109),Z436,Z436⟩,⟨(R u65 Z1695 65),Z6252,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2836,(R Z5051 u117 117)⟩,⟨⟨(R u7 Z713 7),(R Z5696 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u46 Z1926 46),Z6508,(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R (R Z3233 u61 61) u64 64),(R (R Z5212 u27 27) u91 91)⟩,⟨⟨(R u28 Z978 28),(R Z5794 u109 109),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2236,Z6811,Z2236,Z2236⟩,Z3644,Z5379⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5476 u27 27) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1288,Z6048,Z1288,Z1288⟩,⟨Z2620,Z7782,Z2620,Z2620⟩,(R (R Z4955 u27 27) u91 91)⟩,⟨⟨(R u76 Z482 76),(R Z5581 u117 117),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1758,(R Z6318 u80 80),Z1758,Z1758⟩,(R (R Z2926 u116 116) u128 128),(R (R Z5091 u27 27) u91 91)⟩,⟨⟨(R u65 Z845 65),(R Z5726 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 (R u71 Z2012 71) 103),Z6604,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,Z3357,(R Z5276 u127 127)⟩,⟨⟨Z1023,(R Z5823 u109 109),Z1023,Z1023⟩,⟨Z2259,Z6868,Z2259,Z2259⟩,Z3775,(R Z5399 u117 117)⟩⟩,⟨⟨⟨Z268,(R (R Z5492 u27 27) u91 91),Z268,Z268⟩,⟨Z1461,(R Z6112 u80 80),Z1461,Z1461⟩,⟨Z2669,Z7827,Z2669,Z2669⟩,(R Z4991 u100 100)⟩,⟨⟨(R u76 Z587 76),Z5636,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1815 u67 67) u100 100),Z6384,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R u121 Z2959 121),(R Z5129 u100 100)⟩,⟨⟨Z897,Z5754,Z897,Z897⟩,⟨(R Z2054 u39 39),Z6664,(R Z2054 u39 39),(R Z2054 u39 39)⟩,Z3425,(R (R Z5320 u27 27) u91 91)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5842 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z7148,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3835,(R (R Z5425 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R (R Z5508 u27 27) u91 91) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1606,Z6184,Z1606,Z1606⟩,Z2685,(R Z5017 u117 117)⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R Z5673 u100 100),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨Z1834,Z6446,Z1834,Z1834⟩,(R u121 Z3046 121),(R Z5166 u109 109)⟩,⟨⟨(R Z940 u3 3),Z5774,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z2164,Z6708,Z2164,Z2164⟩,Z3519,(R Z5353 u100 100)⟩,⟨⟨(R u7 Z1141 7),(R Z5872 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2427 u39 39),Z7388,(R Z2427 u39 39),(R Z2427 u39 39)⟩,(R (R Z4131 u27 27) u91 91),(R (R (R Z5442 u27 27) u91 91) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5447 u27 27) u91 91) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1149 7),(R Z5972 u80 80),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2463,(R (R Z7421 u80 80) u116 116),Z2463,Z2463⟩,(R (R Z4331 u27 27) u91 91)⟩,⟨⟨(R u1 Z392 1),Z5516,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z6212,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,(R u126 Z2809 126),(R Z5034 u109 109)⟩,⟨⟨Z653,(R (R (R Z5683 u100 100) u109 109) u117 117),Z653,Z653⟩,⟨Z1839,Z6466,Z1839,Z1839⟩,(R u28 Z3091 28),Z5181⟩,⟨⟨(R (R (R Z964 u67 67) u87 87) u91 91),(R Z5779 u117 117),(R (R (R Z964 u67 67) u87 87) u91 91),(R (R (R Z964 u67 67) u87 87) u91 91)⟩,⟨(R Z2187 u110 110),Z6726,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3550,(R Z5358 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5465 u27 27) u91 91) u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1231 u72 72) u87 87),(R Z6022 u116 116),(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨Z2576,(R Z7559 u116 116),Z2576,Z2576⟩,Z4932⟩,⟨⟨(R u76 Z467 76),(R Z5559 u109 109),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1723,Z6276,Z1723,Z1723⟩,Z2878,Z5063⟩,⟨⟨(R u7 Z722 7),(R (R Z5706 u100 100) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1954,(R Z6526 u116 116),Z1954,Z1954⟩,Z3320,(R (R Z5219 u27 27) u91 91)⟩,⟨⟨(R u28 Z985 28),Z5800,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2241,Z6824,Z2241,Z2241⟩,Z3658,Z5384⟩⟩,⟨⟨⟨Z160,(R (R (R Z5481 u27 27) u91 91) u109 109),Z160,Z160⟩,⟨(R (R Z1336 u92 92) u94 94),Z6070,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2655,(R Z7801 u116 116),Z2655,Z2655⟩,(R (R Z4960 u27 27) u91 91)⟩,⟨⟨Z491,(R Z5591 u100 100),Z491,Z491⟩,⟨(R Z1764 u100 100),(R (R Z6342 u80 80) u116 116),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5096 u27 27) u91 91)⟩,⟨⟨(R u65 Z854 65),Z5732,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u103 (R u71 Z2021 71) 103),Z6632,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,Z3378,(R Z5285 u109 109)⟩,⟨⟨Z1047,(R (R Z5828 u109 109) u117 117),Z1047,Z1047⟩,⟨(R u76 Z2278 76),Z6877,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3789,Z5405⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5497 u27 27) u91 91),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1487,Z6138,Z1487,Z1487⟩,⟨Z2674,(R Z7840 u116 116),Z2674,Z2674⟩,(R Z4997 u100 100)⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R Z5658 u100 100),(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨Z1823,Z6408,Z1823,Z1823⟩,(R u121 Z2964 121),(R Z5136 u100 100)⟩,⟨⟨Z904,(R Z5760 u127 127),Z904,Z904⟩,⟨Z2070,Z6680,Z2070,Z2070⟩,Z3445,(R (R Z5325 u27 27) u91 91)⟩,⟨⟨Z1108,(R Z5852 u127 127),Z1108,Z1108⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7179,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3862,(R (R (R Z5431 u27 27) u91 91) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5451 u27 27) u91 91) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1197,Z5982,Z1197,Z1197⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),(R Z7469 u80 80),(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,(R (R Z4363 u27 27) u91 91)⟩,⟨⟨(R u65 Z421 65),(R Z5520 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z6228 u116 116),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,(R u126 Z2816 126),Z5040⟩,⟨⟨Z683,(R Z5687 u100 100),Z683,Z683⟩,⟨Z1888,Z6478,Z1888,Z1888⟩,(R (R (R Z3123 u92 92) u116 116) u128 128),Z5198⟩,⟨⟨Z970,Z5786,Z970,Z970⟩,⟨Z2207,(R Z6762 u116 116),Z2207,Z2207⟩,Z3585,Z5366⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5469 u27 27) u91 91) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 Z1242 57),Z6032,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2607 u116 116),(R Z7671 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4946⟩,⟨⟨Z473,(R Z5563 u109 109),Z473,Z473⟩,⟨Z1734,Z6292,Z1734,Z1734⟩,Z2897,Z5079⟩,⟨⟨(R Z783 u12 12),Z5711,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1971 u110 110),Z6580,(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3325,(R Z5227 u109 109)⟩,⟨⟨(R u28 Z990 28),(R Z5815 u127 127),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2245,Z6858,Z2245,Z2245⟩,Z3691,(R Z5390 u109 109)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R (R Z5485 u27 27) u91 91) u109 109),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u28 Z1405 28),Z6082,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R Z2661 u116 116),Z7812,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4964 u27 27) u91 91)⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u27 27),Z5610,(R (R (R Z518 u3 3) u12 12) u27 27),(R (R (R Z518 u3 3) u12 12) u27 27)⟩,⟨(R (R Z1787 u3 3) u39 39),Z6360,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,(R u121 Z2952 121),(R (R Z5100 u27 27) u91 91)⟩,⟨⟨Z875,Z5738,Z875,Z875⟩,⟨Z2030,Z6644,Z2030,Z2030⟩,Z3386,(R Z5307 u117 117)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R (R Z5833 u109 109) u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R Z2289 u100 100),(R Z6883 u116 116),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3824,(R Z5412 u117 117)⟩⟩,⟨⟨⟨(R (R u7 (R Z317 u3 3) 7) u39 39),(R (R Z5501 u27 27) u91 91),(R (R u7 (R Z317 u3 3) 7) u39 39),(R (R u7 (R Z317 u3 3) 7) u39 39)⟩,⟨Z1557,Z6154,Z1557,Z1557⟩,⟨Z2678,(R Z7848 u116 116),Z2678,Z2678⟩,Z5007⟩,⟨⟨Z615,(R (R Z5664 u100 100) u109 109),Z615,Z615⟩,⟨Z1827,Z6424,Z1827,Z1827⟩,(R u126 (R u121 Z2998 121) 126),Z5148⟩,⟨⟨Z910,(R (R Z5764 u109 109) u117 117),Z910,Z910⟩,⟨(R u121 Z2112 121),Z6690,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3470,Z5342⟩,⟨⟨(R Z1126 u94 94),Z5860,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2401,(R Z7276 u116 116),Z2401,Z2401⟩,Z3875,(R (R (R Z5435 u27 27) u91 91) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5455 u27 27) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1205,Z5998,Z1205,Z1205⟩,⟨(R u57 Z2512 57),(R (R Z7481 u80 80) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4667⟩,⟨⟨(R u65 Z428 65),Z5537,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1689 65),Z6240,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2826,(R Z5046 u127 127)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R Z5692 u100 100) u127 127),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R Z6488 u116 116),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R Z5209 u27 27) u91 91)⟩,⟨⟨Z974,(R Z5791 u109 109),Z974,Z974⟩,⟨Z2224,Z6793,Z2224,Z2224⟩,Z3620,Z5373⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5473 u27 27) u91 91) u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1271 121),(R Z6042 u80 80),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2612 u116 116),(R Z7728 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R (R Z4952 u27 27) u91 91)⟩,⟨⟨(R u76 Z479 76),(R Z5577 u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1755,(R Z6306 u80 80),Z1755,Z1755⟩,(R (R Z2904 u54 54) u64 64),Z5086⟩,⟨⟨(R u1 Z823 1),Z5718,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1976 u110 110),(R Z6596 u116 116),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3351,(R Z5269 u109 109)⟩,⟨⟨Z1008,(R Z5820 u109 109),Z1008,Z1008⟩,⟨Z2253,Z6864,Z2253,Z2253⟩,Z3754,(R Z5395 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5489 u27 27) u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),(R Z6094 u116 116),(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨Z2665,(R Z7821 u116 116),Z2665,Z2665⟩,(R Z4975 u117 117)⟩,⟨⟨(R u76 Z574 76),(R Z5627 u109 109),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u103 Z1803 103),Z6376,(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u121 Z2956 121),(R Z5107 u109 109)⟩,⟨⟨Z884,(R Z5746 u127 127),Z884,Z884⟩,⟨Z2047,Z6652,Z2047,Z2047⟩,Z3413,(R (R Z5317 u27 27) u91 91)⟩,⟨⟨Z1079,(R (R Z5837 u109 109) u127 127),Z1079,Z1079⟩,⟨Z2310,Z7028,Z2310,Z2310⟩,Z3829,(R (R Z5420 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R (R (R Z5505 u27 27) u91 91) u117 117) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),Z6172,(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,Z2682,(R Z5013 u109 109)⟩,⟨⟨Z625,(R Z5669 u100 100),Z625,Z625⟩,⟨Z1831,Z6440,Z1831,Z1831⟩,(R u57 Z3029 57),(R Z5157 u109 109)⟩,⟨⟨Z915,(R Z5770 u117 117),Z915,Z915⟩,⟨Z2136,Z6698,Z2136,Z2136⟩,Z3501,Z5347⟩,⟨⟨(R u7 Z1135 7),(R Z5868 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2413,Z7340,Z2413,Z2413⟩,Z3884,(R (R (R Z5439 u27 27) u91 91) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z5460 u27 27) u91 91) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1221,Z6008,Z1221,Z1221⟩,⟨(R u121 Z2542 121),Z7503,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4910⟩,⟨⟨Z440,Z5544,Z440,Z440⟩,⟨(R u65 Z1700 65),Z6260,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2849 u39 39),(R Z5052 u117 117)⟩,⟨⟨(R u7 Z714 7),(R Z5699 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1928,Z6512,Z1928,Z1928⟩,(R (R Z3234 u61 61) u64 64),(R (R (R Z5214 u27 27) u91 91) u109 109)⟩,⟨⟨(R u28 Z979 28),(R (R Z5795 u109 109) u127 127),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2237,Z6813,Z2237,Z2237⟩,Z3645,Z5380⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5477 u27 27) u91 91) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z1290 28),Z6052,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2623,Z7791,Z2623,Z2623⟩,(R (R Z4956 u27 27) u91 91)⟩,⟨⟨Z483,(R (R Z5583 u117 117) u127 127),Z483,Z483⟩,⟨(R Z1759 u100 100),(R Z6328 u80 80),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R Z2928 u128 128),(R (R Z5092 u27 27) u91 91)⟩,⟨⟨(R u65 Z847 65),(R (R Z5728 u109 109) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u103 (R u71 Z2013 71) 103),Z6610,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,Z3372,(R Z5277 u109 109)⟩,⟨⟨Z1025,(R (R Z5824 u109 109) u117 117),Z1025,Z1025⟩,⟨Z2269,Z6869,Z2269,Z2269⟩,Z3776,Z5400⟩⟩,⟨⟨⟨Z269,(R (R (R Z5493 u27 27) u91 91) u127 127),Z269,Z269⟩,⟨(R (R Z1469 u30 30) u61 61),Z6120,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2670,(R Z7828 u116 116),Z2670,Z2670⟩,(R Z4992 u100 100)⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),(R Z5653 u100 100),(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨Z1819,Z6392,Z1819,Z1819⟩,(R u121 Z2960 121),(R (R Z5130 u100 100) u109 109)⟩,⟨⟨Z899,Z5755,Z899,Z899⟩,⟨(R Z2055 u39 39),(R Z6666 u116 116),(R Z2055 u39 39),(R Z2055 u39 39)⟩,Z3427,(R (R Z5321 u27 27) u91 91)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5847 u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z7160,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3854,(R (R Z5426 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z5509 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1611 28),Z6188,(R u28 Z1611 28),(R u28 Z1611 28)⟩,Z2686,Z5019⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R Z5674 u100 100),(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨Z1835,Z6448,Z1835,Z1835⟩,(R u121 Z3047 121),(R Z5170 u109 109)⟩,⟨⟨(R (R Z941 u3 3) u27 27),(R Z5775 u117 117),(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,⟨Z2177,(R Z6710 u116 116),Z2177,Z2177⟩,Z3524,(R Z5354 u100 100)⟩,⟨⟨(R u7 Z1143 7),Z5954,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u103 Z2432 103),Z7389,(R u103 Z2432 103),(R u103 Z2432 103)⟩,(R (R Z4255 u27 27) u91 91),(R (R (R Z5443 u27 27) u91 91) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21962 ok21962)
