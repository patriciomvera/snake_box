import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s12212 : Store4 := (node (node (node (node (node (lf 155653) (lf 869298094524989600) (lf 3350935) (lf 104465954013220)) (node (lf 5704491029) (lf 1098997070630109332) (lf 8412580074508629049372) (lf 5704491029)) (node (lf 12953329823) (lf 1908841) (lf 128657088397396) (lf 12953329823)) (node (lf 7449468967) (lf 136905775456473) (lf 7969885227341442498568) (lf 7449468967))) (node (node (lf 2483134469) (lf 15369543875) (lf 3490145) (lf 1044939578295517222)) (node (lf 12416458903) (lf 14094516378) (lf 126456051843126) (lf 12416458903)) (node (lf 1351717) (lf 130857656139978) (lf 1103500665894404116) (lf 1351717)) (node (lf 12282388643) (lf 3514795) (lf 8781316788803793485836) (lf 12282388643))) (node (node (lf 1155085) (lf 7047012361) (lf 3506553) (lf 1044942878038360132)) (node (lf 972865490509791368) (lf 15772475619) (lf 126459138850916) (lf 972865490509791368)) (node (lf 100067236438178) (lf 15973810352) (lf 134705745166440) (lf 100067236438178)) (node (lf 9076653869361651925142) (lf 3326223) (lf 828747003763834900) (lf 9076653869361651925142))) (node (node (lf 3288604689) (lf 1728595) (lf 100066027552796) (lf 8560262135479863541828)) (node (lf 103914386186389) (lf 1099005867797004452) (lf 128654404042796) (lf 103914386186389)) (node (lf 59926672416805) (lf 2007269) (lf 5903651732698609958920) (lf 59926672416805)) (node (lf 106115691372719) (lf 3178801) (lf 1044936278686892054) (lf 106115691372719)))) (node (node (node (lf 1204357) (lf 5033746499) (lf 3506497) (lf 1071957877390688292)) (node (lf 14295474325) (lf 1777753) (lf 8634112140179386712092) (lf 14295474325)) (node (lf 2885984291) (lf 8121032805) (lf 136355146301546) (lf 2885984291)) (node (lf 11745452199) (lf 1121531563521933496) (lf 5903624713299868942348) (lf 11745452199))) (node (node (lf 10000343173) (lf 15369543813) (lf 3457381) (lf 104465954111536)) (node (lf 14564139159) (lf 761945) (lf 126456722931776) (lf 14564139159)) (node (lf 125905692565667) (lf 7315742765) (lf 1103489671180615706) (lf 125905692565667)) (node (lf 2523156) (lf 3211529) (lf 7305604284502109274124) (lf 2523156))) (node (node (lf 95118293049477) (lf 7047159817) (lf 3375485) (lf 1071975470918910040)) (node (lf 972878685320413320) (lf 8634112179769926238370) (lf 136355146301546) (lf 972878685320413320)) (node (lf 1400875) (lf 2023669) (lf 1103509465208782916) (lf 1400875)) (node (lf 12953526455) (lf 3277079) (lf 828750302298767380) (lf 12953526455))) (node (node (lf 1812127763) (lf 14295916691) (lf 126454307012636) (lf 1812127763)) (node (lf 720662262378037388) (lf 61029942616135) (lf 116560447045686) (lf 720662262378037388)) (node (lf 97318390243469) (lf 8121147447) (lf 7969786148149640167432) (lf 97318390243469)) (node (lf 105565935485086) (lf 3391797) (lf 7231844337501482516506) (lf 105565935485086)))) (node (node (node (lf 1597587) (lf 15235326147) (lf 3260743) (lf 882806693175001126)) (node (lf 152835740327954) (lf 991321) (lf 1409068) (lf 152835740327954)) (node (lf 12013838499) (lf 16712016101) (lf 1103489669972656136) (lf 12013838499)) (node (lf 16040452263) (lf 25502253148) (lf 6493920523659648335884) (lf 16040452263))) (node (node (lf 11074117765) (lf 15436669122) (lf 3482023) (lf 107764891713604)) (node (lf 12416360585) (lf 1859683) (lf 125358553464916) (lf 12416360585)) (node (lf 125355399856260) (lf 7449927727) (lf 134702523777060) (lf 125355399856260)) (node (lf 170432221601830) (lf 3195149) (lf 7305631306099873546252) (lf 170432221601830))) (node (node (lf 18119770128) (lf 181426532737090) (lf 3473789) (lf 972886383914582086)) (node (lf 10537361555) (lf 13134568226422340206660) (lf 7822284272944942678060) (lf 10537361555)) (node (lf 129204227498147) (lf 2023651) (lf 1103509466550960216) (lf 129204227498147)) (node (lf 136352328261814) (lf 3375389) (lf 7969714097152671875092) (lf 136352328261814))) (node (node (lf 14161191059) (lf 46734814781461) (lf 7084324429206577840156) (lf 14161191059)) (node (lf 10805829787) (lf 131407277777095) (lf 128655075131446) (lf 10805829787)) (node (lf 846773498580123788) (lf 16712130743) (lf 891813890416492552) (lf 846773498580123788)) (node (lf 21475368992) (lf 3522869) (lf 828753601639006240) (lf 21475368992)))) (node (node (node (lf 1409359877) (lf 15235375299) (lf 3195211) (lf 1044936279760633894)) (node (lf 12282224791) (lf 1720522) (lf 136350985551916) (lf 12282224791)) (node (lf 15235080355) (lf 61030076604459) (lf 134702523580428) (lf 15235080355)) (node (lf 11879702701) (lf 3260675) (lf 7305577262904345001996) (lf 11879702701))) (node (node (lf 13221798021) (lf 7047012421) (lf 3375481) (lf 127556101013608)) (node (lf 14563942537) (lf 15504023779) (lf 1867876) (lf 14563942537)) (node (lf 1324114368627269666) (lf 131407344877742) (lf 1103509463463952426) (lf 1324114368627269666)) (node (lf 105015642841239) (lf 3211535) (lf 828759097855049740) (lf 105015642841239))) (node (node (lf 2214731789) (lf 1663173) (lf 3383707) (lf 1071975471321563224)) (node (lf 18143888236557) (lf 128108474425541) (lf 8412670155297269645356) (lf 18143888236557)) (node (lf 26941055131685) (lf 1859763) (lf 828739306377019400) (lf 26941055131685)) (node (lf 12953559213) (lf 3309863) (lf 891813891221798932) (lf 12953559213))) (node (node (lf 12013756563) (lf 119311307530437) (lf 7822239228152575868956) (lf 12013756563)) (node (lf 12819095703) (lf 9076870068535266394278) (lf 128655746220096) (lf 12819095703)) (node (lf 3288719403) (lf 1693419988264484952) (lf 891817188951375880) (lf 3288719403)) (node (lf 869299194305118384) (lf 3522871) (lf 1044939577892864032) (lf 869299194305118384))))) (node (node (node (node (lf 286725) (lf 4765294659) (lf 3375425) (lf 882806693040783396)) (node (lf 14295408787) (lf 9002984002601856041108) (lf 116558702215196) (lf 14295408787)) (node (lf 12953329821) (lf 66527500755045) (lf 136353669906516) (lf 12953329821)) (node (lf 11879702699) (lf 136905775456441) (lf 8560262102494514708488) (lf 11879702699))) (node (node (lf 4630618117) (lf 125908377182403) (lf 3514795) (lf 1071961176059789350)) (node (lf 14563942551) (lf 761941) (lf 116561118134336) (lf 14563942551)) (node (lf 6778298403) (lf 130857656139946) (lf 1103509461987557396) (lf 6778298403)) (node (lf 12282388627) (lf 3547567) (lf 828747003226963980) (lf 12282388627))) (node (node (lf 9887652997286160605188) (lf 7047159877) (lf 3539321) (lf 972886383511928902)) (node (lf 972878685320429716) (lf 15504007363) (lf 128658162139236) (lf 972878685320429716)) (node (lf 126455515504802) (lf 974931) (lf 134703329296452) (lf 126455515504802)) (node (lf 9076626847213796245654) (lf 3162391) (lf 855768601528057876) (lf 9076626847213796245654))) (node (node (lf 1543675923) (lf 5704933443) (lf 116558702215196) (lf 8560262136579375169606)) (node (lf 103914386186381) (lf 1099004218327990436) (lf 136350985551916) (lf 103914386186381)) (node (lf 97318390292645) (lf 2007253) (lf 828752500516749320) (lf 97318390292645)) (node (lf 106115691372703) (lf 3211569) (lf 972881983183716374) (lf 106115691372703)))) (node (node (node (lf 1335429) (lf 13356277955) (lf 3522881) (lf 972881984123240484)) (node (lf 14295408773) (lf 729173) (lf 100067101294636) (lf 14295408773)) (node (lf 2886000675) (lf 15638257893) (lf 1103464381204840456) (lf 2886000675)) (node (lf 12819226795) (lf 1121531563521802424) (lf 6051198665889813790732) (lf 12819226795))) (node (node (lf 11074084997) (lf 1026937276495052932) (lf 3391851) (lf 1044936280431722544)) (node (lf 10805747849) (lf 761889) (lf 128655746220096) (lf 10805747849)) (node (lf 125905692565637) (lf 7315693613) (lf 134702523744288) (lf 125905692565637)) (node (lf 20669825044) (lf 3227913) (lf 828750301761896460) (lf 20669825044))) (node (node (lf 10537246853) (lf 1477237857080344584) (lf 3391869) (lf 891820491110137924)) (node (lf 1269787) (lf 1876069) (lf 7084369473998944649260) (lf 1269787)) (node (lf 7181017131) (lf 2007267) (lf 1103500669249847366) (lf 7181017131)) (node (lf 136902151184567) (lf 3293463) (lf 855771900062990356) (lf 136902151184567))) (node (node (lf 10134659219) (lf 1728707) (lf 128653330300956) (lf 10134659219)) (node (lf 846764701413228684) (lf 61029942616103) (lf 8412670160794827784246) (lf 846764701413228684)) (node (lf 103915460010125) (lf 974951) (lf 8560081958509419560968) (lf 103915460010125)) (node (lf 105015575691422) (lf 3424565) (lf 7305631313796454940698) (lf 105015575691422)))) (node (node (node (lf 1597603) (lf 13624729795) (lf 3293511) (lf 891813892429758502)) (node (lf 18656452626) (lf 16711885013) (lf 125355869110316) (lf 18656452626)) (node (lf 15235063971) (lf 136355080093924) (lf 1103490769484300296) (lf 15235063971)) (node (lf 16040583343) (lf 2007229) (lf 828743704692031500) (lf 16040583343))) (node (node (lf 13221601413) (lf 1884359) (lf 3359091) (lf 108864403341382)) (node (lf 14563844233) (lf 6913040483) (lf 126458065109076) (lf 14563844233)) (node (lf 125355869642884) (lf 1648378493627318318) (lf 1103500666968145956) (lf 125355869642884)) (node (lf 170432221601814) (lf 3244301) (lf 828752500785184780) (lf 170432221601814))) (node (node (lf 1433759) (lf 181426532737090) (lf 3506557) (lf 1044943977952641094)) (node (lf 86871888846994) (lf 13134568226422340206628) (lf 8412580083304722071596) (lf 86871888846994)) (node (lf 95669055742114) (lf 2023635) (lf 5460866824533992112136) (lf 95669055742114)) (node (lf 2572330) (lf 3490077) (lf 828753600833699860) (lf 2572330))) (node (node (lf 10403111059) (lf 12544200349672429731908) (lf 8412490002516081475612) (lf 10403111059)) (node (lf 12819112095) (lf 131407277777063) (lf 116561118134336) (lf 12819112095)) (node (lf 846771849111306380) (lf 16577781943) (lf 972878683709308936) (lf 846771849111306380)) (node (lf 175926222913568) (lf 3359031) (lf 104465953980448) (lf 175926222913568)))) (node (node (node (lf 2483101701) (lf 1613893) (lf 3490133) (lf 1071957877524906022)) (node (lf 100066162565266) (lf 1720474) (lf 116560447045686) (lf 100066162565266)) (node (lf 12013887651) (lf 13355938164705535475786) (lf 1103500665357533196) (lf 12013887651)) (node (lf 12953460911) (lf 3285391) (lf 7453151215494289850380) (lf 12953460911))) (node (node (lf 1122313) (lf 4765294601) (lf 3408249) (lf 130854635896942)) (node (lf 14564139169) (lf 15772459235) (lf 1884262) (lf 14564139169)) (node (lf 100617059360931) (lf 1958121) (lf 134703329247300) (lf 100617059360931)) (node (lf 105015642742935) (lf 3244303) (lf 104465953816588) (lf 105015642742935))) (node (node (lf 3288473613) (lf 1663117) (lf 3408255) (lf 1071984267414585448)) (node (lf 15944730714125) (lf 125909316706469) (lf 8634031084182186917932) (lf 15944730714125)) (node (lf 26941055131661) (lf 1728691) (lf 5682263782215928414216) (lf 26941055131661)) (node (lf 12953559197) (lf 3326247) (lf 1044936278552674324) (lf 12953559197))) (node (node (lf 14161240211) (lf 117112149942421) (lf 100066027552796) (lf 14161240211)) (node (lf 1318945) (lf 8781695141208057757862) (lf 136352327729216) (lf 1318945)) (node (lf 3288719399) (lf 206716307161192) (lf 972881982244192264) (lf 3288719399)) (node (lf 869299194305118368) (lf 3359035) (lf 828753601907441700) (lf 869299194305118368))))) (node (node (node (node (lf 286739) (lf 5033730115) (lf 3408193) (lf 891813892295540772)) (node (lf 117108525670547) (lf 1098995421161226388) (lf 125354795368476) (lf 117108525670547)) (node (lf 105563922088092) (lf 7047274597) (lf 8634103163766457532500) (lf 105563922088092)) (node (lf 11879702695) (lf 136904835801273) (lf 5534689831825006821388) (lf 11879702695))) (node (node (lf 4630814725) (lf 15369674949) (lf 3391845) (lf 828759099868315690)) (node (lf 12416376969) (lf 761885) (lf 1572928) (lf 12416376969)) (node (lf 6778363941) (lf 129207784521898) (lf 1103500666028621846) (lf 6778363941)) (node (lf 100067571941522) (lf 3383707) (lf 855768600991186956) (lf 100067571941522))) (node (node (lf 1206980094371930116) (lf 5973254153) (lf 3187075) (lf 1044943977549987910)) (node (lf 972878684649324680) (lf 15504007331) (lf 136354743648356) (lf 972878684649324680)) (node (lf 126456052375714) (lf 811091) (lf 1103490773510832196) (lf 126456052375714)) (node (lf 9076653869361651826838) (lf 3211543) (lf 7231817312605183361044) (lf 9076653869361651826838))) (node (node (lf 1812111379) (lf 1745107) (lf 1277980) (lf 1812111379)) (node (lf 103914654638221) (lf 1099005867796758692) (lf 8634112148975479734316) (lf 103914654638221)) (node (lf 97318390292621) (lf 991351) (lf 828753600028393480) (lf 97318390292621)) (node (lf 105565935550638) (lf 3309873) (lf 828750302701420570) (lf 105565935550638)))) (node (node (node (lf 1597573) (lf 13624713411) (lf 3547567) (lf 828759099599880230)) (node (lf 117108525670533) (lf 8120901717) (lf 105564659515436) (lf 117108525670533)) (node (lf 11208532131) (lf 136904835916005) (lf 1103472077786349576) (lf 11208532131)) (node (lf 16040452267) (lf 1121530463204868280) (lf 6124985642184786214924) (lf 16040452267))) (node (node (lf 13221568645) (lf 179227241013314) (lf 3285391) (lf 1071957878195994672)) (node (lf 12416458901) (lf 729121) (lf 136352327729216) (lf 12416458901)) (node (lf 94569074278532) (lf 1957999) (lf 1103500666699710496) (lf 94569074278532)) (node (lf 20669825044) (lf 3293449) (lf 855771899526119436) (lf 20669825044))) (node (node (lf 11611119757) (lf 1663051) (lf 3416479) (lf 972885284402954308)) (node (lf 155033018785810) (lf 59930430971973) (lf 100067101294636) (lf 155033018785810)) (node (lf 10994736874783114616866) (lf 2007251) (lf 1103509465343000646) (lf 10994736874783114616866)) (node (lf 16711622839) (lf 3195163) (lf 7231844334202947633172) (lf 16711622839))) (node (node (lf 10403094675) (lf 1728659) (lf 136349911810076) (lf 10403094675)) (node (lf 846763051944411276) (lf 57731273252903) (lf 8634031089679745056822) (lf 846763051944411276)) (node (lf 846773498580123812) (lf 974903) (lf 104465953783816) (lf 846773498580123812)) (node (lf 1581121) (lf 3473717) (lf 828753601236353050) (lf 1581121)))) (node (node (node (lf 106663500726404) (lf 14161600707) (lf 3424585) (lf 909828290939273254)) (node (lf 18656706583) (lf 16644776148) (lf 126455380754476) (lf 18656706583)) (node (lf 11476983971) (lf 1925227) (lf 1103500665089097736) (lf 11476983971)) (node (lf 1450033) (lf 1999036) (lf 855765302456254476) (lf 1450033))) (node (node (lf 11074183301) (lf 15436669122) (lf 3391859) (lf 111063426596938)) (node (lf 14564139157) (lf 7181475939) (lf 128657088397396) (lf 14564139157)) (node (lf 56628540137507) (lf 16040943847) (lf 1103509463061299236) (lf 56628540137507)) (node (lf 105015777091751) (lf 3260685) (lf 828753600296828940) (lf 105015777091751))) (node (node (lf 1425566) (lf 1663171) (lf 3539325) (lf 1071965575716913222)) (node (lf 1286173) (lf 13134568224772871192612) (lf 8633941012189639344172) (lf 1286173)) (node (lf 128654538793122) (lf 2023603) (lf 5682227753418909384712) (lf 128654538793122)) (node (lf 2572314) (lf 3244321) (lf 104465953882132) (lf 2572314))) (node (node (lf 12013723795) (lf 12544200349672429731860) (lf 8633850931400998748188) (lf 12013723795)) (node (lf 10671579287) (lf 131407143297191) (lf 8412670166292385923136) (lf 10671579287)) (node (lf 846773498580074636) (lf 136356019617974) (lf 1071957875511640072) (lf 846773498580074636)) (node (lf 106115691421857) (lf 3408183) (lf 1044936279357980704) (lf 106115691421857)))) (node (node (node (lf 4630585349) (lf 6778691653) (lf 3539285) (lf 891817190964641830)) (node (lf 14563860629) (lf 1654938) (lf 1490998) (lf 14563860629)) (node (lf 15235113123) (lf 13355929156955920744490) (lf 1103509461450686476) (lf 15235113123)) (node (lf 12953460909) (lf 3318163) (lf 7969660049559096819724) (lf 12953460909))) (node (node (lf 145136608681988) (lf 7047159879) (lf 3424633) (lf 891820490707484740)) (node (lf 14564139145) (lf 15369789635) (lf 1917034) (lf 14564139145)) (node (lf 127005875298467) (lf 1958065) (lf 134703463465030) (lf 127005875298467)) (node (lf 7010591510958326464662) (lf 3260687) (lf 1044936278015803404) (lf 7010591510958326464662))) (node (node (lf 2214731785) (lf 1613965) (lf 3539327) (lf 7969885260326791331908)) (node (lf 18143888187405) (lf 128108474179749) (lf 9150539918246993887276) (lf 18143888187405)) (node (lf 24741897609229) (lf 1108019663920054450) (lf 5903624711100845686792) (lf 24741897609229)) (node (lf 12684992669) (lf 3195179) (lf 828753600967917590) (lf 12684992669))) (node (node (lf 7748434236364146507923) (lf 119311307415701) (lf 7822284264148849655836) (lf 7748434236364146507923)) (node (lf 4362346525) (lf 9076843046387410583718) (lf 8634103152771341254720) (lf 4362346525)) (node (lf 7449485359) (lf 206716307161176) (lf 1044939576282251272) (lf 7449485359)) (node (lf 869299194305052832) (lf 3391803) (lf 828755800930730020) (lf 869299194305052832))))) (node (node (node (node (lf 1161964990027153412) (lf 5570601027) (lf 3440961) (lf 1044936279626416164)) (node (lf 10537312389) (lf 1098997070629994644) (lf 8634103132980131954716) (lf 10537312389)) (node (lf 2617548835) (lf 8121032807) (lf 136354743648356) (lf 2617548835)) (node (lf 12819243183) (lf 1121531563521933528) (lf 5682263784414951669772) (lf 12819243183))) (node (node (lf 9463472261) (lf 14295801989) (lf 3424613) (lf 104465954062378)) (node (lf 14563860617) (lf 6241820701) (lf 125357211287616) (lf 14563860617)) (node (lf 6778298373) (lf 7315742821) (lf 1103509462121775126) (lf 6778298373)) (node (lf 2523172) (lf 3178761) (lf 7231817308207136849932) (lf 2523172))) (node (node (lf 1206988890464952324) (lf 7046995977) (lf 3219847) (lf 1044953873154637912)) (node (lf 972878685320429704) (lf 15772442787) (lf 136354877866086) (lf 972878685320429704)) (node (lf 126456052433063) (lf 203417570787410) (lf 1103500669115629636) (lf 126456052433063)) (node (lf 9076653868811560468630) (lf 3227927) (lf 7305604288900155785236) (lf 9076653868811560468630))) (node (node (lf 5570207763) (lf 14295916739) (lf 125354795368476) (lf 5570207763)) (node (lf 103914386137229) (lf 1892455) (lf 8412580088802280210486) (lf 103914386137229)) (node (lf 95119232770189) (lf 8121147495) (lf 828759097586614280) (lf 95119232770189)) (node (lf 105565935550622) (lf 3375413) (lf 855771900465643546) (lf 105565935550622)))) (node (node (node (lf 1335443) (lf 14161584323) (lf 3227975) (lf 104465954029606)) (node (lf 954848892909928580) (lf 8120901717) (lf 116559775957036) (lf 954848892909928580)) (node (lf 11476967587) (lf 16712016103) (lf 134702523547656) (lf 11476967587)) (node (lf 12819226791) (lf 893021) (lf 6272559594774731063308) (lf 12819226791))) (node (node (lf 10000375941) (lf 1630402) (lf 3342703) (lf 972881984928546864)) (node (lf 14563942549) (lf 193520221224992) (lf 1736788) (lf 14563942549)) (node (lf 125355869642914) (lf 7449960551) (lf 1103509462792863776) (lf 125355869642914)) (node (lf 1499191) (lf 3178765) (lf 7231844329804901122060) (lf 1499191))) (node (node (lf 94568470126724) (lf 22146539586) (lf 3441021) (lf 1044942878441013316)) (node (lf 10671595675) (lf 59930430971941) (lf 8412535047308448284716) (lf 10671595675)) (node (lf 96218878664867) (lf 2007219) (lf 1103509465611436106) (lf 96218878664867)) (node (lf 16711688377) (lf 3277083) (lf 7305631310497920057364) (lf 16711688377))) (node (node (lf 12013707411) (lf 51132995625029) (lf 6715389547731715719196) (lf 12013707411)) (node (lf 846764701413179532) (lf 61029808136231) (lf 125356540198966) (lf 846764701413179532)) (node (lf 792728653582860428) (lf 16712130791) (lf 882806691161735176) (lf 792728653582860428)) (node (lf 21475369008) (lf 3506485) (lf 104465953931290) (lf 21475369008)))) (node (node (node (lf 872488965) (lf 15235342531) (lf 3162443) (lf 972878685722574886)) (node (lf 12282159251) (lf 14161633435) (lf 128654404042796) (lf 12282159251)) (node (lf 12013854883) (lf 61030211084331) (lf 1103509461182251016) (lf 12013854883)) (node (lf 1369121227842879504) (lf 25636552814) (lf 7231790286609372577804) (lf 1369121227842879504))) (node (node (lf 13221666949) (lf 5973270597) (lf 3252619) (lf 118760007991384)) (node (lf 12416458889) (lf 7181492323) (lf 136353669906516) (lf 12416458889)) (node (lf 1324087980348203042) (lf 16040911023) (lf 134702523793446) (lf 1324087980348203042)) (node (lf 135802102669463) (lf 3162383) (lf 828755799320117260) (lf 135802102669463))) (node (node (lf 1140957193) (lf 1925323) (lf 3359103) (lf 1044953873557291096)) (node (lf 18143888236565) (lf 13134568226422339960868) (lf 116559775957036) (lf 18143888236565)) (node (lf 1417261) (lf 1859795) (lf 5903588682303826657288) (lf 1417261)) (node (lf 21072527386) (lf 3162407) (lf 882806691967041556) (lf 21072527386))) (node (node (lf 14161207443) (lf 12544200349672429617172) (lf 7084369465202851627036) (lf 14161207443)) (node (lf 12819095707) (lf 9076870068535266394310) (lf 125357211287616) (lf 12819095707)) (node (lf 1433647) (lf 2039929) (lf 882809989696618504) (lf 1433647)) (node (lf 106115691389105) (lf 3424567) (lf 972881983854805024) (lf 106115691389105)))) (node (node (node (lf 1409392645) (lf 14295802051) (lf 3318163) (lf 972881984257458214)) (node (lf 10805764233) (lf 14094516378) (lf 125356540198966) (lf 10805764233)) (node (lf 8338730055520019054755) (lf 131407411765419) (lf 134702523645972) (lf 8338730055520019054755)) (node (lf 105564995961004) (lf 3449251) (lf 8559955859918876213260) (lf 105564995961004))) (node (node (lf 1122436) (lf 5973270537) (lf 3449251) (lf 972885284000301124)) (node (lf 828750302433935496) (lf 15369789603) (lf 2031736) (lf 828750302433935496)) (node (lf 127005875364007) (lf 1908913) (lf 134704671424600) (lf 127005875364007)) (node (lf 9076653869361651925158) (lf 3293455) (lf 1071957875780075532) (lf 9076653869361651925158))) (node (node (lf 3288473609) (lf 13557596300) (lf 94568469331996) (lf 8560181070686570725444)) (node (lf 10478164982626875768844) (lf 1099005867797004484) (lf 125355869110316) (lf 10478164982626875768844)) (node (lf 26941055082509) (lf 2040053) (lf 828743704423596040) (lf 26941055082509)) (node (lf 105565801250972) (lf 3326251) (lf 104465953898518) (lf 105565801250972))) (node (node (lf 1220629) (lf 1098997070630109380) (lf 105563585773596) (lf 1220629)) (node (lf 1297071879269613584) (lf 9076870068535266164902) (lf 125358553464916) (lf 1297071879269613584)) (node (lf 7449468971) (lf 206716307046488) (lf 7969876220142187741192) (lf 7449468971)) (node (lf 869299194036617376) (lf 3522875) (lf 828759099465662500) (lf 869299194036617376))))))
set_option maxRecDepth 524288 in
private def p12212 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa12388c2250e1d011e0af80468e1f0ae416f4137820e04da331c14b03a5198607e82ae8833017c0bd83b703d60e9c20c465f874e00f232ec6610cba092432f4661848a091c33145eb8476090411f86608b630ad419382d28b530ae417042ff87d206b217dc2ff06a20bea2b0c017085915762ae85eb01b616c22aec0dd01ae16a22adc2570641155e382837e8aab15542ae855301b2156a2aac5550aae036c2b0455581ba035c2aa42d7824a0cac16b420183b2067410046f38e06069a22ec1ef08161172377c1dd009a05d21efc1dd0de50f6e15c82fc830305ec099411f86ae0d6c08f4139820e060409c41bb831e06ea085c10b02721bbc1ed414d829a0f7c377c4010665038607086ee868b10ec21282d086870ad41684275868609d216ac0f30de909c61a2827105a91c3612b825e8e17077402681708e131594308823b0c251c1e0af85b68dc7105c37145c9882e10ec1bf45c18b92170406c85928e0b10ec1f481a88e0710a41f641138226069a380c36107291bf621d83e9034d179e15a82d284eb09d42d6c1a9083b0fc420e45a58b5a16922e5c3690e0116b637e85cb01b616b22d2c5a50bcd170e1f885c28e0306cc1be83a308851bfe08181fa84e7106c13945c388860dea2d2c5c301ba169237ec0d701b2165237dc189022a050a224c18503050476194814b08920fec0e9411b823604741ae4183821a050a0b1c36b072d043e0c18163021e054a37cc66f06f51bde15a82d48deb062c02a469d831e0502034c06300d2161a039c0f500e6026a04ac69d01291bce02680ee8de30dc418883888ddf01b406946ed84ca09fa375c2130469113e1af86748837106c22746e984ca0a02373c26505091b96132822505091b8e21d86d88dc3089417146df85760c8236ec25705311b6e15f80148db30d941be46d7831607a236ac43b06f91b4e04682848da30afc15e80148d9f03ec15746cd84ca0a62357c6af03e10f461fd83d08d970aec17046c98d520de2363c2b5063910de0c584368d8b103c1dd46c3801204b2360c03502611afe00f80590d7a0ef41e183ae8d7b0374021469785820c8222cc0f500e6034a03dc0d300f60a62164c2c906b9115610b821506b90f3e0798054876b0f3c1da804488a703e402a4451802604c2226c1a707d210140f7444b812619f4003416b82d60e52222c35f072910fe21382d48417082c1154431872210be20581f084230844107835c884700f434b809087c703cc08241c582f2056408483e3029903960728394837b06f41aa81c4882b10fc20a43f7887e0fda20bc44d08950ede22283b6881b111420b440b881a102a1ffc40d07fd0fc620683f08843108c210441b8846106a1e9c42307a510a62188428868f11641a34401880210ba1c8c4550721113e22983908897112c1c8443388a20e421ccc44f07210d1e2198346800f0e6400343ab80ba0eaa048c06901210b861b082e0870f0d7c1c3428186c60a02172c36105c90b8e1b082e2850f0d8c143428386c60a0a13fc36304fd0a161b1828487130d7c1c4438b86be0e2a342c36f0d091aee109822e87570eac01e46a383b205b21dec063012101461de80508d33002c01f44478206080220cc00100790f96223841883d701441f28092837706ec0f54435802e011a1e0c3c100a10ede1db8050826704cc09c441f889a10d41a343d9833a07f21e5c01b0079001602e817b0796107c1ec8137000a000c34c43cb875a0f2c35146b9821e04b21dcc3b900a10eae1d580fe8d6f061c0f446b5809a05ca1fec44d07f91ace014803e8d63082c11746af887a101a356c18502811aae1bd86a9872210ec226844a8d4f0d941bd469b865a0d0221ec43f087910de07b81ea87bb0534028869b07b90eae1ea8437075504660d3811903a90fee22c83fa87c70f741f181968763111c1d843e187c2065a338c347072219c421946a580b6057c0cb43bb87760142207c437081d1a8e01e800101211a86015803e8d3f0ec41f1c44707c51a761f2805087370e6c02843c7886e0f1a1f2c3c7086e0eea1cdc39b07790e761ce83e4878711141e1466d80360174216c03d00a219b41d343cf885a0f3a1e4c027007d0e6e1cd83c901210f5e22283d6879b111c1e6469b888e0ee234cc091007a1a5e1e18445074d1a2e1ce83d88857116c1dfc44d085504ce1ec8051073a0efa097c12f001604ca1f0c05107c219b622283b6805f00bc0274457805a00fa1d2c39708ae0e94224c4490721079e1b2866c83cb079c02981e487f3064c19c43a387460fe208cc68b07f5045e08b811906b91a560ed869386c60e52343c68707f51a4621d83e9889a0fa21cfc43d073e101c0f7440986be07341c541cb86e20d7c0e5838a874310841d0840903e11a161af86848d1f044400a440388060fce22c83f287d70fac0f8839f080d1a3622b868b88b20f9a344c1a902270e4408983ea8d0f116421c4685861e0e1a340c68106b91a0e21f83ea8337066c02a4681801e004416442df86c20b7a33fc36d036119f621683c8884f0e442138113887e113a088c11102260d721c6c35f071919ee02981048463082c1184679872207bc225844d080919de1a6867583ba0e52339c1db072919c622c84488cdf10ec212c44d084919b61bd866b872e19a621c866788b2115a332c36906f909a613382690029) (ReplayFast.packedGroup 6 0x151a21ac3c5076210d2293c7190a35142e28582470a4d1eae05e8540806700cc105446385460a94231407980f2034a3d4c48d094d1e9e0e681bc8f4b002c009822a8f470ddc067475582820be21aac35506b20bda2d5c2a50ea915762ae85aa834b004c00881a48f43089417a479f84d60a6223ec2a508f91d763ae805a8f3b0afc09486e08f37064c191479786be0d8c28145c386d2170c0d3445180721144115478f81ba0d123c0c3b102cd109e19384268a0f0d7c1b1836109ba0494283420b86c20d8c105472b866e0d022f4c3e5049d17960a3872b068117361b1867489c70b0427145a38b9a17942d1406d80da01c414d45cf866a1a5a2e6c0dd0b4516be31982ed0c1d169e1a9878081b7169c06d80d70b5d169e2d380dd0bd116ae2d585988b8f08bc006803e8b8b171406c85cc8b57173c06c85c68b4716ac06b85a28bcb036c2f2478d898a049424c46c182221b02075c1db01d5054e08d8152822b045417981428423004c0088210831304540c481408f0f0f1c3ca43d984ae0a7a0a3c191028d09d604082a704e907fe08081e303fd03c60ec83d8804b03c402a4007840a0094003477b80ca03323abc1f507291d1e09082fe8e270fa413083468d7b06741a042f58e260b8a021c2f50f0d007e00f80428687013412f405b864e0d0a010c05b004117ae02c86bc8b070b0c1174581810206a22bfc5eb0afe16042c14223857a088c16f470786b20d440e043cd879a0ea217ec37305f91ae615f812905c118be19a833702a9189607980e8819f1df406745e382e605d41718199057e0aec0aa41b7836e0d72067c0cf0512178c31282250e8e097a312c503019d17f60ac81ee89c70cd419140cf819e12de112862e823b0a543c640cf819e1d5c271811d054612da08ec11d0991083612b86b883af189438385fc82770cb433540cf8db210ec1f480cf02760a641ab879905c104ee3bd80cf041a1b6c08fc1210dfa1b62067c78f06020dfc21d83fd0bc61dec3cb825f05320a74110822905ba0a5406580cf002a1e3402a813b03ae047a3cbc30104b20dfc21d83fd07d21e5c3ccc121034d1e5e17183570536032c0ea41d78292075a3abc2bb0f2e1d5c35c479784ae0cec36f477b81a21dea35cc2bb05c21ae401c82de8d87003c361479580c6024a3c9c19d02e91e460c581548f1f076c380462f84ca1d7a1f5c3eb034d17de0c781428bc70d8412d839501c60a720d9c36d0365001630f862f0af617dc00285e28b0308e42c0478d83ca074431b478986e606841ae46b985760c9435c82e0834306843c444dd851613723c5c09701811e260d180148f0f06440a1466b86ca19aa3c2c0d1053d1e0e04c80c08f030d6c0df4211834a0842037c06f00e20d723bfc0f303d11df61b086748d1b1a3439f477b84da0a6a3b2c1250ec90c760a4824d06391d4e092848e8de70a3427f42d38de60b4a38fc2c30e3d1bde10f82848dab1d4c16944d7851a135a2f3c6f30ded103619385e687db0fb408943af881a0eba337c3690da9136e195832709b5179e1bc866f0bcd1de61b7830f07111dde02580ee8eeb073c37f468d8d1a069a3b9c08905260a023b8c455046919ae335837c8edf06440a0476d860e12ca3a0c3690361140e14582910a05098613087408ed708bc17e445d88ba1cfa3a0c74105091da6088812c8ec70a4c3b14767808e13923b2c6fd0d4d0bfe17f837e8ec70224143476186561d82243c487065611d2204c37105261022341c68303551d8609281128ebf0224142475d8cde0de23adc2b906160b7a269c6bb05f511ce193832908e510ae19384d2820f018408342a985520aac357421984ca00e401a828482c70cbc10c842b02c50e7e1cf837a8df30c9c37c834283e706540f9448d824a1232213c42706851b5620f86d489a70ca426945ad86920d2c17b42778b5a09da356c00b0d591b6e17282e104521b6a3acc2a5082d1bc60e686f08eaf096416f43ed856a0db40d383ed07ce10a41a3826f0ded1c6e1b8871a8e9b1bf4332473b81fa1cea0f9c0fb03e51c6e0e683888e0b0204153870486370d9c3a642b7824a069a106c013001a083210cc2b7065e0c6a106c219041a1c6a3aac0fd08611c16146827584ea1c123a9c66f06fd1d461f981b08e9f0ae418582e08e9b0c0c1bd441b883609da3a5c327082d1d2615a8327084e0b4a3a3c2590dd91d1618384c08d231a441bf46d3844e1b4a3a1c0cb03ad1d0603f81a88d8f0c9c363473f86da0e5a39ec6a70d0f1a1c0e947058e0a0df239dc3eb03511ce618682b90e711c3e186870e8e730dbc17b42ff85fe10ea39bc00d02611cd638286648e6703f4357c6af0cc91cc620b843b0d4d107604081ad84ee10740d6472f807e030232ec115031205522e8c08101fa17420c0c06d011d04160788104808f0c0c0c0404380c2010a010c021008d17ae2f5865c8d7b007c35e4167803e059a37bc3270ded06ee07c81ba886b015c21a472d821a0502395c185028d1ca6007800902611c9e08681448e4b0d6c0e14723806a023a390c26505351c7e1628014868b117c092846683030d9c159834506f5010e06e8042820f041c0c0471d80c207aa38dc12d05c51c661b1835f052910f6203843d0d4d1c5e1a9835b038d010e0af804282cf037438b404f82ce013a38bc05900891c5616f871386ae)) (q (ReplayFast.packedGroup 6 0x66e180819b0e560152161c327092d09a61b1826506b902561b9809482770b0c19682c505f20d6c09d82690d6209fa17cc2c3065a04ec1b9850b04d20b16144866a84d304ec18082c505fa04f4113c227050209fc10f831a844f099c134831b044e0a1a162c2c509a50b0e09d830105860d5435d86cc85870c0417c813d02760dcc28582f706ae0b0c18d828504b21b32285c36304850be61b982f889a70d5c161831b050104ee1ed813b076a0f6c36c844308160c041a0819503dd0be617d858305f10f6e18486f281a303441ed447d87f607540658720831306242694367854a1aaa023c2b306ce011a22ac269050107ce09081f28893069c0d4812100fe07ca130c21b04c219ba0f9c3df03e61bba21ec1dd0d6902460f781f10122074a1d0c0fd055f0e841574199809a1bbc0cc83df004a03b221ac6430c2e0bbc32442ed8cb6188c1768654885f17f40e9442386de0e2a20ec6050bf60bbc30444198ab60d5c36e4413898a0c142634403844a1c521e6c2bf021a0b8206ec5bd01ba17d20acc1590b650b1e2f985df0d7e16ea146c269050909b61ae826b84da09ac00a407180e21c8a019c72300660b8a00cc28d079a00620a8c2c702a20c8a1edc26d00f90f6633286690e7d00f60c5879a8033006402e803c8797095c34b4193832607c21e1c0210d3e1a921dec43d03e106160a186fb030a05ba1cdc1d90d6e0e6a1dbc011001a023a1dac309094d063e085818f03810e6e36b816e869f0d64052434980f21a040694325854611f206bc0d703e101d603a809a8637020c045801484ab09543cf408d86960232179c19d0d450a3606b877a83ff07240ff420383b21e4a0fcc3090e89071601a868e83830d4c392408d86a20d643b84085811a021438f41b7844a1d8a0c8c36f0e720f6c2d481910e5904560ed8114821307640844047808e086c18d843b0e2610e20dac0570ac10696193832b09a9068e3618722832f069422a40a58382070c0c780a48327100c0d8417386d21aaa079c0f306ae0f620b4c6e30db2110c155842e812b025417c416584ca1b72027c2bb01e6061c3868031009d051e179814682b701040ad81d68283003c00986db045504ce153841c822b072437f40d983b21a4a066c28d0d91008e011805901b20ed4066410f844e0a12085c35306b60702084c19d03f103e6153808104ed03ce12b8324812b0d641a881be80a3064c1e7400381ee1892000c0950006166407980510b36168400085950dea163c18c80f90b1a043c0bd810a81e70b9c1194051838a000e08780f90b1a05ec028855301e604242d082ef0005042602885530482059207cc17301f1029608b8142812b00040a0805480a30254028859e812b04cc2e3811501e60c040b285a1014a16142cc803f001600b436285970212080c2c6822d05ce05a404a418785760b8a0b9c18f0b29043e2c8810f01f105a60d781448283064c2ca410f830e165207cc00100a901de0bb805480d3068c03b81b6800300042cf80f90aa6014622b803f0b2e003411c822f0b31000607c855302e61624000858d067e16440bd806101f2154c028867d014a01a42c240f98b2a03e42c2810f0b3e00042c684190265043e08782410b31043e12386b10b2d03ce030805f0b1205cc2a9404380be0f2a000c00101f21652000c0f30b0a000402140f382d20502021c58901e61652000c55300ba00042d08043021a162c00d803d074e0f0c034c59501ee01a404940018aa601740cb81b50002006c1cd858b02fa05fc2c8810f0b1d06d602e81970846161c07b8594828305cc0618141036a16520a0c0530d320502021c05302860bcc02185990692167c0b482410aa50d26029814305e6167c0218599047a16720cbc1af00a605040c4810d0b1e162c0bf8595032e1a642a94133867e1642001c133076e000c32f419781e619b42c4409b81f2026a0bcc17902b2065a121c455045d04560bb817902f605f42c7858d022a168209cc10905de104c345813884171ab401f414d82fe05320e2c6bb0b3105ce05b859282d302f42c941658676167a052c0a50b2504261778203045902a62d185c0812301840e2403b807e003411a4033806e023a003c33f033a001c019803b06960d241a78393067a0bdc04885490a8a08f412085470a2202f41e480a70212070a048c03308ae0d7c1b1829501520242084c6fb089205ca054c35f06c6140c2a582410a29024628b854d047e154201dc35f03a2149c29e853b0482115c2874033800e0d2c1a4835f0332067419e803303a214ec105823100161d52019c5c7000e00cc3588510806706bc01d80330492066402a800708a603dc29284350d620244294403b800e1ac42a14033800e0d2c1c981990a92082c019833d04b2002c01c832102aa05ca003c19d02ae090c01d8245048e154429381af0a2602a405a80bb0a16148c2978063077a1afc33e851d02ca05a429c853504b60424003854e8a27090c123854084870d2c1a4834f0726067412185170a4e0cf435083c90b8e0bdc0b9854d0df608dc2a880bd014e070a121c35f033a08e412181d10a7a171c2874243848608e41a58349069e0e4c3d685130a960cf405e86a10792029c17b81c30df605ca3d6c24306be0d8c2e382950a29149e1af81d10a81149638c8524886b09241af836302ae10d42938033052a) (q (ReplayFast.packedGroup 6 0xbbc310411d8472022412b86cd04720ddc281811c84730c24353843b084a08f42d8812104720efc17981490d8e09340ec8395069a0a6211ec0f3047a08e4353843b07fa09842e1812105e605240e942618e0a0364276423d81e611aa11cc0f304721a9c21d83e908721d642c0847d09b508e607986a70876109416583450b621d9423a40f38d4e10ec1fe80f283ff10ec22183e907fa102c04541fd8476151a0fdc70305ad07e622b80b1050d068e1bb8765034507ce18d86e68393076c0e4844683c70d5c1a741d58d22160203cc0790535071e19d82590dbd036e08882c88003036c2e2800081e707540e98149019603ca0cdc32d083104fe09f819b0aee0904325419b848e08e42bc413b838e066c09d40d781ae120a0e3c64b0aee08fc326419b848a08dc2bc418985d60ba430e417382e613ba0c0c433083609cc2148270827715ec11d86508213095400a40d7843a18c2008c0110455033619a85cf0312138a064c2bf05c501460288200818f01ac0fd408b83aa035c0d44089819a13c41488109019a022404587a30275022e01c82250106048406482fe81071e84370808301161b42044c2910112033401c837f08760ff40cd8663099d022608480cd00720a441c781f9018e06041bf8443081610ec1f4808903c5031e1bf843b077e10941c7813b03fa031a0c0c37f08760efc212838f09ce0a9415a86d500b6060423b4109838e042406687a309d21c1423d41e383e6069a0e3c291007203341bf8441084204242e4832906ee071c26580cf0cc211ba0e3c039044a1e740e3807f0106022c36887470dc1071e0f182f48213033401c8731064e13ba066c0cd02120da401c837b08760fa4221840b07fa07fc2554109819a071c255810908d5071e1b48039038e0dec21d844307d2102c22441f78f4208943ce81e382560a320e3c0cd09f106661e4856482970ca42e440cd8522052c0cc80cd0072118c0e3827508c9071e1b4837b08821084330848282971e8c0a54199807206640a5c4b900720334154832702e5033606680390522052c1b4837908760fa423f858109e5052e0a5803903330da41488379038e10ea0a5c03906d20a441bc843b033200e4148814a83330c943a584f50e0a1202066c7a3047a0a44130803906d20de421d83e903c613d406681a7085604840cc41e386d20de421d83bf07d20c9c0f180cd03ed098603f8734847b0a4425b80390297052c27b41ff834e10bc24b41f983f211820fec2b50daa060402d41c787d2069c0e381a883f30a942e441f789ea0adc26841e3864e103415a875d0303048410d818083c30ca43ac41c7824201fc3d0419983ba06620dcc1f90825025615e809480eb06e403a41bf84ce1bda0cac32707d9033615180cc83230c340c8415b832a056a0a0c00b0281068e26b84dc83371d942664181887a0c741a1414b86fe10ec1f48425056a098402d413f8ca615f411d864e827b0ad437c826f068d031e15184ea80d7031c035809a819301fc373406b819201ac063413b85460a9423c411f834a10ac27e410588e6121a080c4db09b20ca42824039820204ec01c410182020ddc0678039807207e2080c0390eda00e40158307051e12841b4837d08760fa42c08468811b08f42bc40398602047c01c82e7061202341da8291020100e608280d9007104161808105023f1c4401c410985221cca082c291020900e601c874f0242047c148802b0211047e147811e825b0f9c1f9867e823f00e408f874e82131d3424d403987b60424184803905ce04b4046403983b200e2096c3b502031b6421c844308160fcc21d83e9034e1d04357810703dd0236015849e80730c0435e808d033a0cdc01c81fd02020152084c3db020b0c24261849302961a1c36c40c5844a0b9204ac22105bd01f611282de80e31b4416f403983ee1a6c335402f85ca088436d402b8056115c1bb802f019e00e409d802b0452025403e80710a06072414a80c501420c1c25484690ba212ca062c377005e033c01c813b005608a404a807d00e2072411081a1052a030433d8183018a0d4c1e781c6818b00ac052c259053101c603880a480fb02540e4802f0056088411481a106ee04ec14a80cf06020b8436d8357012e029403e810508ae0302052c18102790256017802b044208a40d0803906ee04ec14a80cf014a0b6c0848095012e0264019845706ee0a54064867b00a902560d080a5018a04ec18081a30d72025433d814307c606f2052c36106020b8436d835706a2025c05241098056115c1bb802f019e00ac1148221011a04ec14a81a3018a1164180812d079a06841b080c902120d4c09ec259053d04263ab81be818b1a84062408d84020c04028c6bd00a20422015c039005e0c0416f808d06ee04ec2818295005600fc2bf402b807200bc18082df011a0b941bb813b0a060a54015857e82770c04111822508060b7c15f831a807300bc180875b04420dcc15c876b027a1d3c01c81a106c209b208ac1d90e01042e195832709c900be0fc813b021604ec01781e103c6015204ac0c30d66031a017c13b060200bc1b981c906ee025409f80550202026438382f7052a171c063402f827600bc0f1819a805f04ec017810b867a0cdc0ff8054805f04540e4810906e60c040cd810101321c1c08582f7050a1ac435d802f04bd0a1605f84570509) (ReplayFast.packedGroup 6 0x7dc036802e803b001435c81150112074400e865d028a03b434e875b04b2189c31d86350632142200ec11503a20224002836103ca1df400e82b9000a04540e88639026e15b412480f1095a021c157401d83ca00741ba819703ca08d400e4025851212bc0998464800b01541888005004a027c220842105ba04a4095829104aa07cc08486a101be0a54367806d0f150156188811509f6001409081a707d210140f883110efa045404340258efa0c4408a8005024200940448033810e0fac25640258efa001416e804e800b001406482bf001e0574041877d06220c2c08a833f0676019422b825902de00cc0ad85030df6053c02a84bb086a07443c1877f004900160ae877d062204540ad8005030e0b8c2f18357067e05bc0aa80530cf60a6c07080d308b200243974005867e0b640ae81c7026e08a411083110106140c0ad830b030a1df408a836102de00540aa87910cf618dc0e88069035e00120aec25d04b60b8c1ab829882b7020c14a41498792080a050c18d0355009605080250e2e0a820a3c40b07e20e8c0f781f1034e041c33f412d831208e2081c2ad0bf103fe354809e81fb0c441c4835306a2029416f40fb8526010206ec32b024a0b4a04dc1250301018e04d856880b3075c0ad815d0bfd007e1e485bd007e1a8422b80290c0e19042ed85c70c8a03ec1d983d5046e191c05380b90bc217d406e806300b2007c2f580ff03d618ac0ab81ed02ee067a07dc3c7046e191c05387950bc1013603f804c818f087c05d4087895a03f42364077895a16ac236406b8a3e0e52016c287005a1152020c1cf008101760fd82b680830e3418884b907160d4c035810300ba031c043849108ca07640ce820101f60102035c1cb08ae108c118844500ee07d4035410384fe037a063c0c7095e0e2c03f812c818f0204232805d8396076c081877500ba031a096c353050100460078227002103d615d807c8093077402440ed828e03b206ac20f045502be1a880ae818702f40fc40af8696078a017c095005d027e01586a68137159c1c2856a81270ad421f408f8af60904328408d81021a22032c2350462019203bc6370c6608fc2b64065842e0b8a02bc057049208fc3294057811a15f2026c1dd009a015c21e405d807e0024014809b01850126024817080470c5c0e9401d898e16bc31c401780ca00742f880170c26027c2b280a3047e185a00bc6130046185410485dd00ba08b400b83c507ca094418a82e700ee0fe430740778c26008c30a82090bba01741168017078a0f94128832f0c35005e2ee80170f2a174a02ec0170ba6018c208867d01250076011861500ba184410285e900390196011822f042a0a6200ec01d011e0ee200ec01d0bba05dc229860e803b00742b28065015d007602e8611048e186419f833b0039017607d801700ba115c05f405d8d62184c22b80d50bda01dc01186150412115c2b2812d0c3201741dd83b9081e0f941168253065e093a03bc0f500ed04b6120814881ab159400b80190ba502be1e485b4811f016402e81990b69008e04780230be1023e12c808f01721aec384408f8d76023c30982370c2d019600b85d30f2a1e041e2402384b2096c05786110b6a0ecc1d88059078e008c06a85ec8047005c2e980650045035600b85d307721e540bb85dd01ea0152057c0170ba6096c0b385b4811f0964308401d8c3605f43064017815e023c0598017003a0edc1178708815f02bc06a80e70889035600b8611011e02cc2b280af048e1864384830f0dd6097a057c08f003a0a52055c12d0351023e30b80170c22023c15685f0811f02ac1228564802f00dc3588613002e02bc30b40178d62184c12c8615041209742da801d0166159410c8037011e035400b4219803a00443588613006e14dc0578617052a02cc2b2821900de0b641c442198702090430c40af847e00fc2b2401d803a02bc30986b10a6e09fc1a9835b048502be05785f1003a0ab430b40af803a185c055823f0ac9007613e86110166159400e80af0be2017412387090c32086430d833f0c1a05f4216424f8676186a0a4c6b10c2503b61e6876e80af03b40a48742809709ac3c28014808b012c114825e802f005c02b824f075e0112115c2790455057e304862d02be16fa0c8c70f0d620642133c3e90b01079e18183bd0e7a1d940f3839f00c205fc1f0421f80561d92045c40b07e20ffc04541378d42115c171409782f604da042c26106c6099434a86d30112021410f8788810b098434a808904ca1b4c1ac871f010a025a10fc21f0ebd098616083350ab5033618580cc84330bc41194011801200420e9c02b03cd06ae18f83388347096414e402f8d720054095802e82db09941b182190ed101e61ad807881e30a9423640878656021a06fc2a3095d03460928496808303440d5812102ea05b4020814901be0f440e940d187ce0fbc1fd83d303a6037c0a4804102e1025e04b80d0810f049404340eb860203340dc40bb861202ec00d81e506ee074431c40bb8676006c04482cb06ee0f2c18940b5817602d41ef401b8612006a043c6830731006e08e8695023a040c08e801b009a03ac0ce80f1086e1c2a00dc01b0206047200dc11d03b6021c165803f034604bc0f680d506ee19cc14a801a810f021c3bb401b8a6614b428a801b075507f60fe854a847b004c39b42398ca6)))) (q (q (ReplayFast.packedGroup 6 0xcec19f803f0d42002c0148053050e009c00f802506020142029c3c9070a0a4c0a28025002e12ec24884af0972057c10e82ef0c79007e016801f097500be06f83a4803f0094029802f003d014e0138457004a0e1c1c6835301620a0c0178051892212bc03b84b8805f0c1425c402d8d0a02f43bc4027804e00b402880bd008100b6013800308ae00fc35083c900160034117802d067a082c0f282fb005d00b61a0816f0c5e028412f40278006115c012830f06760cfc01f86a100760f24032800b005205bc0c2844f004e00b40f28053051612ba029c6590c9a182c30f81390ca1009e01f800900160e14149845700aa01c40698053004d01560f280d708cd009e1e484570e1a0552001c3710e360c3c19f803f00061a841e4800b039a05d40c2838b014e1e9c0e080a90735000e0148027004a04bc1b881af061e0cec19f81cd0716029c05c800300f217540de86fb00aa0b1a03cc0a7015e063c013812f007a062c02a8299049a138426f832702c61252001c1cd06e20e2c05380af0812037c00581430f4e070c0e080c50646000c0f481c900f1000e014802701ee000c0388345020a044a03bc21d00b901963508148800b0014262405b800a01da02cc0050f19013600280f0808f001425f402b800a1262011c0050991006e242808109fd001600d84b9000a027c21d83e90f32020c3d184650522001436c844308761c1404584a3004612d40f08115091d006e00d80bb013e10ec044802b084a016c10d83e9035201fc37380de803702ec04f843b010a0ff41f4801b009a019405d809f08760fa40d4807f003600ac21283fd010a02241c7804d008e01641b982a50911022605d809f08760ff41f4801b009a0234044808508d5023604480850176027c21d83e90056006c0ab829103aa069c280812301b2023c2524089864e03fc05d4085804602ea032c4b504ce11aa011c19b03a5006e03280230036027c21d83e9010a03440d340858596008c00d809f08760fa404280b3068a16040b28752810b008c00d86fd013d01961b28023003600ac04f843b084a16c419382cb01660d9c1a2405984ca1b9c0df810f0436068406d82d08047016408e8291018e00ac04284710e7a01940118168810b016408e809f08760fa40d3848d0112047202cc0eb07d202ec015809f0872023402c80c7010a03b4193809081db016407580df082d02160d284d50946105c1b2813c80b3031c042808d017600ac07580ed0596042c02c811e81db1094076821b0dda1b9c144807f0aad03b602d8766811b0b2c18a80bb013e03ac1f481a7011a1ea2075c43b013e02ea072c0330261036e1588268809b069c0d481210099001e00380da81c3001c0e240cf800e0d22066c0070485032e00386c08193001c10840c5800e054a03ec0070ce901be00380e4809f001c037404b800e045a022c007023500e6003816a8067001c088401d800e0e52002c04506ee012c0678005003a00e414880df0066075425a814b091d00ce01c85c908d60ca422f4005808a0a441bb804f022a001406681d103ca00cc31c404f808a013c02281c7041a0112027c377019e013a025c045009601f4185837701060dd40b6407d800e0114111804b018a1b0c03e835706a20714372407d80fa0112025c04506ee007400280f4808b02ec02284f709de0a4436c84430e6a102c35783d90b9607bc0be80610f0e0eea022c04506ca0a441be847d0871011600d86f3016e02cc064804501e6012a064c37701d600e205bc00703b20e52059c0070ce500ce18086cb0242033c0598307006502ce18086cb0242131c015874d094102a607b829a812b0aac1f54091811a069a047c6a70886102c39e83bd03de074c0bf806107b90236221840b08760ff4048406980d201b2044c1ff013d021e20083c080d701841f04007812a01ac144808d0726022400383c9012a05d4043806b81121a84044800706c20e4c1e4803f02ea00a403580bd016e023c299851b015214b2035c007072605d404483610a7e14c40358519017214ac054c0ef0f1d023e04480bd011d02563508088811f02c42904089869a022438c808f014a07f4122823f0a89023e1a6822f04260a62046c7970a6502261af83630e32140c28a40878522141a003c33d010e0d841af8007062606e428b8457007e152400682350a9a08dc3d58550800f0cfc043836106960d7c2d686bb0642171c28b8039000e04bc3c6850c810f0d8c1af808d0d620cfc0448295010d02361af8363067e02342a6823f052a1542046c33f06c20d7c0dc833d0b59022612482450a91021e2a382470aa101c605980b9079202a2036c147072101a61c883f1082e116c1fa836b056619c439f81a9036610c433c806706621c72032c365013e10ec1f4802b034e1cf40e981e70246053202cc36503cd015e153808c808b02ec022401f817a007a02ac1d700b205642dc404b807204140ea8100808b037c0b9402f897604b4176402586221c6c0c88025039e03f2012c3110e3608cc0178259004900be0f282e50d4204fa012c02506221c040ef81b7008a00bc09086c300e2068c0658118805f0c4404a82e50282012a012c77d004a00141a88115005e037c1c38289094a0e842324025800a111416f81dd022a086c378805505c2048403e802480ab079422b86b100ae023c32b402f800a) (ReplayFast.packedGroup 5 0x8cc180828900c615d40be83c30ab2096c00e804f000f0a7407b80e300f5000e001800a800300fc000803b047a1a8402a8451046a003c04e80290146001c009801a800f00ec0058085025e0154072867700350006090803b00aa037c005808505961144097823d046a1a8405083010676003c04c809d0146001c004813102a219dc01c8001004d0026018800706ae00ec165800b047a1a8402a8451046a003c051809d01320284180812f0242037c00c85a7002601fc01e8009004f1d2423540198076028c04e800b01320284165833f00aa02140dd86fb0092000406b400780160b2c11e803b010a1a8402a845101ca00c400780a3013a026400984590012035c03a8027000d004e018812f03ba03ba007c00b047a021435080a1067e1ca4097800f017e004c01980e5003206f416a8049008100660a186fb0092027a009c00b031e060c0e0400f801602bc04280e1006a0702005c00b007601cc051809d014e01e42b685ef0baa00642f9400d8656026a005c059008e007403e8079007e003401d806f028a1794005800f00260224025823501aa013a037c079007e04bc006806f067e08cc2b68639048218ca037c01700f2011c314860102f60f0c2dd806f01ce02fa023c03b00aa00fc05480df00760a242578047043a09da054c4af014b0204232404f805615b201dc00d0076014411980a9009e0d4c052403b80a2013c1a9800d0466029401d40a9815215c4122863c815308dc11f856e809b0b74065404180820f8a023c0410099000e001804681431c6c023406380c6011a04fc0410cf5024e3b9804681230734023408f8082077a046c387008d022e1c1804681130e04023408586e2011a041c041094d01fe02081e880f301040f24077808212a2027c38b008d012e0258014806b011c08680350e4e00541b8804e80a70b3c029407180821292032c21d084d01561498046804b011c01284b08083011c02a80b300820a2423284af01f2087402dc03f0971007e119805a801b007c023400184be000414b8257019d0026004800d01a608d4000c0010aba08ec2aa405b8c0a180c11d856280b31de4023405581f6011a029c2cd035901463428046809b119c39d84a6807f0094023403b8ae618fc11d8642805300a42eb402d86da064a015c631047618ca014c55f04761762011c25d01d10016002830100520dbc1498386800b00a4112802b043609642e7800500460c9c01680590b9a016a016c5e7004500ae11280050052086c05b802b00b20cac12c85cf0d2a008c0268092805300a411281b8805300a418284ba8053009425c402784ae0a7200fc4570006009c016803b003e)) (q (ReplayFast.packedGroup 4 0x199c202873f03de07c4007817d00c2041c04381950665000e004800500aa000c374400580aa001c046835304fe01e400281030cad001e03c8017000e002c0608073004609742d28464800f005c00e8007019209ec1128093011e004412e8037000e013419f816f008a005200bc00700f209fc143835b019a1acc09d401380ee12541958125012a01a2007c009093a016c038833106d6003c00982eb002d004e038836b001e0acc1978331003204d400981b3003611340f78127080a0fa420f81a900ce112c25e826302ca12ba00dc07106d6003c1988019002606cc03583e100be07c420283e903520acc20f806707d6101c20a812705de04d422582070495004e1fb8407002607c200cc36b002f00b40d883f7080e004e03581ee801f0acc15b80dd07ce0bac3a84001816a0002005c0c3000100260488000800f022c0004003815a000602c803f0076002c00180a100aa001c12e87a5067e0cec119830100020a2425d80130012018c2ba855906620f0a004c009001d004e20e85f70c01003e31685b9066206d2004c00b035e017c02183a707520eb41eb83b1073a025c0108179002e1bec2db4007801600ec050800904660154015830101be001c12f8257097212f403284ae800f096c003801c8013002c01d80030002007c050833f0676) (q (ReplayFast.packedGroup 3 0x14004800b094201f40094003800612d200ac0030935004600184b0800b00142338003095e020439d8070800b01c400880090006002c2578469094202040024011800612bc00180df00a20a24130821d00220054235808100a6015a00ac32700ae1192008c00301be109c07c846a801f002424e400b802a002c008803f001e002424f400f807e003c39f845b07d2160403e8466802b000c005836b001e00fc04184930012127c22e868d02c200ba008c003004a002e00184af001e0dac0058009000e1d84245807d08c2099c22d839680170c1410e805d00e21244002807d0149001e00180de800b06a405583e707d2) (ReplayFast.packedGroup 2 0x7e004c13080030002001c00484c309de01c4005806d0652124a000c01300a200040024003800a01f4001821d00260144144800f000e0032007c00700260984038800f00160b0c03640038022004c1308071000600241938015000e01a2009c00b0982)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12212 : (runProg 5 (evenMask 217) (s12212,get4 s12212 0) p12212).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h31 h47 h48 h63 h64 h76 h84 h90 h93 h102 h104 h107 h120 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u111 := (R u47 Z2401 47)
  have u45 := (R u63 (R u48 (R u47 Z2404 47) 48) 63)
  have u43 := (R u63 (R u48 (R u47 Z2407 47) 48) 63)
  have u39 := (R u63 (R u48 (R u47 Z2409 47) 48) 63)
  have u15 := (R u63 (R u48 (R u47 Z2411 47) 48) 63)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4153 u20 20) u43 43) u84 84) u107 107)
  have u67 := (R (R (R (R Z4154 u20 20) u43 43) u84 84) u107 107)
  have u5 := (R (R (R (R Z4155 u20 20) u43 43) u84 84) u107 107)
  have u69 := (R (R (R (R Z4156 u20 20) u43 43) u84 84) u107 107)
  have u26 := (R (R (R (R (R Z5079 u20 20) u43 43) u84 84) u90 90) u107 107)
  have u29 := (R (R (R (R (R Z5106 u20 20) u43 43) u84 84) u93 93) u107 107)
  have u36 := (R (R (R (R (R Z5129 u20 20) u43 43) u84 84) u100 100) u107 107)
  have u109 := (R (R (R (R (R Z5157 u20 20) u43 43) u45 45) u84 84) u107 107)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u110 := (R u126 (R u109 (R u102 Z2382 102) 109) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s12212 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z1658 u128 128),Z3613,(R (R Z7522 u28 28) u31 31)⟩,⟨(R u26 Z459 26),(R Z2185 u110 110),Z4985,(R u26 Z459 26)⟩,⟨(R u76 Z790 76),Z2666,(R (R Z5757 u43 43) u107 107),(R u76 Z790 76)⟩,⟨(R u7 Z1148 7),Z3105,Z6865,(R u7 Z1148 7)⟩⟩,⟨⟨(R u1 Z41 1),(R u102 Z1744 102),Z3762,(R Z7603 u31 31)⟩,⟨(R u76 Z578 76),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R Z5097 u20 20) u84 84),(R u76 Z578 76)⟩,⟨Z864,(R (R Z2766 u118 118) u125 125),Z6154,Z864⟩,⟨(R u121 Z1276 121),Z3337,Z6900,(R u121 Z1276 121)⟩⟩,⟨⟨Z247,(R u36 Z1828 36),Z3863,(R Z7746 u28 28)⟩,⟨(R u76 Z594 76),(R u121 Z2544 121),(R (R Z5178 u20 20) u84 84),(R u76 Z594 76)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z6562 u28 28),(R (R Z964 u67 67) u84 84)⟩,⟨Z1390,Z3390,(R Z7058 u28 28),Z1390⟩⟩,⟨⟨(R u7 Z342 7),Z2083,(R (R Z4906 u20 20) u84 84),Z7813⟩,⟨Z684,(R Z2608 u118 118),(R (R Z5281 u43 43) u107 107),Z684⟩,⟨Z1089,(R u126 (R u121 Z2996 121) 126),Z6764,Z1089⟩,⟨Z1584,Z3545,(R Z7255 u28 28),Z1584⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u1 Z1672 1),Z3618,(R Z7530 u28 28)⟩,⟨(R u76 Z479 76),Z2242,Z5047,(R u76 Z479 76)⟩,⟨(R u1 Z817 1),(R u36 Z2680 36),(R (R Z5812 u43 43) u107 107),(R u1 Z817 1)⟩,⟨(R u71 Z1167 71),(R Z3119 u128 128),Z6886,(R u71 Z1167 71)⟩⟩,⟨⟨(R u65 Z63 65),(R u102 Z1757 102),Z3780,(R (R Z7688 u28 28) u31 31)⟩,⟨(R u76 Z582 76),(R u48 (R u47 Z2455 47) 48),(R (R Z5122 u20 20) u84 84),(R u76 Z582 76)⟩,⟨Z897,(R u62 Z2781 62),Z6262,Z897⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z3352,Z6925,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z290,(R u36 Z1838 36),Z3873,(R Z7765 u28 28)⟩,⟨(R u76 Z598 76),Z2556,(R (R Z5188 u20 20) u84 84),(R u76 Z598 76)⟩,⟨Z1023,(R u121 Z2949 121),Z6622,Z1023⟩,⟨(R u76 Z1426 76),Z3427,(R Z7072 u28 28),(R u76 Z1426 76)⟩⟩,⟨⟨(R u1 Z398 1),(R u121 Z2119 121),(R (R Z4916 u20 20) u84 84),(R u1 Z398 1)⟩,⟨(R Z700 u110 110),Z2619,(R (R Z5464 u43 43) u107 107),(R Z700 u110 110)⟩,⟨Z1114,(R u57 Z3022 57),Z6835,Z1114⟩,⟨(R (R Z1603 u93 93) u127 127),Z3564,Z7299,(R (R Z1603 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u65 Z1695 65),Z3647,(R Z7589 u28 28)⟩,⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R u48 (R u36 Z2259 36) 48),(R (R (R (R Z5064 u20 20) u43 43) u84 84) u107 107),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R u65 Z845 65),(R u120 Z2703 120),Z5998,(R u65 Z845 65)⟩,⟨(R u71 Z1174 71),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z6890,(R u71 Z1174 71)⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z1814 u67 67) u100 100) u103 103),Z3830,(R (R Z7733 u28 28) u31 31)⟩,⟨(R u76 Z586 76),Z2507,(R (R Z5151 u20 20) u84 84),(R u76 Z586 76)⟩,⟨(R (R Z914 u84 84) u90 90),(R u63 Z2843 63),(R Z6362 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u31 31),Z3373,Z6939,(R (R (R Z1363 u25 25) u28 28) u31 31)⟩⟩,⟨⟨(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15) u39 39),(R (R (R Z1894 u5 5) u38 38) u39 39),Z3877,(R Z7778 u31 31)⟩,⟨(R u109 Z632 109),(R Z2581 u58 58),Z5237,(R u109 Z632 109)⟩,⟨Z1056,(R u121 Z2955 121),Z6694,Z1056⟩,⟨(R (R Z1442 u84 84) u90 90),Z3451,Z7078,(R (R Z1442 u84 84) u90 90)⟩⟩,⟨⟨(R u65 Z422 65),Z2145,Z4924,(R u65 Z422 65)⟩,⟨(R u71 Z733 71),Z2645,(R (R Z5477 u43 43) u107 107),(R u71 Z733 71)⟩,⟨(R Z1126 u118 118),(R u121 Z3048 121),(R Z6841 u28 28),(R Z1126 u118 118)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z3570,(R Z7413 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u65 Z1704 65),Z3663,(R Z7595 u28 28)⟩,⟨(R u76 Z525 76),(R (R (R (R u109 Z2342 109) u110 110) u111 111) u125 125),(R (R Z5071 u20 20) u84 84),(R u76 Z525 76)⟩,⟨(R u65 Z853 65),Z2735,(R Z6062 u28 28),(R u65 Z853 65)⟩,⟨(R u120 Z1212 120),Z3323,Z6894,(R u120 Z1212 120)⟩⟩,⟨⟨(R u65 Z71 65),(R u36 Z1821 36),Z3858,(R (R Z7739 u28 28) u31 31)⟩,⟨(R u76 Z590 76),(R u121 Z2535 121),(R (R (R (R Z5159 u20 20) u43 43) u84 84) u107 107),(R u76 Z590 76)⟩,⟨(R (R Z940 u3 3) u20 20),(R (R Z2877 u103 103) u127 127),Z6486,(R (R Z940 u3 3) u20 20)⟩,⟨Z1379,Z3384,(R Z6982 u28 28),Z1379⟩⟩,⟨⟨(R u7 Z336 7),(R u104 (R u102 Z1951 102) 104),Z3881,(R Z7793 u31 31)⟩,⟨Z654,Z2589,Z5271,Z654⟩,⟨Z1077,(R u121 Z2962 121),(R Z6721 u28 28),Z1077⟩,⟨(R u126 Z1541 126),Z3505,(R Z7130 u28 28),(R u126 Z1541 126)⟩⟩,⟨⟨(R u65 Z430 65),Z2164,Z4956,(R u65 Z430 65)⟩,⟨(R u71 Z748 71),Z2661,(R (R Z5621 u43 43) u107 107),(R u71 Z748 71)⟩,⟨(R u7 Z1132 7),(R (R Z3092 u58 58) u64 64),(R Z6849 u31 31),(R u7 Z1132 7)⟩,⟨(R Z1654 u128 128),Z3579,(R Z7459 u31 31),(R Z1654 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u1 Z1663 1),Z3614,(R Z7523 u28 28)⟩,⟨(R u76 Z470 76),Z2186,(R (R Z5012 u43 43) u107 107),(R u76 Z470 76)⟩,⟨(R u76 Z796 76),Z2668,(R (R Z5759 u43 43) u107 107),(R u76 Z796 76)⟩,⟨(R u71 Z1158 71),Z3106,Z6879,(R u71 Z1158 71)⟩⟩,⟨⟨(R u1 Z42 1),Z1746,Z3763,(R Z7604 u31 31)⟩,⟨(R u76 Z579 76),(R u62 (R u48 Z2360 48) 62),(R (R Z5117 u20 20) u84 84),(R u76 Z579 76)⟩,⟨(R u26 Z873 26),(R (R Z2767 u118 118) u125 125),Z6162,(R u26 Z873 26)⟩,⟨(R u121 Z1277 121),Z3339,(R Z6922 u28 28),(R u121 Z1277 121)⟩⟩,⟨⟨(R Z268 u5 5),(R u36 Z1832 36),Z3864,(R Z7750 u28 28)⟩,⟨(R u76 Z595 76),(R u121 Z2547 121),(R (R Z5179 u20 20) u84 84),(R u76 Z595 76)⟩,⟨(R (R Z966 u67 67) u84 84),(R u57 Z2940 57),(R Z6570 u31 31),(R (R Z966 u67 67) u84 84)⟩,⟨Z1391,Z3422,(R Z7059 u31 31),Z1391⟩⟩,⟨⟨(R u1 Z389 1),(R u57 Z2091 57),(R (R Z4911 u20 20) u84 84),Z7828⟩,⟨Z686,(R Z2611 u118 118),(R (R Z5283 u43 43) u107 107),Z686⟩,⟨Z1103,(R u126 (R u121 Z2997 121) 126),(R Z6796 u28 28),Z1103⟩,⟨Z1585,Z3546,(R Z7261 u31 31),Z1585⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u65 Z1689 65),Z3619,(R Z7535 u31 31)⟩,⟨(R u76 Z481 76),(R u48 (R u36 Z2253 36) 48),(R (R Z5058 u20 20) u84 84),(R u76 Z481 76)⟩,⟨(R u1 Z823 1),(R u120 Z2693 120),Z5962,(R u1 Z823 1)⟩,⟨(R u71 Z1169 71),(R Z3120 u128 128),Z6887,(R u71 Z1169 71)⟩⟩,⟨⟨(R u65 Z64 65),(R Z1762 u100 100),Z3803,(R Z7695 u28 28)⟩,⟨(R u76 Z583 76),(R u48 (R u47 Z2458 47) 48),(R (R Z5123 u20 20) u84 84),(R u76 Z583 76)⟩,⟨Z909,(R u62 Z2790 62),(R Z6310 u28 28),Z909⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z3353,(R Z6936 u28 28),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩⟩,⟨⟨(R u102 Z291 102),(R (R u36 Z1841 36) u40 40),Z3874,(R Z7769 u31 31)⟩,⟨Z599,Z2560,Z5209,Z599⟩,⟨(R u29 Z1032 29),(R u121 Z2951 121),Z6638,(R u29 Z1032 29)⟩,⟨Z1427,Z3428,(R Z7073 u31 31),Z1427⟩⟩,⟨⟨(R u65 Z415 65),(R u121 (R u109 Z2126 109) 121),(R (R Z4917 u20 20) u84 84),(R u65 Z415 65)⟩,⟨(R Z702 u110 110),Z2620,Z5467,(R Z702 u110 110)⟩,⟨Z1119,(R u63 (R u57 Z3029 57) 63),Z6837,Z1119⟩,⟨(R (R Z1605 u93 93) u127 127),Z3566,Z7300,(R (R Z1605 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u65 Z1698 65),Z3649,(R Z7590 u28 28)⟩,⟨(R (R (R (R Z515 u3 3) u12 12) u15 15) u43 43),(R u76 Z2284 76),(R (R Z5067 u20 20) u84 84),(R (R (R (R Z515 u3 3) u12 12) u15 15) u43 43)⟩,⟨(R u65 Z847 65),(R (R Z2716 u84 84) u100 100),Z6002,(R u65 Z847 65)⟩,⟨(R u71 Z1175 71),(R u126 Z3206 126),(R Z6891 u28 28),(R u71 Z1175 71)⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),Z3833,(R (R Z7734 u28 28) u31 31)⟩,⟨(R u76 Z587 76),(R u57 Z2509 57),(R (R Z5152 u20 20) u84 84),(R u76 Z587 76)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z2848 u39 39) u56 56),Z6386,(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u31 31),Z3375,(R Z6949 u28 28),(R (R (R Z1364 u25 25) u28 28) u31 31)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z1897 u5 5) u39 39) u45 45),Z3878,(R Z7780 u31 31)⟩,⟨(R (R Z646 u69 69) u93 93),(R Z2582 u58 58),Z5241,(R (R Z646 u69 69) u93 93)⟩,⟨(R (R Z1070 u69 69) u93 93),(R u121 Z2956 121),Z6713,(R (R Z1070 u69 69) u93 93)⟩,⟨(R (R (R (R u29 (R Z1469 u25 25) 29) u30 30) u31 31) u61 61),Z3456,(R Z7097 u28 28),(R (R (R (R u29 (R Z1469 u25 25) 29) u30 30) u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R Z2157 u58 58),Z4931,(R u65 Z424 65)⟩,⟨(R u71 Z739 71),Z2646,(R (R Z5608 u43 43) u107 107),(R u71 Z739 71)⟩,⟨(R Z1127 u118 118),(R u121 Z3059 121),(R Z6844 u28 28),(R Z1127 u118 118)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z3572,(R (R Z7444 u28 28) u31 31),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1712,Z3713,(R Z7596 u28 28)⟩,⟨(R (R Z545 u67 67) u107 107),(R (R (R (R u109 Z2344 109) u110 110) u111 111) u125 125),(R (R Z5092 u20 20) u84 84),(R (R Z545 u67 67) u107 107)⟩,⟨(R u65 Z854 65),(R Z2740 u61 61),Z6086,(R u65 Z854 65)⟩,⟨(R u120 Z1217 120),Z3324,Z6895,(R u120 Z1217 120)⟩⟩,⟨⟨Z141,(R u36 Z1822 36),Z3859,(R (R Z7740 u28 28) u31 31)⟩,⟨(R u76 Z591 76),(R u121 Z2538 121),(R (R (R (R Z5160 u20 20) u43 43) u84 84) u107 107),(R u76 Z591 76)⟩,⟨Z954,(R u120 (R u104 Z2910 104) 120),(R Z6538 u28 28),Z954⟩,⟨Z1384,Z3385,(R (R Z6992 u28 28) u31 31),Z1384⟩⟩,⟨⟨(R u7 Z337 7),(R u104 (R u102 Z1954 102) 104),Z3882,(R Z7796 u31 31)⟩,⟨Z657,Z2596,Z5273,Z657⟩,⟨Z1079,(R u121 Z2963 121),Z6732,Z1079⟩,⟨(R u126 Z1542 126),Z3506,(R Z7135 u28 28),(R u126 Z1542 126)⟩⟩,⟨⟨(R u65 Z431 65),Z2171,(R (R Z4957 u43 43) u107 107),(R u65 Z431 65)⟩,⟨Z758,Z2662,(R (R Z5623 u43 43) u107 107),Z758⟩,⟨(R u7 Z1135 7),(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6852 u31 31),(R u7 Z1135 7)⟩,⟨(R Z1655 u128 128),Z3589,(R Z7491 u28 28),(R Z1655 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u1 Z1666 1),Z3615,(R Z7524 u28 28)⟩,⟨Z473,(R Z2187 u110 110),(R (R Z5023 u43 43) u107 107),Z473⟩,⟨(R (R Z808 u72 72) u112 112),(R u36 Z2669 36),Z5775,(R (R Z808 u72 72) u112 112)⟩,⟨(R u71 Z1161 71),Z3117,Z6884,(R u71 Z1161 71)⟩⟩,⟨⟨(R u1 Z45 1),(R u102 Z1755 102),Z3776,(R Z7633 u28 28)⟩,⟨(R u76 Z580 76),(R u62 (R u48 Z2364 48) 62),(R (R (R (R Z5118 u20 20) u43 43) u84 84) u107 107),(R u76 Z580 76)⟩,⟨(R u26 Z882 26),(R (R Z2770 u118 118) u125 125),Z6218,(R u26 Z882 26)⟩,⟨(R (R Z1282 u90 90) u93 93),Z3341,(R Z6923 u31 31),(R (R Z1282 u90 90) u93 93)⟩⟩,⟨⟨(R (R Z269 u5 5) u38 38),(R u36 Z1833 36),Z3866,(R Z7752 u28 28)⟩,⟨(R u76 Z596 76),(R u121 Z2548 121),(R (R Z5181 u20 20) u84 84),(R u76 Z596 76)⟩,⟨(R (R Z967 u67 67) u84 84),(R u57 Z2945 57),Z6602,(R (R Z967 u67 67) u84 84)⟩,⟨Z1392,Z3424,Z7060,Z1392⟩⟩,⟨⟨(R u1 Z392 1),(R u121 (R u109 Z2115 109) 121),(R (R (R (R Z4912 u20 20) u43 43) u84 84) u107 107),(R u1 Z392 1)⟩,⟨Z692,(R Z2612 u118 118),Z5303,Z692⟩,⟨Z1105,(R u63 (R u57 Z3019 57) 63),(R Z6808 u28 28),Z1105⟩,⟨(R (R Z1601 u93 93) u127 127),Z3550,(R Z7297 u28 28),(R (R Z1601 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u65 Z1692 65),Z3620,(R Z7578 u28 28)⟩,⟨Z484,(R u48 Z2254 48),(R (R Z5060 u20 20) u84 84),Z484⟩,⟨(R u65 Z840 65),Z2694,Z5974,(R u65 Z840 65)⟩,⟨(R u71 Z1171 71),(R Z3123 u128 128),Z6888,(R u71 Z1171 71)⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1791 u3 3) u39 39) u43 43),Z3823,(R Z7696 u28 28)⟩,⟨(R u76 Z584 76),(R u48 (R u47 Z2461 47) 48),(R (R Z5125 u20 20) u84 84),(R u76 Z584 76)⟩,⟨(R (R Z911 u84 84) u90 90),Z2825,Z6334,(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z3357,(R Z6937 u31 31),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u102 Z293 102),Z1871,Z3875,(R Z7772 u31 31)⟩,⟨(R (R (R Z621 u5 5) u15 15) u45 45),Z2572,(R (R Z5213 u43 43) u107 107),(R (R (R Z621 u5 5) u15 15) u45 45)⟩,⟨(R Z1046 u5 5),(R u121 Z2952 121),Z6646,(R Z1046 u5 5)⟩,⟨(R u76 Z1430 76),Z3443,Z7074,(R u76 Z1430 76)⟩⟩,⟨⟨(R u65 Z418 65),(R u121 (R u109 Z2128 109) 121),(R (R Z4919 u20 20) u84 84),(R u65 Z418 65)⟩,⟨(R Z703 u110 110),Z2623,Z5469,(R Z703 u110 110)⟩,⟨(R Z1124 u118 118),(R u63 (R u57 Z3031 57) 63),(R (R Z6839 u28 28) u31 31),(R Z1124 u118 118)⟩,⟨Z1606,Z3568,(R Z7322 u28 28),Z1606⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u65 Z1700 65),Z3654,(R Z7591 u28 28)⟩,⟨(R (R (R (R Z518 u3 3) u12 12) u15 15) u43 43),(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R Z5068 u20 20) u84 84),(R (R (R (R Z518 u3 3) u12 12) u15 15) u43 43)⟩,⟨(R u65 Z849 65),Z2719,Z6014,(R u65 Z849 65)⟩,⟨Z1182,(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),(R Z6892 u31 31),Z1182⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1817 u67 67) u103 103) u107 107),Z3835,(R (R Z7735 u28 28) u31 31)⟩,⟨(R u76 Z588 76),(R u57 Z2512 57),(R (R Z5153 u20 20) u84 84),(R u76 Z588 76)⟩,⟨Z932,(R u120 Z2852 120),Z6394,Z932⟩,⟨Z1372,Z3376,(R Z6961 u28 28),Z1372⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72) u103 103),(R u109 (R u102 Z1902 102) 109),Z3879,(R Z7781 u31 31)⟩,⟨Z652,(R Z2585 u58 58),Z5243,Z652⟩,⟨(R (R Z1075 u69 69) u93 93),(R u121 Z2957 121),Z6715,(R (R Z1075 u69 69) u93 93)⟩,⟨(R (R (R (R u29 (R Z1470 u25 25) 29) u30 30) u31 31) u61 61),Z3471,(R (R Z7128 u28 28) u31 31),(R (R (R (R u29 (R Z1470 u25 25) 29) u30 30) u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),(R Z2159 u58 58),Z4933,(R u65 Z427 65)⟩,⟨(R u71 Z742 71),Z2658,Z5611,(R u71 Z742 71)⟩,⟨(R Z1128 u118 118),(R (R Z3069 u107 107) u127 127),(R Z6847 u28 28),(R Z1128 u118 118)⟩,⟨Z1635,Z3574,(R Z7451 u28 28),Z1635⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u36 Z1726 36),Z3715,(R Z7598 u31 31)⟩,⟨(R u76 Z576 76),(R (R (R (R u109 Z2345 109) u110 110) u111 111) u125 125),(R (R (R (R Z5093 u20 20) u43 43) u84 84) u107 107),(R u76 Z576 76)⟩,⟨(R u65 Z856 65),(R Z2744 u61 61),Z6094,(R u65 Z856 65)⟩,⟨(R u120 Z1223 120),Z3326,Z6897,(R u120 Z1223 120)⟩⟩,⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R u36 Z1826 36),Z3860,(R Z7741 u28 28)⟩,⟨(R u76 Z592 76),(R u121 Z2541 121),(R (R (R (R Z5161 u20 20) u43 43) u84 84) u107 107),(R u76 Z592 76)⟩,⟨Z958,(R u120 (R u104 Z2914 104) 120),(R Z6542 u28 28),Z958⟩,⟨Z1388,Z3386,(R Z6999 u28 28),Z1388⟩⟩,⟨⟨(R u7 Z339 7),(R u104 (R u102 Z1963 102) 104),Z3886,Z7799⟩,⟨Z663,Z2602,Z5275,Z663⟩,⟨Z1082,(R (R u121 Z2964 121) u125 125),Z6733,Z1082⟩,⟨(R u126 Z1546 126),Z3519,(R Z7217 u28 28),(R u126 Z1546 126)⟩⟩,⟨⟨Z436,Z2177,Z4981,Z436⟩,⟨(R u48 Z774 48),Z2663,Z5639,(R u48 Z774 48)⟩,⟨(R u7 Z1139 7),(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6854 u31 31),(R u7 Z1139 7)⟩,⟨(R Z1656 u128 128),Z3591,(R Z7502 u28 28),(R Z1656 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R u1 Z1668 1),Z3616,(R Z7529 u28 28)⟩,⟨(R u76 Z477 76),(R Z2188 u110 110),Z5043,(R u76 Z477 76)⟩,⟨(R u1 Z814 1),(R u36 Z2674 36),(R (R Z5805 u43 43) u107 107),(R u1 Z814 1)⟩,⟨(R u71 Z1163 71),(R Z3118 u128 128),Z6885,(R u71 Z1163 71)⟩⟩,⟨⟨(R u65 Z62 65),(R u102 Z1756 102),Z3778,(R (R Z7643 u28 28) u31 31)⟩,⟨(R u76 Z581 76),(R u62 Z2367 62),(R (R Z5121 u20 20) u84 84),(R u76 Z581 76)⟩,⟨(R u26 Z884 26),(R u62 Z2777 62),Z6226,(R u26 Z884 26)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z3351,Z6924,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R (R Z270 u5 5) u38 38),(R u36 Z1834 36),Z3868,(R Z7764 u28 28)⟩,⟨(R u76 Z597 76),(R u121 Z2551 121),(R (R Z5185 u20 20) u84 84),(R u76 Z597 76)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z6614,(R (R Z968 u67 67) u84 84)⟩,⟨Z1393,Z3425,Z7061,Z1393⟩⟩,⟨⟨(R u1 Z396 1),(R u121 Z2117 121),(R (R Z4915 u20 20) u84 84),(R u1 Z396 1)⟩,⟨Z695,Z2613,Z5437,Z695⟩,⟨Z1108,(R u57 Z3020 57),(R Z6829 u28 28),Z1108⟩,⟨(R (R Z1602 u93 93) u127 127),Z3563,(R Z7298 u31 31),(R (R Z1602 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u65 Z1694 65),Z3645,(R (R Z7588 u28 28) u31 31)⟩,⟨(R Z491 u90 90),(R u36 Z2256 36),(R (R Z5063 u20 20) u84 84),(R Z491 u90 90)⟩,⟨(R u65 Z843 65),(R u120 Z2697 120),(R Z5990 u28 28),(R u65 Z843 65)⟩,⟨(R u71 Z1172 71),(R u62 Z3191 62),Z6889,(R u71 Z1172 71)⟩⟩,⟨⟨(R u65 Z66 65),(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),Z3825,(R Z7701 u31 31)⟩,⟨(R u76 Z585 76),(R (R u48 (R Z2480 u40 40) 48) u64 64),(R (R (R (R Z5148 u20 20) u43 43) u84 84) u107 107),(R u76 Z585 76)⟩,⟨(R (R Z912 u84 84) u90 90),(R u63 Z2836 63),Z6342,(R (R Z912 u84 84) u90 90)⟩,⟨Z1341,Z3372,Z6938,Z1341⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R (R Z1893 u5 5) u38 38) u39 39) u45 45),Z3876,(R Z7774 u31 31)⟩,⟨(R u109 Z629 109),Z2573,Z5216,(R u109 Z629 109)⟩,⟨Z1050,(R u121 Z2953 121),Z6666,Z1050⟩,⟨(R u76 Z1439 76),Z3446,Z7075,(R u76 Z1439 76)⟩⟩,⟨⟨(R u65 Z421 65),Z2141,Z4922,(R u65 Z421 65)⟩,⟨(R Z704 u110 110),Z2632,(R (R Z5475 u43 43) u107 107),(R Z704 u110 110)⟩,⟨(R Z1125 u118 118),(R u121 Z3046 121),(R Z6840 u28 28),(R Z1125 u118 118)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z3569,(R (R Z7353 u28 28) u31 31),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u65 Z1701 65),Z3661,(R Z7593 u28 28)⟩,⟨(R u76 Z522 76),(R u109 Z2339 109),(R (R Z5069 u20 20) u84 84),(R u76 Z522 76)⟩,⟨(R u65 Z851 65),Z2723,Z6022,(R u65 Z851 65)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z6893,(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z70 65),(R u36 Z1820 36),Z3854,(R (R Z7737 u28 28) u31 31)⟩,⟨(R u76 Z589 76),(R u57 Z2518 57),(R (R Z5155 u20 20) u84 84),(R u76 Z589 76)⟩,⟨(R (R Z938 u3 3) u20 20),(R u120 Z2858 120),(R Z6410 u28 28),(R (R Z938 u3 3) u20 20)⟩,⟨Z1377,Z3382,(R Z6972 u28 28),Z1377⟩⟩,⟨⟨(R u7 Z335 7),(R u109 (R u102 Z1905 102) 109),Z3880,(R Z7792 u31 31)⟩,⟨Z653,(R Z2586 u58 58),(R (R Z5268 u43 43) u107 107),Z653⟩,⟨Z1076,(R u121 Z2961 121),Z6716,Z1076⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z3498,(R Z7129 u28 28),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),(R Z2162 u58 58),Z4953,(R u65 Z428 65)⟩,⟨(R u71 Z745 71),Z2660,(R (R Z5619 u43 43) u107 107),(R u71 Z745 71)⟩,⟨Z1129,Z3071,(R Z6848 u31 31),Z1129⟩,⟨Z1637,Z3575,(R Z7457 u31 31),Z1637⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u102 Z1743 102),Z3756,(R Z7601 u31 31)⟩,⟨(R u76 Z577 76),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R Z5096 u20 20) u84 84),(R u76 Z577 76)⟩,⟨Z859,Z2761,(R Z6130 u28 28),Z859⟩,⟨(R (R Z1229 u72 72) u84 84),Z3333,Z6899,(R (R Z1229 u72 72) u84 84)⟩⟩,⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R u36 Z1827 36),Z3861,(R Z7744 u28 28)⟩,⟨(R u76 Z593 76),(R u121 Z2542 121),(R (R (R (R Z5163 u20 20) u43 43) u84 84) u107 107),(R u76 Z593 76)⟩,⟨Z961,(R u120 (R u104 Z2923 104) 120),(R Z6554 u28 28),Z961⟩,⟨Z1389,Z3388,(R Z7000 u28 28),Z1389⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R Z4904 u20 20) u84 84),Z7801⟩,⟨(R Z678 u30 30),(R Z2607 u118 118),(R (R Z5279 u43 43) u107 107),(R Z678 u30 30)⟩,⟨Z1088,(R u126 (R u121 Z2992 121) 126),(R Z6738 u28 28),Z1088⟩,⟨(R (R Z1547 u90 90) u93 93),Z3525,(R (R Z7248 u28 28) u31 31),(R (R Z1547 u90 90) u93 93)⟩⟩,⟨⟨Z440,(R Z2183 u110 110),(R (R Z4982 u43 43) u107 107),Z440⟩,⟨(R (R Z779 u12 12) u15 15),Z2664,(R (R Z5755 u43 43) u107 107),(R (R Z779 u12 12) u15 15)⟩,⟨(R u7 Z1145 7),(R (R (R Z3097 u28 28) u58 58) u64 64),Z6859,(R u7 Z1145 7)⟩,⟨(R Z1657 u128 128),Z3596,(R Z7512 u28 28),(R Z1657 u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12212 ok12212)
