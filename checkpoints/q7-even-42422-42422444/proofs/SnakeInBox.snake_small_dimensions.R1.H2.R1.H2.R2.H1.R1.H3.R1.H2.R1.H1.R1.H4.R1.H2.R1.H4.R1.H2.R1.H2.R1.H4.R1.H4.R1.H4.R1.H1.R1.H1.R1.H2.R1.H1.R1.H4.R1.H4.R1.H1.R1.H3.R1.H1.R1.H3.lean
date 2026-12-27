import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s28576 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981870489734168604) (lf 57349) (lf 57349)) (node (lf 15235063971) (lf 1026915279751823404) (lf 15235063971) (lf 15235063971)) (node (lf 119310502125765) (lf 7305649318299359805448) (lf 119310502125765) (lf 119310502125765)) (lf 15973564586)) (node (node (lf 9740205152082650513412) (lf 954868679756480523) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 90673421238057828838834188) (lf 1008922876978036790) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430150867) (lf 7305658332095684329492) (lf 14430150867) (lf 14430150867)) (lf 136904835801273)) (node (node (lf 10537312403) (lf 1116978477548240924) (lf 10537312403) (lf 10537312403)) (node (lf 12349374612) (lf 8855392024062220468288) (lf 12349374612) (lf 12349374612)) (node (lf 136904298930391) (lf 8560181050895361425440) (lf 136904298930391) (lf 136904298930391)) (lf 3277083)) (node (node (lf 981870491076804746) (lf 100059450884136) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 13356277955) (lf 136354475212902) (lf 13356277955) (lf 13356277955)) (node (lf 1876195) (lf 8191327255104513048646) (lf 1876195) (lf 1876195)) (lf 3490135))) (node (node (node (lf 1204357) (lf 125353654517800) (lf 1204357) (lf 1204357)) (node (lf 15369347237) (lf 9150485875051465343020) (lf 15369347237) (lf 15369347237)) (node (lf 1663051) (lf 882806691161735176) (lf 1663051) (lf 1663051)) (lf 62129856913457)) (node (node (lf 1206980094170578948) (lf 1116998268757737483) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 3154468903) (lf 1080963973644075062) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530437) (lf 828753600967917590) (lf 119311307530437) (lf 119311307530437)) (lf 17249018081)) (node (node (lf 10256632915856606773254) (lf 1008906382558543900) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1107986675685179542) (lf 8855464081656258527296) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12765570287955625001034) (lf 882806693175001126) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3309863)) (node (node (lf 88521223348365) (lf 954868679756480552) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907571876035) (lf 5534653800828964536328) (lf 125907571876035) (lf 125907571876035)) (lf 1044961022799544484) (lf 3457381))) (node (node (node (lf 2483101701) (lf 1026915279751708683) (lf 2483101701) (lf 2483101701)) (node (lf 95668720124038) (lf 1117015864433901612) (lf 95668720124038) (lf 95668720124038)) (node (lf 14765605004) (lf 8560199052099731406856) (lf 14765605004) (lf 14765605004)) (lf 679987)) (node (node (lf 1433739) (lf 981902375571374166) (lf 1433739) (lf 1433739)) (node (lf 35737416605737) (lf 1080973869248479290) (lf 35737416605737) (lf 35737416605737)) (node (lf 65426780905495) (lf 8781541974282720559126) (lf 65426780905495) (lf 65426780905495)) (lf 3178761)) (node (node (lf 12416458903) (lf 8412580074508629049372) (lf 12416458903) (lf 12416458903)) (node (lf 4094124077) (lf 1080973869248725064) (lf 4094124077) (lf 4094124077)) (node (lf 1810651) (lf 7969903260431649685546) (lf 1810651) (lf 1810651)) (lf 3162431)) (node (node (lf 6375596055) (lf 981902372551442472) (lf 6375596055) (lf 6375596055)) (node (lf 47834058006599) (lf 828743704423596040) (lf 47834058006599) (lf 47834058006599)) (lf 57731273498665) (lf 3375481))) (node (node (node (lf 13221666949) (lf 116553870163979) (lf 13221666949) (lf 13221666949)) (node (lf 10920940892388331913224) (lf 7379562420672666271798) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 16040714443) (lf 8191020978444014092300) (lf 16040714443) (lf 16040714443)) (lf 8121147447)) (node (node (lf 1204243) (lf 136354475212811) (lf 1204243) (lf 1204243)) (node (lf 1080969475564863632) (lf 131956428636218) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 9076770979996205891734) (lf 891813891624452122) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293455)) (node (node (lf 972865490509791368) (lf 981870487519576092) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 35738221944865) (lf 1026943874704900182) (lf 35738221944865) (lf 35738221944865)) (node (lf 1008928926708973726) (lf 972885284000301124) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3342663)) (node (node (lf 10805813393) (lf 819749694074175532) (lf 10805813393) (lf 10805813393)) (node (lf 40136939708425) (lf 8559964864919107715080) (lf 40136939708425) (lf 40136939708425)) (lf 66527500509225) (lf 3383707)))) (node (node (node (node (lf 548869) (lf 100059182333963) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 7379562415175108132908) (lf 12013887651) (lf 12013887651)) (node (lf 119310502125705) (lf 7231871349203642138632) (lf 119310502125705) (lf 119310502125705)) (lf 7584194605)) (node (node (lf 900799099506311300) (lf 981890281211904064) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 95119232770189) (lf 8855401025763917086774) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698602707) (lf 7453376399873705295892) (lf 14698602707) (lf 14698602707)) (lf 1121531562716496056)) (node (node (lf 117108525670547) (lf 7822194192156302082076) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691307031) (lf 8412679173491640680512) (lf 3691307031) (lf 3691307031)) (node (lf 123709622493385) (lf 7305658340891777351716) (lf 123709622493385) (lf 123709622493385)) (lf 3211553)) (node (node (lf 18143888236557) (lf 1026920777309929512) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624729795) (lf 9150666049822886068324) (lf 13624729795) (lf 13624729795)) (node (lf 1859747) (lf 8781650087062056714310) (lf 1859747) (lf 1859747)) (lf 3277145))) (node (node (node (lf 1335431) (lf 131950724382760) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 8855392013067104190508) (lf 1368103) (lf 1368103)) (node (lf 1695947) (lf 999900281473581064) (lf 1695947) (lf 1695947)) (lf 13577312605488510992432)) (node (node (lf 11610988677) (lf 981894678989979720) (lf 11610988677) (lf 11610988677)) (node (lf 7449468967) (lf 963875879145439290) (lf 7449468967) (lf 7449468967)) (node (lf 990910679573217476) (lf 8781415873493153955862) (lf 990910679573217476) (lf 990910679573217476)) (lf 17248821441)) (node (node (lf 12282159251) (lf 900805692213379100) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 9150666030031676768320) (lf 16711622839) (lf 16711622839)) (node (lf 122610379350171) (lf 999900283486847014) (lf 122610379350171) (lf 122610379350171)) (lf 3457321)) (node (node (lf 990879889489084556) (lf 1026926274868150312) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14295834821) (lf 6124949611188743929864) (lf 14295834821) (lf 14295834821)) (lf 61029942616135) (lf 3162479))) (node (node (node (lf 4630618117) (lf 864791193073483830) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663461) (lf 1116987273641771052) (lf 26940786663461) (lf 26940786663461)) (node (lf 647243) (lf 5534689831825006821388) (lf 647243) (lf 647243)) (lf 2023603)) (node (node (lf 1695879) (lf 1080981565829988363) (lf 1695879) (lf 1695879)) (node (lf 11215908654132681343016) (lf 1026937269984591930) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 122610110881991) (lf 6493974574551758274586) (lf 122610110881991) (lf 122610110881991)) (lf 3293449)) (node (node (lf 14564139159) (lf 7822320292945868685340) (lf 14564139159) (lf 14564139159)) (node (lf 4094009373) (lf 1008926177526235220) (lf 4094009373) (lf 4094009373)) (node (lf 15101304989) (lf 1071957878195994672) (lf 15101304989) (lf 15101304989)) (lf 3522881)) (node (node (lf 14966595743) (lf 119853613269032) (lf 14966595743) (lf 14966595743)) (node (lf 98531217821735768226848774) (lf 7969660047360073564168) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 66527500755017) (lf 3473785))) (node (node (node (lf 73735) (lf 15032860683) (lf 73735) (lf 73735)) (node (lf 10994520702000933650442) (lf 1008911881861595190) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7583948873) (lf 7305631306099873546252) (lf 7583948873) (lf 7583948873)) (lf 7986798679)) (node (node (lf 10134659219) (lf 1080989264223535204) (lf 10134659219) (lf 10134659219)) (node (lf 1499315) (lf 136347495743546) (lf 1499315) (lf 1499315)) (node (lf 48934106603593) (lf 7969885237237047148570) (lf 48934106603593) (lf 48934106603593)) (lf 3227925)) (node (node (lf 972878685320413320) (lf 123155772129308) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 141300197695649) (lf 1026943874973335642) (lf 141300197695649) (lf 141300197695649)) (node (lf 123710025212121) (lf 1044943977549987910) (lf 123710025212121) (lf 123710025212121)) (lf 3244363)) (node (node (lf 15100813457) (lf 8043600165833586163756) (lf 15100813457) (lf 15100813457)) (node (lf 48933166964745) (lf 8559982879317617229832) (lf 48933166964745) (lf 48933166964745)) (lf 136905372803273) (lf 85770966892555)))) (node (node (node (node (lf 286731) (lf 105562176487464) (lf 286731) (lf 286731)) (node (lf 55528088969251) (lf 1008911881190506540) (lf 55528088969251) (lf 55528088969251)) (node (lf 128106595131529) (lf 8191102041038283653128) (lf 128106595131529) (lf 128106595131529)) (lf 62129856897071)) (node (node (lf 352267) (lf 1026926274868150283) (lf 352267) (lf 352267)) (node (lf 96768634470540) (lf 8855419040162426601526) (lf 96768634470540) (lf 96768634470540)) (node (lf 14698569875) (lf 5903651740395191353366) (lf 14698569875) (lf 14698569875)) (lf 892989)) (node (node (lf 1220741) (lf 8855211860285916020764) (lf 1220741) (lf 1220741)) (node (lf 101717107859607) (lf 1008926176184057920) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885013) (lf 1044936279626416164) (lf 16711885013) (lf 16711885013)) (lf 3178789)) (node (node (lf 33537319477269) (lf 116553870164008) (lf 33537319477269) (lf 33537319477269)) (node (lf 1613893) (lf 909801899371872264) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 8781695132953935151192) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162463))) (node (node (node (lf 1597579) (lf 864785695515344940) (lf 1597579) (lf 1597579)) (node (lf 56628540153895) (lf 1008926174841880620) (lf 56628540153895) (lf 56628540153895)) (node (lf 13893198019) (lf 7969876220142187741192) (lf 13893198019) (lf 13893198019)) (lf 140753663541480)) (node (node (lf 647199) (lf 1117002667811340360) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 105559961894970) (lf 16040468655) (lf 16040468655)) (node (lf 990910679573102740) (lf 8781442895090918227990) (lf 990910679573102740) (lf 990910679573102740)) (lf 3227907)) (node (node (lf 14429905047) (lf 85768752545820) (lf 14429905047) (lf 14429905047)) (node (lf 1581241) (lf 8412670170690432434248) (lf 1581241) (lf 1581241)) (node (lf 999920078253801626) (lf 7969885243834116915238) (lf 999920078253801626) (lf 999920078253801626)) (lf 3309867)) (node (node (lf 2214846491) (lf 123158724673576) (lf 2214846491) (lf 2214846491)) (node (lf 125907571875973) (lf 7969624018563054534664) (lf 125907571875973) (lf 125907571875973)) (lf 108203214782563847118798918) (lf 3441009))) (node (node (node (lf 9463472261) (lf 123157517230134) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128487) (lf 954863182198292534) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302214727) (lf 6124985642184786214924) (lf 5302214727) (lf 5302214727)) (lf 135255098540210)) (node (node (lf 7600842271574581133446) (lf 1080983764853276683) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132504104607919) (lf 1080981565829988410) (lf 132504104607919) (lf 132504104607919)) (node (lf 122609976631495) (lf 7305658335394219212826) (lf 122609976631495) (lf 122609976631495)) (lf 3244301)) (node (node (lf 12416360585) (lf 8855337961075482624028) (lf 12416360585) (lf 12416360585)) (node (lf 532535) (lf 9150566961834990714964) (lf 532535) (lf 532535)) (node (lf 1826911) (lf 7969885249331675054128) (lf 1826911) (lf 1826911)) (lf 3227973)) (node (node (lf 1318945) (lf 131956428636200) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 5903633718300100444168) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 62129454227529) (lf 3219847))) (node (node (node (lf 1122439) (lf 6845579275) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 9150449851752004452406) (lf 1417261) (lf 1417261)) (node (lf 184725470298184) (lf 7453376395475658784780) (lf 184725470298184) (lf 184725470298184)) (lf 16712130743)) (node (node (lf 14161207443) (lf 1117024658312331376) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 1008916280579260480) (lf 12282388627) (lf 12282388627)) (node (lf 1549287205854937160) (lf 828753601639006240) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3211543)) (node (node (lf 85232590831888008332066826) (lf 864785690750451752) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140750441873568) (lf 1026940568653824090) (lf 140750441873568) (lf 140750441873568)) (node (lf 141302345490593) (lf 1044953873154637912) (lf 141302345490593) (lf 141302345490593)) (lf 3244369)) (node (node (lf 2617548835) (lf 8855256905078282829868) (lf 2617548835) (lf 2617548835)) (node (lf 4899512329) (lf 828750301493461000) (lf 4899512329) (lf 4899512329)) (lf 136355080077512) (lf 117656804573195)))) (node (node (node (node (lf 548899) (lf 117656804573224) (lf 548899) (lf 548899)) (node (lf 11611185315) (lf 9150449846254446313516) (lf 11611185315) (lf 11611185315)) (node (lf 1044945627757707400) (lf 7305703361494888349704) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16175194287)) (node (node (lf 1400971) (lf 1080969472745799744) (lf 1400971) (lf 1400971)) (node (lf 3288719403) (lf 1080987068085960758) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726248130400632852) (lf 7305631311597431685142) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2097372)) (node (node (lf 14295474325) (lf 7379517370382741323804) (lf 14295474325) (lf 14295474325)) (node (lf 828762948696850582) (lf 9150566950839874437184) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 16711885001) (lf 828759099599880230) (lf 16711885001) (lf 16711885001)) (lf 3162407)) (node (node (lf 88521223397525) (lf 6845579304) (lf 88521223397525) (lf 88521223397525)) (node (lf 11953868501719538221060) (lf 101166881873968) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 125909316706469) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 963864884028997643) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952419553286) (lf 9150566939844758159404) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14832722061) (lf 7969885227341442498568) (lf 14832722061) (lf 14832722061)) (lf 140753663492272)) (node (node (lf 1302673) (lf 123159530078219) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 963880277192015930) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 1071957876451164182) (lf 48934106488855) (lf 48934106488855)) (lf 3326211)) (node (node (lf 10134659209) (lf 7822284264148849655836) (lf 10134659209) (lf 10134659209)) (node (lf 4094124083) (lf 1117015866312949832) (lf 4094124083) (lf 4094124083)) (node (lf 6241869853) (lf 999900283755282474) (lf 6241869853) (lf 6241869853)) (lf 3244337)) (node (node (lf 2080595991) (lf 1117002666804314152) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182341) (lf 5534689829625983565832) (lf 125908377182341) (lf 125908377182341)) (lf 1908841) (lf 3391859))) (node (node (node (lf 10000375941) (lf 105557411708939) (lf 10000375941) (lf 10000375941)) (node (lf 57727112224777) (lf 1026920777309962294) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449731143) (lf 7231790286609372577804) (lf 7449731143) (lf 7449731143)) (lf 2023543)) (node (node (lf 10805715081) (lf 15033221131) (lf 10805715081) (lf 10805715081)) (node (lf 1080969475564880044) (lf 1080983764853276730) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 135804116066455) (lf 8560054946807259938842) (lf 135804116066455) (lf 135804116066455)) (lf 3162383)) (node (node (lf 14563942537) (lf 9150539909450900865052) (lf 14563942537) (lf 14563942537)) (node (lf 450591) (lf 1117015867118256212) (lf 450591) (lf 450591)) (node (lf 123710025195727) (lf 8191327243009885143088) (lf 123710025195727) (lf 123710025195727)) (lf 3211591)) (node (node (lf 158333969637404) (lf 1117018059967332392) (lf 158333969637404) (lf 158333969637404)) (node (lf 963883583311200390) (lf 828744803935240200) (lf 963883583311200390) (lf 963883583311200390)) (lf 57731139051561) (lf 3441021))) (node (node (node (lf 1122313) (lf 900825487650652224) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 8412616117599299239990) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 8560262104693537964044) (lf 6107603027) (lf 6107603027)) (lf 1693419988264583272)) (node (node (lf 1220629) (lf 954848888546983964) (lf 1220629) (lf 1220629)) (node (lf 12349489316) (lf 8043735284817523802176) (lf 12349489316) (lf 12349489316)) (node (lf 119311441764553) (lf 8191147090228696973344) (lf 119311441764553) (lf 119311441764553)) (lf 3326231)) (node (node (lf 120407194820755) (lf 123156845396008) (lf 120407194820755) (lf 120407194820755)) (node (lf 5033730115) (lf 125359358787684) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214430691488) (lf 7969885260326791331908) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3375445)) (node (node (lf 6644097059) (lf 954857684640153644) (lf 6644097059) (lf 6644097059)) (node (lf 5973286921) (lf 7969714090555602108424) (lf 5973286921) (lf 5973286921)) (lf 16040878251) (lf 864776894657298443))))) (node (node (node (node (node (lf 90117) (lf 123155772399644) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 94564845568044) (lf 11476983971) (lf 11476983971)) (node (lf 128106595147973) (lf 7969732104954111623176) (lf 128106595147973) (lf 128106595147973)) (lf 15168258218)) (node (node (lf 1188989886728839174) (lf 963875882433953856) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 90673421238059478307602444) (lf 9150539923744552026166) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698586323) (lf 891813891221798932) (lf 14698586323) (lf 14698586323)) (lf 1153058410315186392)) (node (node (lf 1220755) (lf 6715389547731715719196) (lf 1220755) (lf 1220755)) (node (lf 1499191) (lf 9150539929242110165056) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 8560262115688654241824) (lf 15101272279) (lf 15101272279)) (lf 3293467)) (node (node (lf 981871590588432522) (lf 864791188308672552) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13624713411) (lf 1117024664016584816) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 8560262136579375169606) (lf 15369789635) (lf 15369789635)) (lf 3178841))) (node (node (node (lf 1335429) (lf 9328967720) (lf 1335429) (lf 1335429)) (node (lf 125905692565637) (lf 8043735273822407524396) (lf 125905692565637) (lf 125905692565637)) (node (lf 1486230763019452426) (lf 891813890416492552) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 7584210993)) (node (node (lf 1206988890263601156) (lf 954873081225707592) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 385067) (lf 9150666024534118629430) (lf 385067) (lf 385067)) (node (lf 121510599237829) (lf 7305658333195195957270) (lf 121510599237829) (lf 121510599237829)) (lf 17249018049)) (node (node (lf 10256777031044682629126) (lf 8412535038512355262492) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1107986125593821334) (lf 9150611986836148224064) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12765570287955625000986) (lf 891813892429758502) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3326247)) (node (node (lf 121506840682637) (lf 963875879145439272) (lf 121506840682637) (lf 121506840682637)) (node (lf 14295802051) (lf 5682227753418909384712) (lf 14295802051) (lf 14295802051)) (lf 125909249589412) (lf 3359079))) (node (node (node (lf 4630585349) (lf 1080958476085461003) (lf 4630585349) (lf 4630585349)) (node (lf 100066766635142) (lf 1026915279886385196) (lf 100066766635142) (lf 100066766635142)) (node (lf 120959836651660) (lf 8191327221019652587528) (lf 120959836651660) (lf 120959836651660)) (lf 13651122103079349665842)) (node (node (lf 1695883) (lf 123159664713814) (lf 1695883) (lf 1695883)) (node (lf 62125695672361) (lf 1117002666804314170) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038939215151174) (lf 8560262110191096102934) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211529)) (node (node (lf 14563942551) (lf 864776897207730204) (lf 14563942551) (lf 14563942551)) (node (lf 4094124061) (lf 1117002666804559944) (lf 4094124061) (lf 4094124061)) (node (lf 14832853149) (lf 891813893100847152) (lf 14832853149) (lf 14832853149)) (lf 3244351)) (node (node (lf 778271) (lf 123159664312360) (lf 778271) (lf 778271)) (node (lf 56630687899719) (lf 7231790284410349322248) (lf 56630687899719) (lf 56630687899719)) (lf 66528037642343) (lf 3408249))) (node (node (node (lf 13221798021) (lf 119852807700491) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 7822284278442500816950) (lf 1400875) (lf 1400875)) (node (lf 14966972615) (lf 8559955859918876213260) (lf 14966972615) (lf 14966972615)) (lf 974951)) (node (node (lf 1543675923) (lf 136354475368568) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 136354475212858) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 1044936278955327514) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326223)) (node (node (lf 972878685320429716) (lf 8855419025868775440412) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1441187618913386528) (lf 123159664443478) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1008928926708908190) (lf 1044942878038360132) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3490121)) (node (node (lf 12953329821) (lf 7084369473998944649260) (lf 12953329821) (lf 12953329821)) (node (lf 5973286983) (lf 5903651732698609958920) (lf 5973286983) (lf 5973286983)) (lf 136905372803301) (lf 3408255)))) (node (node (node (node (lf 155655) (lf 3892641803) (lf 155655) (lf 155655)) (node (lf 15235113123) (lf 7822284272944942678060) (lf 15235113123) (lf 15235113123)) (node (lf 128106595147913) (lf 7305658325498614562824) (lf 128106595147913) (lf 128106595147913)) (lf 7315693613)) (node (node (lf 1138699) (lf 123158188318784) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 9150548930943806783542) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134467) (lf 7969885233938512265236) (lf 14430134467) (lf 14430134467)) (lf 1153058409375531192)) (node (node (lf 14295408787) (lf 8043555121041219354652) (lf 14295408787) (lf 14295408787)) (node (lf 11437512780695877238806) (lf 963875880219361344) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930389) (lf 828759099465662500) (lf 136904298930389) (lf 136904298930389)) (lf 3244321)) (node (node (lf 15944730714125) (lf 1116992771199516712) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161600707) (lf 1117024657037197414) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 8781695123058330501190) (lf 1876069) (lf 1876069)) (lf 3342681))) (node (node (node (lf 1597575) (lf 136348770959400) (lf 1597575) (lf 1597575)) (node (lf 56627600613411) (lf 9150539918246993887276) (lf 56627600613411) (lf 56627600613411)) (node (lf 14698504387) (lf 1044936277747367944) (lf 14698504387) (lf 14698504387)) (lf 141303419363561)) (node (node (lf 11611119757) (lf 123158724673543) (lf 11611119757) (lf 11611119757)) (node (lf 909359) (lf 981890277923356730) (lf 909359) (lf 909359)) (node (lf 990910679573217428) (lf 828759098526138390) (lf 990910679573217428) (lf 990910679573217428)) (lf 1157561459784024256)) (node (node (lf 14429642899) (lf 954848888547131420) (lf 14429642899) (lf 14429642899)) (node (lf 12953526455) (lf 7896161336625625464904) (lf 12953526455) (lf 12953526455)) (node (lf 122610245001371) (lf 1044936279760633894) (lf 122610245001371) (lf 122610245001371)) (lf 3162411)) (node (node (lf 990878240020267148) (lf 105559961894952) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15369576645) (lf 6493884492663606050824) (lf 15369576645) (lf 15369576645)) (lf 61029942616103) (lf 3285391))) (node (node (node (lf 2483200005) (lf 864791188308672523) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 9150666019036560490540) (lf 22542605918217) (lf 22542605918217)) (node (lf 647239) (lf 5682263784414951669772) (lf 647239) (lf 647239)) (lf 1859795)) (node (node (lf 1433759) (lf 1117010364392734806) (lf 1433759) (lf 1433759)) (node (lf 11216124826914795126824) (lf 1117009263874179130) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 122610110881943) (lf 7305631313796454940698) (lf 122610110881943) (lf 122610110881943)) (lf 3326217)) (node (node (lf 10805747849) (lf 8043681221830785957916) (lf 10805747849) (lf 10805747849)) (node (lf 4362559543) (lf 8412697198885266473044) (lf 4362559543) (lf 4362559543)) (node (lf 1810645) (lf 7305793455477668479024) (lf 1810645) (lf 1810645)) (lf 3547567)) (node (node (lf 10671579287) (lf 1117012562409111592) (lf 10671579287) (lf 10671579287)) (node (lf 113812943986883) (lf 8191020976244990836744) (lf 113812943986883) (lf 113812943986883)) (lf 66527500754985) (lf 3506553))) (node (node (node (lf 188423) (lf 15033524282) (lf 188423) (lf 188423)) (node (lf 11745468587) (lf 8412580088802280210486) (lf 11745468587) (lf 11745468587)) (node (lf 22549217352) (lf 828753600296828940) (lf 22549217352) (lf 22549217352)) (lf 7986798647)) (node (node (lf 10403094675) (lf 1117018061242564708) (lf 10403094675) (lf 10403094675)) (node (lf 1466531) (lf 1117024657037197370) (lf 1466531) (lf 1466531)) (node (lf 66526426882133) (lf 8560181047596826542106) (lf 66526426882133) (lf 66526426882133)) (lf 3277077)) (node (node (lf 1269787) (lf 1117015863360159772) (lf 1269787) (lf 1269787)) (node (lf 141300197630113) (lf 123159932878938) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025212065) (lf 1071965575314260038) (lf 123710025212065) (lf 123710025212065)) (lf 3342667)) (node (node (lf 15101075617) (lf 1008906383632285740) (lf 15101075617) (lf 15101075617)) (node (lf 57729259986953) (lf 6051252706886319079432) (lf 57729259986953) (lf 57729259986953)) (lf 1117024664621449416) (lf 9060024331)))) (node (node (node (node (lf 548875) (lf 105557411561483) (lf 548875) (lf 548875)) (node (lf 55528357437477) (lf 8412580083304722071596) (lf 55528357437477) (lf 55528357437477)) (node (lf 128107668906121) (lf 8560036922513145774088) (lf 128107668906121) (lf 128107668906121)) (lf 7584210991)) (node (node (lf 614411) (lf 1026926277485690944) (lf 614411) (lf 614411)) (node (lf 95119165653132) (lf 9150566945342316298294) (lf 95119165653132) (lf 95119165653132)) (node (lf 1744981) (lf 7305604289999667413014) (lf 1744981) (lf 1744981)) (lf 761917)) (node (node (lf 14295408773) (lf 9150359765465805717532) (lf 14295408773) (lf 14295408773)) (node (lf 135802102669479) (lf 8412697187890150195264) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930377) (lf 7969885242734605287460) (lf 136904298930377) (lf 136904298930377)) (lf 3195173)) (node (node (lf 51129505521685) (lf 119852807700520) (lf 51129505521685) (lf 51129505521685)) (node (lf 46734143692867) (lf 1044909888193232904) (lf 46734143692867) (lf 46734143692867)) (lf 107598678058756990325784612) (lf 3244383))) (node (node (node (lf 1335443) (lf 864785690750451723) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 8412697176895033917484) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698504387) (lf 8560172030501967134728) (lf 14698504387) (lf 14698504387)) (lf 1153054011731804336)) (node (node (lf 9961593105864873558022) (lf 963886877550231636) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 11745452199) (lf 1080969471201902650) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 882806692101259286) (lf 1761367) (lf 1761367)) (lf 3252619)) (node (node (lf 118209782145171) (lf 1080949679992553500) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711688377) (lf 1008923977697640520) (lf 16711688377) (lf 16711688377)) (node (lf 990912328639266970) (lf 8560181054193896308774) (lf 990912328639266970) (lf 990912328639266970)) (lf 3391789)) (node (node (lf 2214846487) (lf 1026930672914726952) (lf 2214846487) (lf 2214846487)) (node (lf 15369674949) (lf 8190984947447971807240) (lf 15369674949) (lf 15369674949)) (lf 108203214782563847118798886) (lf 3457393))) (node (node (node (lf 10000343173) (lf 123157517262902) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241161) (lf 963870381587251254) (lf 57727112241161) (lf 57727112241161)) (node (lf 6375989323) (lf 6272559594774731063308) (lf 6375989323) (lf 6375989323)) (lf 991349)) (node (node (lf 9731940489) (lf 125359359058020) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607917) (lf 123159932780602) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804653068487) (lf 828755800259641370) (lf 135804653068487) (lf 135804653068487)) (lf 3260685)) (node (node (lf 14563844233) (lf 1008922875233206300) (lf 14563844233) (lf 14563844233)) (node (lf 3959873583) (lf 1026943874570682452) (lf 3959873583) (lf 3959873583)) (node (lf 6376087639) (lf 8191246178216592326704) (lf 6376087639) (lf 6376087639)) (lf 3260741)) (node (node (lf 1297071879269629980) (lf 136354475212840) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 927851487757353094) (lf 6051207670890045292552) (lf 927851487757353094) (lf 927851487757353094)) (lf 62129454227497) (lf 3375485))) (node (node (node (lf 1237127) (lf 131948912001035) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 7822320307239519846454) (lf 26941055131685) (lf 26941055131685)) (node (lf 22549495880) (lf 7969885229540465754124) (lf 22549495880) (lf 22549495880)) (lf 16577650871)) (node (node (lf 12013756563) (lf 774704900767809564) (lf 12013756563) (lf 12013756563)) (node (lf 12416606373) (lf 8412616123096857378880) (lf 12416606373) (lf 12416606373)) (node (lf 1549304248486510664) (lf 7305658338692754096160) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3227927)) (node (node (lf 85232590957989897410068490) (lf 900814488306286632) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1153027619828400288) (lf 8855464095949909688410) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1153045214564942040) (lf 1071975470918910040) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3260753)) (node (node (lf 2885984291) (lf 9150404810258172526636) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 7231844327605877866504) (lf 48933166948361) (lf 48933166948361)) (lf 136355549880520) (lf 15033491467)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033491496) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 8412616112101741101100) (lf 125905692565667) (lf 125905692565667)) (node (lf 8560262138234951729288) (lf 7453277314084833198088) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 131957436039342)) (node (node (lf 1663115) (lf 1080969471201902603) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 1117015865104990262) (lf 3288719399) (lf 3288719399)) (node (lf 102762974708232082422267924) (lf 8560009908611962896406) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 909407)) (node (node (lf 14295408773) (lf 7822239228152575868956) (lf 14295408773) (lf 14295408773)) (node (lf 1107986675685277862) (lf 1026943873228505152) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9150593986187843240136) (lf 7305703377987562766374) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3211559)) (node (node (lf 88521223397517) (lf 131948912001064) (lf 88521223397517) (lf 88521223397517)) (node (lf 11953940559313576148996) (lf 127555697811560) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 128108474179749) (lf 3375461))) (node (node (node (lf 1089541) (lf 981879282806915083) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 1026943871886327852) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14832672909) (lf 8191246156226359771144) (lf 14832672909) (lf 14832672909)) (lf 974947)) (node (node (lf 1433745) (lf 123159530528852) (lf 1433745) (lf 1433745)) (node (lf 26941189365801) (lf 981894675969933370) (lf 26941189365801) (lf 26941189365801)) (node (lf 47834326425623) (lf 7305793441184017317910) (lf 47834326425623) (lf 47834326425623)) (lf 3350935)) (node (node (lf 12416376981) (lf 7896071240443822080028) (lf 12416376981) (lf 12416376981)) (node (lf 3959775259) (lf 1026930673049174088) (lf 3959775259) (lf 3959775259)) (node (lf 6241820701) (lf 1044936280029069354) (lf 6241820701) (lf 6241820701)) (lf 3309873)) (node (node (lf 253979) (lf 981901273039798312) (lf 253979) (lf 253979)) (node (lf 8412670170696942895236) (lf 5903624711100845686792) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 62129454243941) (lf 3473779))) (node (node (node (lf 11074117765) (lf 105562444922938) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128457) (lf 100062403706934) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449862223) (lf 7305577262904345001996) (lf 7449862223) (lf 7449862223)) (lf 991351)) (node (node (lf 11879456905) (lf 131956428824688) (lf 11879456905) (lf 11879456905)) (node (lf 1080961229026328720) (lf 1117012562409111610) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076798002144061571270) (lf 8781415875692177211418) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211535)) (node (node (lf 14564139169) (lf 1008923974744850460) (lf 14564139169) (lf 14564139169)) (node (lf 11732417493144888000542) (lf 9150611997831264501844) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 122610245099727) (lf 8560262124484747264048) (lf 122610245099727) (lf 122610245099727)) (lf 3227975)) (node (node (lf 10805829789) (lf 131948912361512) (lf 10805829789) (lf 10805829789)) (node (lf 1646665) (lf 7231799291609604079624) (lf 1646665) (lf 1646665)) (lf 66528037642313) (lf 3473789))) (node (node (node (lf 1188972292462395396) (lf 900825483422728203) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 90671650296583557193433100) (lf 8855337975369133785142) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6107619411) (lf 7305586274501646270484) (lf 6107619411) (lf 6107619411)) (lf 1693419988264583256)) (node (node (lf 1243008891726479364) (lf 981870486713860124) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12349489300) (lf 1008922877649125440) (lf 12349489300) (lf 12349489300)) (node (lf 136903762043093) (lf 891813892027105312) (lf 136903762043093) (lf 136903762043093)) (lf 3162395)) (node (node (lf 711654513434574986) (lf 1026915279751708712) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5570601027) (lf 1080989269927788644) (lf 5570601027) (lf 5570601027)) (node (lf 6913040483) (lf 8560181070686570725444) (lf 6913040483) (lf 6913040483)) (lf 3391829)) (node (node (lf 11208532131) (lf 963864884029112364) (lf 11208532131) (lf 11208532131)) (node (lf 7047028745) (lf 8191075019440519381000) (lf 7047028745) (lf 7047028745)) (lf 16040681643) (lf 900805696441352220))))) (node (node (node (node (node (lf 155653) (lf 1080949679992307723) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 1080958476085575724) (lf 12013854883) (lf 12013854883)) (node (lf 110514274869385) (lf 6494001586253917896712) (lf 110514274869385) (lf 110514274869385)) (lf 130857051963562)) (node (node (lf 9731907717) (lf 981890280943468608) (lf 9731907717) (lf 9731907717)) (node (lf 97318390292645) (lf 8043744286519220420662) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916739) (lf 1044936278552674324) (lf 14295916739) (lf 14295916739)) (lf 1153058410315186360)) (node (node (lf 14295408787) (lf 774704901707366428) (lf 14295408787) (lf 14295408787)) (node (lf 3691405335) (lf 8043744292016778559552) (lf 3691405335) (lf 3691405335)) (node (lf 14564384969) (lf 8781650066171335786528) (lf 14564384969) (lf 14564384969)) (lf 3391773)) (node (node (lf 1286173) (lf 981884780365135912) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 1080989262411513956) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 8781623065464292442182) (lf 15369789603) (lf 15369789603)) (lf 3211609))) (node (node (node (lf 1597573) (lf 131948911853575) (lf 1597573) (lf 1597573)) (node (lf 15369281669) (lf 1008922876306948140) (lf 15369281669) (lf 15369281669)) (node (lf 12175256455500754599946) (lf 909828288926007304) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 7584194609)) (node (node (lf 11611021453) (lf 963880277192015879) (lf 11611021453) (lf 11611021453)) (node (lf 7449468971) (lf 900825483422728250) (lf 7449468971) (lf 7449468971)) (node (lf 119311307415701) (lf 7453250300183650320406) (lf 119311307415701) (lf 119311307415701)) (lf 17248952545)) (node (node (lf 10256777044239291965446) (lf 819740900933943324) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953526455) (lf 1080969471202213952) (lf 12953526455) (lf 12953526455)) (node (lf 12765561280206010400794) (lf 909828290939273254) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3375401)) (node (node (lf 720662262378037388) (lf 981890277923356712) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15369543875) (lf 5903588682303826657288) (lf 15369543875) (lf 15369543875)) (lf 127558718357668) (lf 3424615))) (node (node (node (lf 1409392645) (lf 100064618299446) (lf 1409392645) (lf 1409392645)) (node (lf 100067236438150) (lf 8855464070661142249516) (lf 100067236438150) (lf 100067236438150)) (node (lf 14765555852) (lf 8560262102494514708488) (lf 14765555852) (lf 14765555852)) (lf 2023651)) (node (node (lf 1302663) (lf 123159664746582) (lf 1302663) (lf 1302663)) (node (lf 62126769446957) (lf 981901273039798330) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511405016791359471638) (lf 8781623039076013375510) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3227913)) (node (node (lf 12416376969) (lf 8855301932278463594524) (lf 12416376969) (lf 12416376969)) (node (lf 4362575917) (lf 9150666034429723279432) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 999900284157935664) (lf 15101305045) (lf 15101305045)) (lf 3309887)) (node (node (lf 10805829787) (lf 123159932780584) (lf 10805829787) (lf 10805829787)) (node (lf 98530627489893313900199942) (lf 7305577260705321746440) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 62129454243913) (lf 3424633))) (node (node (node (lf 7231862348606289805445) (lf 15032860679) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90067113590792198824411146) (lf 7896071254737473241142) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714439) (lf 8781316788803793485836) (lf 16040714439) (lf 16040714439)) (lf 974935)) (node (node (lf 1812111379) (lf 125353654534244) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 125351171489850) (lf 3959873587) (lf 3959873587)) (node (lf 9076798001593970114710) (lf 7305793443383040573466) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178773)) (node (node (lf 972878684649324680) (lf 9150566931048665137180) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115288670369) (lf 1080987070233444438) (lf 106115288670369) (lf 106115288670369)) (node (lf 1008928926440472734) (lf 972886383511928902) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3162443)) (node (node (lf 15100813469) (lf 7379517379178834346028) (lf 15100813469) (lf 15100813469)) (node (lf 7047028807) (lf 7305604282303086018568) (lf 7047028807) (lf 7047028807)) (lf 132506789388489) (lf 3441023)))) (node (node (node (node (lf 548871) (lf 9328607272) (lf 548871) (lf 548871)) (node (lf 8338730055520019054755) (lf 7896071249239915102252) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107668906181) (lf 7453232278088559411208) (lf 128107668906181) (lf 128107668906181)) (lf 1957999)) (node (node (lf 106507) (lf 123158187737099) (lf 106507) (lf 106507)) (node (lf 792728653582860428) (lf 1008926175512969270) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134419) (lf 8560181044298291658772) (lf 14430134419) (lf 14430134419)) (lf 958525)) (node (node (lf 1286293) (lf 1008900885000323100) (lf 1286293) (lf 1286293)) (node (lf 101717107957927) (lf 8855401031261475225664) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272277) (lf 7305703376888051138596) (lf 15101272277) (lf 15101272277)) (lf 3277089)) (node (node (lf 33537051025429) (lf 105557411708968) (lf 33537051025429) (lf 33537051025429)) (node (lf 15235342531) (lf 675614718748180488) (lf 15235342531) (lf 15235342531)) (node (lf 57731139018789) (lf 8560289168072744091736) (lf 57731139018789) (lf 57731139018789)) (lf 3359067))) (node (node (node (lf 1204363) (lf 819749693805658123) (lf 1204363) (lf 1204363)) (node (lf 30239724216359) (lf 1008923975818592300) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663171) (lf 1071957875511640072) (lf 1663171) (lf 1663171)) (lf 132507192074417)) (node (node (lf 6346382602072256233604) (lf 123158725189704) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 123158187737146) (lf 11879702699) (lf 11879702699)) (node (lf 972894631594852500) (lf 7305703369191469744150) (lf 972894631594852500) (lf 972894631594852500)) (lf 3187075)) (node (node (lf 12282224791) (lf 981870486714007580) (lf 12282224791) (lf 12282224791)) (node (lf 136902151184567) (lf 8043735289215570313288) (lf 136902151184567) (lf 136902151184567)) (node (lf 999920078253867210) (lf 1071957877524906022) (lf 999920078253867210) (lf 999920078253867210)) (lf 3195179)) (node (node (lf 990879889489035404) (lf 1080969471201902632) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13490495621) (lf 828739306377019400) (lf 13490495621) (lf 13490495621)) (lf 57731273252903) (lf 3342703))) (node (node (node (lf 4630683653) (lf 900819990092513334) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 864791188308705334) (lf 57727112241189) (lf 57727112241189)) (node (lf 778319) (lf 5903624713299868942348) (lf 778319) (lf 778319)) (lf 1859763)) (node (node (lf 1695903) (lf 123159933149274) (lf 1695903) (lf 1695903)) (node (lf 11216124835161333678120) (lf 123159664312378) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 135804250415303) (lf 8781370839695903424538) (lf 135804250415303) (lf 135804250415303)) (lf 3178765)) (node (node (lf 12416458901) (lf 1008916278163341340) (lf 12416458901) (lf 12416458901)) (node (lf 532539) (lf 981901273845153876) (lf 532539) (lf 532539)) (node (lf 14832803997) (lf 7969876242132420296752) (lf 14832803997) (lf 14832803997)) (lf 3178821)) (node (node (lf 14966579355) (lf 125359358771240) (lf 14966579355) (lf 14966579355)) (node (lf 118210990497987) (lf 8559955857719852957704) (lf 118210990497987) (lf 118210990497987)) (lf 57731273269289) (lf 3539321))) (node (node (node (lf 319495) (lf 125351036928011) (lf 319495) (lf 319495)) (node (lf 11611234467) (lf 864791190858891318) (lf 11611234467) (lf 11611234467)) (node (lf 184725470298184) (lf 7453232280287582666764) (lf 184725470298184) (lf 184725470298184)) (lf 7986667575)) (node (node (lf 10403111059) (lf 131950724382822) (lf 10403111059) (lf 10403111059)) (node (lf 1466515) (lf 7896107289032050409536) (lf 1466515) (lf 1466515)) (node (lf 66526426882121) (lf 8781541976481743814682) (lf 66526426882121) (lf 66526426882121)) (lf 3326229)) (node (node (lf 50031738724379) (lf 9150666010240467468316) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115221553312) (lf 1080987070501879898) (lf 106115221553312) (lf 106115221553312)) (node (lf 141302345490649) (lf 1044946176573243466) (lf 141302345490649) (lf 141302345490649)) (lf 3178833)) (node (node (lf 8265006124671624773776) (lf 8412535047308448284716) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5973286981) (lf 6125039683181291503624) (lf 5973286981) (lf 5973286981)) (lf 136355549880548) (lf 100064618266635)))) (node (node (node (node (lf 286739) (lf 105562444922920) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 864785693300752428) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1044953874296258756) (lf 828759097586614280) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 13503521126143398363182)) (node (node (lf 1155211) (lf 105562176798784) (lf 1155211) (lf 1155211)) (node (lf 96768634421388) (lf 1026943872557416502) (lf 96768634421388) (lf 96768634421388)) (node (lf 48933972254741) (lf 8559982887014198624278) (lf 48933972254741) (lf 48933972254741)) (lf 1711431637323710524)) (node (node (lf 1745045) (lf 819740897981153308) (lf 1745045) (lf 1745045)) (node (lf 135802102669463) (lf 981890278728876096) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272265) (lf 8560181053094384680996) (lf 15101272265) (lf 15101272265)) (lf 3227941)) (node (node (lf 51129505521677) (lf 15032860712) (lf 51129505521677) (lf 51129505521677)) (node (lf 55531042054213) (lf 101166210785318) (lf 55531042054213) (lf 55531042054213)) (lf 107598678076773038304034852) (lf 3318163))) (node (node (node (lf 1597587) (lf 900814492534374444) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 981879283612598316) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14832722117) (lf 8781532959386884407304) (lf 14832722117) (lf 14832722117)) (lf 132507124957360)) (node (node (lf 1187979) (lf 123159530078215) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 1116998268757737530) (lf 16040452267) (lf 16040452267)) (node (lf 52232775721031) (lf 891813891356016662) (lf 52232775721031) (lf 52232775721031)) (lf 3285391)) (node (node (lf 7896026205551422750854) (lf 1116978477548388380) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2039993) (lf 1008926176720928840) (lf 2039993) (lf 2039993)) (node (lf 1810525) (lf 8560262118987189125158) (lf 1810525) (lf 1810525)) (lf 3457325)) (node (node (lf 270367) (lf 109958008471592) (lf 270367) (lf 270367)) (node (lf 14295801989) (lf 8559919828922833928200) (lf 14295801989) (lf 14295801989)) (lf 108203214755541699262988326) (lf 3482023))) (node (node (node (lf 11074084997) (lf 1026920777309929483) (lf 11074084997) (lf 11074084997)) (node (lf 26940786647049) (lf 981884780365168694) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731147) (lf 6493920523659648335884) (lf 7449731147) (lf 7449731147)) (lf 958565)) (node (node (lf 10805715085) (lf 125359358771211) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607889) (lf 1026940568519524410) (lf 132504104607889) (lf 132504104607889)) (node (lf 122609976533143) (lf 7305676349792728727578) (lf 122609976533143) (lf 122609976533143)) (lf 3293453)) (node (node (lf 14564139157) (lf 8412670146501176623132) (lf 14564139157) (lf 14564139157)) (node (lf 483383) (lf 123159530225748) (lf 483383) (lf 483383)) (node (lf 12913148743045081579550) (lf 8560181059691454447664) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3342661)) (node (node (lf 158331889238044) (lf 125351171489832) (lf 158331889238044) (lf 158331889238044)) (node (lf 963880284776317062) (lf 6124994647185017716744) (lf 963880284776317062) (lf 963880284776317062)) (lf 66527500738633) (lf 3391869))) (node (node (node (lf 1368199) (lf 131950724382778) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 8043681236124437119030) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 8560181039900245147660) (lf 1728595) (lf 1728595)) (lf 2039929)) (node (node (lf 14161240211) (lf 85765799608348) (lf 14161240211) (lf 14161240211)) (node (lf 12013838485) (lf 8855337980866691924032) (lf 12013838485) (lf 12013838485)) (node (lf 1549304248486494280) (lf 7453250305681208459296) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 3277079)) (node (node (lf 87421711769747) (lf 954857684640038952) (lf 87421711769747) (lf 87421711769747)) (node (lf 1597507) (lf 1080983764853375066) (lf 1597507) (lf 1597507)) (node (lf 1013431976714764448) (lf 1044957171689521246) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3293521)) (node (node (lf 2886000675) (lf 864785690750566444) (lf 2886000675) (lf 2886000675)) (node (lf 57729259970569) (lf 7305631303900850290696) (lf 57729259970569) (lf 57729259970569)) (lf 1117024664621449416) (lf 131950455947275)))) (node (node (node (node (lf 1106053) (lf 15032713227) (lf 1106053) (lf 1106053)) (node (lf 15369281699) (lf 900814490319781932) (lf 15369281699) (lf 15369281699)) (node (lf 1044953874296258696) (lf 7969786148149640167432) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1974385)) (node (node (lf 1155085) (lf 1080969473014235200) (lf 1155085) (lf 1155085)) (node (lf 401455) (lf 1026920777444524086) (lf 401455) (lf 401455)) (node (lf 102762974726246480931749908) (lf 828752501456273430) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 210014640652382)) (node (node (lf 1237015) (lf 7896026204447548293148) (lf 1237015) (lf 1237015)) (node (lf 1107986675685277846) (lf 1117015865776078912) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1794139) (lf 8560081975002093977638) (lf 1794139) (lf 1794139)) (lf 3227943)) (node (node (lf 86322065875085) (lf 136347495383080) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940565910847266820) (lf 130854232694894) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 127558718603460) (lf 3391845))) (node (node (node (lf 872488965) (lf 123156846141484) (lf 872488965) (lf 872488965)) (node (lf 100617059360931) (lf 123156845871148) (lf 100617059360931) (lf 100617059360931)) (node (lf 14765605060) (lf 8560181037701221892104) (lf 14765605060) (lf 14765605060)) (lf 811091)) (node (node (lf 1695889) (lf 1080980466318344203) (lf 1695889) (lf 1695889)) (node (lf 35737416622121) (lf 123158724673594) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232641372183) (lf 7969885235038023893014) (lf 52232641372183) (lf 52232641372183)) (lf 3482023)) (node (node (lf 14563860629) (lf 8043645193033766928412) (lf 14563860629) (lf 14563860629)) (node (lf 11584825526706189451290) (lf 8855464086054305038408) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101305051) (lf 7453376411968333201450) (lf 15101305051) (lf 15101305051)) (lf 3359031)) (node (node (lf 6375596059) (lf 123159530078248) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 6051198663690790535176) (lf 1630279) (lf 1630279)) (lf 66527500755045) (lf 3506547))) (node (node (node (lf 13221601413) (lf 109960223064122) (lf 13221601413) (lf 13221601413)) (node (lf 10920940892388331929636) (lf 1080963973643714614) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 13893198023) (lf 7453151215494289850380) (lf 13893198023) (lf 13893198023)) (lf 8121147495)) (node (node (lf 11879587985) (lf 131956428636171) (lf 11879587985) (lf 11879587985)) (node (lf 8855301943827497320592) (lf 125359358771258) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8191327264458147414166) (lf 7305703371390492999706) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244303)) (node (node (lf 14564139145) (lf 1008926173768138780) (lf 14564139145) (lf 14564139145)) (node (lf 1581121) (lf 9150666041026793046100) (lf 1581121) (lf 1581121)) (node (lf 1008928926708973774) (lf 8781695110963702595632) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3260743)) (node (node (lf 12953329823) (lf 136347495743528) (lf 12953329823) (lf 12953329823)) (node (lf 4899528773) (lf 7305586267904576503816) (lf 4899528773) (lf 4899528773)) (lf 66528037642281) (lf 3506557))) (node (node (node (lf 1188989884648439812) (lf 900825487919087680) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 90673421238059478307651620) (lf 9150485880549023481910) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5839151171) (lf 7305649324896429572116) (lf 5839151171) (lf 5839151171)) (lf 1693419988130267224)) (node (node (lf 10182981046450943836164) (lf 123155771621404) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101167016476820) (lf 8412670166292385923136) (lf 101167016476820) (lf 101167016476820)) (node (lf 14564384981) (lf 1044936279357980704) (lf 14564384981) (lf 14564384981)) (lf 3195163)) (node (node (lf 8043492070650799079562) (lf 94564845453352) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 6644342851) (lf 1117018066946818148) (lf 6644342851) (lf 6644342851)) (node (lf 6778806307) (lf 8560262135479863541828) (lf 6778806307) (lf 6778806307)) (lf 3490133)) (node (node (lf 11476967587) (lf 981879282807029804) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745161) (lf 8560009900915381501960) (lf 57730333745161) (lf 57730333745161)) (lf 15973761226) (lf 954848891969896476))))) (node (node (node (node (node (lf 286725) (lf 1116978478555529244) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 1116987273641410604) (lf 15235080355) (lf 15235080355)) (node (lf 128107668906183) (lf 828753600028393480) (lf 128107668906183) (lf 128107668906183)) (lf 7584194661)) (node (node (lf 13490069641) (lf 981890277923356683) (lf 13490069641) (lf 13490069641)) (node (lf 97318390292621) (lf 963870382661222454) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916691) (lf 7305793440084505690132) (lf 14295916691) (lf 14295916691)) (lf 1153058410315055288)) (node (node (lf 10537312403) (lf 7084324429206577840156) (lf 10537312403) (lf 10537312403)) (node (lf 30239992635415) (lf 1008923977160769600) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885015) (lf 828753601907441700) (lf 16711885015) (lf 16711885015)) (lf 3178785)) (node (node (lf 18143888236565) (lf 123157516566568) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 1117018059967348836) (lf 15235326147) (lf 15235326147)) (node (lf 1859779) (lf 8560289158177139441734) (lf 1859779) (lf 1859779)) (lf 3227993))) (node (node (node (lf 1204359) (lf 131948911853579) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 954857685848326188) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698537163) (lf 972878683709308936) (lf 14698537163) (lf 14698537163)) (lf 7584161841)) (node (node (lf 10537246853) (lf 963880280480464968) (lf 10537246853) (lf 10537246853)) (node (lf 385063) (lf 954868679756480570) (lf 385063) (lf 385063)) (node (lf 121510330671253) (lf 8560054944608236683286) (lf 121510330671253) (lf 121510330671253)) (lf 17248952513)) (node (node (lf 84023517546408279781031942) (lf 864776894657544220) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1515703) (lf 1116998268758048832) (lf 1515703) (lf 1515703)) (node (lf 12765570287405265141786) (lf 972878685722574886) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3408169)) (node (node (lf 990879889489084564) (lf 123158187737128) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125908377182403) (lf 6051162634893771505672) (lf 125908377182403) (lf 125908377182403)) (lf 57731273482311) (lf 3457383))) (node (node (node (lf 2483134469) (lf 100064886734902) (lf 2483134469) (lf 2483134469)) (node (lf 819750800901554310) (lf 9150611975841031946284) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695823) (lf 8560289124092278980616) (lf 1695823) (lf 1695823)) (lf 2023635)) (node (node (lf 1433735) (lf 1026938369496236043) (lf 1433735) (lf 1433735)) (node (lf 62126769446953) (lf 123159530078266) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311441748167) (lf 8781695096670051434518) (lf 119311441748167) (lf 119311441748167)) (lf 3260681)) (node (node (lf 14563860617) (lf 9150449837458353291292) (lf 14563860617) (lf 14563860617)) (node (lf 4362575901) (lf 1008923978502946900) (lf 4362575901) (lf 4362575901)) (node (lf 1843421) (lf 1044936280431722544) (lf 1843421) (lf 1843421)) (lf 3350935)) (node (node (lf 10805829783) (lf 1026940568519524392) (lf 10805829783) (lf 10805829783)) (node (lf 98531217785703672605851654) (lf 7453151213295266594824) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 62129454243881) (lf 3449251))) (node (node (node (lf 1105927) (lf 15033491514) (lf 1105927) (lf 1105927)) (node (lf 10994466657705893576714) (lf 8043645207327418089526) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040845519) (lf 7305604284502109274124) (lf 16040845519) (lf 16040845519)) (lf 974903)) (node (node (lf 1812127763) (lf 1080989262411497483) (lf 1812127763) (lf 1812127763)) (node (lf 3691405347) (lf 1117018059967332410) (lf 3691405347) (lf 3691405347)) (node (lf 1777753) (lf 7453376403172240179226) (lf 1777753) (lf 1777753)) (lf 3195157)) (node (node (lf 972878685320429704) (lf 1026943870812586012) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 141300197695665) (lf 1117015867252473942) (lf 141300197695665) (lf 141300197695665)) (node (lf 1004422578034032798) (lf 999907981276201030) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3195211)) (node (node (lf 12953329809) (lf 7822239236948668891180) (lf 12953329809) (lf 12953329809)) (node (lf 4899528713) (lf 7969687068957837836296) (lf 4899528713) (lf 4899528713)) (lf 136904835899593) (lf 3473791)))) (node (node (node (node (lf 155659) (lf 105557411561479) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 8043645201829859950636) (lf 1351717) (lf 1351717)) (node (lf 119310502109321) (lf 7969741112153366380552) (lf 119310502109321) (lf 119310502109321)) (lf 7584211047)) (node (node (lf 221195) (lf 1026926277217255488) (lf 221195) (lf 221195)) (node (lf 96768634470564) (lf 8412697182392592056374) (lf 96768634470564) (lf 96768634470564)) (node (lf 14698569923) (lf 8560262109091584475156) (lf 14698569923) (lf 14698569923)) (lf 893021)) (node (node (lf 14295474325) (lf 774704904660156444) (lf 14295474325) (lf 14295474325)) (node (lf 101717107957911) (lf 9150548936441364922432) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564368585) (lf 891813892295540772) (lf 14564368585) (lf 14564368585)) (lf 3326241)) (node (node (lf 18143888187405) (lf 109955995090984) (lf 18143888187405) (lf 18143888187405)) (node (lf 8338874188302428700867) (lf 891787500862357512) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280644) (lf 8781650096957661364312) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391835))) (node (node (node (lf 1335435) (lf 94561892663307) (lf 1335435) (lf 1335435)) (node (lf 56628003282983) (lf 8855401020266358947884) (lf 56628003282983) (lf 56628003282983)) (node (lf 1794251) (lf 7305793433487435923464) (lf 1794251) (lf 1794251)) (lf 141303419314353)) (node (node (lf 385035) (lf 123158724673547) (lf 385035) (lf 385035)) (node (lf 11879702695) (lf 1026926274868150330) (lf 11879702695) (lf 11879702695)) (node (lf 990909030104334484) (lf 8560081966206000955414) (lf 990909030104334484) (lf 990909030104334484)) (lf 3195139)) (node (node (lf 14429708439) (lf 123155771768860) (lf 14429708439) (lf 14429708439)) (node (lf 16711622839) (lf 1008922878185996360) (lf 16711622839) (lf 16711622839)) (node (lf 999920078253867162) (lf 7305793449980110340134) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244331)) (node (node (lf 1302559) (lf 1116998268757737512) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 7305541231908302716936) (lf 125908377215173) (lf 125908377215173)) (lf 61029808136231) (lf 3408241))) (node (node (node (lf 4630814725) (lf 963870384875814966) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663433) (lf 900819985864540214) (lf 26940786663433) (lf 26940786663433)) (node (lf 909391) (lf 6051198665889813790732) (lf 909391) (lf 909391)) (lf 1728691)) (node (node (lf 1695919) (lf 1026940568519524363) (lf 1695919) (lf 1695919)) (node (lf 106114751783085) (lf 117654589980730) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311441649815) (lf 828753601236353050) (lf 119311441649815) (lf 119311441649815)) (lf 3195149)) (node (node (lf 14563942549) (lf 8412616103305648078876) (lf 14563942549) (lf 14563942549)) (node (lf 4362526767) (lf 8855419056655101018196) (lf 4362526767) (lf 4362526767)) (node (lf 1810589) (lf 8191237171017337569328) (lf 1810589) (lf 1810589)) (lf 3195205)) (node (node (lf 14966579351) (lf 15033221160) (lf 14966579351) (lf 14966579351)) (node (lf 118211393167559) (lf 8781316786604770230280) (lf 118211393167559) (lf 118211393167559)) (lf 66528037642341) (lf 3187075))) (node (node (node (lf 581639) (lf 125353654517818) (lf 581639) (lf 581639)) (node (lf 783720904639398026) (lf 8855301946572114755638) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 22549495886) (lf 1044936278015803404) (lf 22549495886) (lf 22549495886)) (lf 16712130775)) (node (node (lf 12013723795) (lf 136348770959462) (lf 12013723795) (lf 12013723795)) (node (lf 12282388643) (lf 8043681241621995257920) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865737) (lf 8191327230915257237530) (lf 66526426865737) (lf 66526426865737)) (lf 3162391)) (node (node (lf 85231410240267290920763402) (lf 819749693805658152) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140750441873584) (lf 1117015867520909402) (lf 140750441873584) (lf 140750441873584)) (node (lf 123710025179297) (lf 999917876880851032) (lf 123710025179297) (lf 123710025179297)) (lf 3211601)) (node (node (lf 1335331) (lf 819749697026965548) (lf 1335331) (lf 1335331)) (node (lf 7047028805) (lf 6493974564656153624584) (lf 7047028805) (lf 7047028805)) (lf 131957033566408) (lf 105562176487435)))) (node (node (node (node (lf 548883) (lf 116553870016523) (lf 548883) (lf 548883)) (node (lf 10773348921001831055364) (lf 8855301941074556616748) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 972888033719779464) (lf 7231916385199915925512) (lf 972888033719779464) (lf 972888033719779464)) (lf 16175194319)) (node (node (lf 1269899) (lf 105559961894923) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 123157516959798) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632900) (lf 828750302432985110) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2105565)) (node (node (lf 10537312389) (lf 7084369465202851627036) (lf 10537312389) (lf 10537312389)) (node (lf 135801968320663) (lf 8855419045659984740416) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711950553) (lf 828755801064947750) (lf 16711950553) (lf 16711950553)) (lf 3309861)) (node (node (lf 85837127663780156267462668) (lf 125351036928040) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 46734143692805) (lf 1044926380867649574) (lf 46734143692805) (lf 46734143692805)) (lf 128108474425509) (lf 3342687))) (node (node (node (lf 1597603) (lf 954857684640038923) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 8855419034664868462636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624713357) (lf 7453376393276635529224) (lf 13624713357) (lf 13624713357)) (lf 140753663541424)) (node (node (lf 1187975) (lf 123159530496084) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 954873077803057210) (lf 16040452263) (lf 16040452263)) (node (lf 52232775720983) (lf 1044936278686892054) (lf 52232775720983) (lf 52232775720983)) (lf 3318163)) (node (node (lf 10805764245) (lf 7379562406379015110684) (lf 10805764245) (lf 10805764245)) (node (lf 16711688377) (lf 8412697192288196706376) (lf 16711688377) (lf 16711688377)) (node (lf 6241869909) (lf 8781623047872106397734) (lf 6241869909) (lf 6241869909)) (lf 3178801)) (node (node (lf 6375612447) (lf 1080973869248479272) (lf 6375612447) (lf 6375612447)) (node (lf 15369543813) (lf 8781280757807751200776) (lf 15369543813) (lf 15369543813)) (lf 108203214782563847118569510) (lf 3359091))) (node (node (node (lf 13221568645) (lf 1080963973643681803) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128485) (lf 123157516599350) (lf 57727649128485) (lf 57727649128485)) (node (lf 6375989319) (lf 828743704692031500) (lf 6375989319) (lf 6375989319)) (lf 958549)) (node (node (lf 11879456909) (lf 15033491558) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544912) (lf 119853613269050) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 135804653068439) (lf 8191120065332397817882) (lf 135804653068439) (lf 135804653068439)) (lf 3326221)) (node (node (lf 12416458889) (lf 8855392004271011168284) (lf 12416458889) (lf 12416458889)) (node (lf 450607) (lf 1080987070099226708) (lf 450607) (lf 450607)) (node (lf 123710025195735) (lf 8781541988576371720240) (lf 123710025195735) (lf 123710025195735)) (lf 3162439)) (node (node (lf 158333969637406) (lf 1080989262411497512) (lf 158333969637406) (lf 158333969637406)) (node (lf 963883583378350214) (lf 6493929528659879837704) (lf 963883583378350214) (lf 963883583378350214)) (lf 66527500738601) (lf 3416479))) (node (node (node (lf 1630343) (lf 136347495383051) (lf 1630343) (lf 1630343)) (node (lf 24741897609229) (lf 1008916279908171830) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 8781559983183671934988) (lf 5839167571) (lf 5839167571)) (lf 13872496543863466164312)) (node (node (lf 7748434236364146507923) (lf 864776894657396764) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416491669) (lf 9150485886046581620800) (lf 12416491669) (lf 12416491669)) (node (lf 123709622509781) (lf 7305703374689027883040) (lf 123709622509781) (lf 123709622509781)) (lf 3293463)) (node (node (lf 120407060603027) (lf 981879282806915112) (lf 120407060603027) (lf 120407060603027)) (node (lf 4765294659) (lf 9150666044325327929434) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564909216) (lf 1071984267011932264) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3342673)) (node (node (lf 3422871587) (lf 900814488306401324) (lf 3422871587) (lf 3422871587)) (node (lf 7047159881) (lf 7453205256490795139080) (lf 7047159881) (lf 7047159881)) (lf 16040878283) (lf 85765799510027)))) (node (node (node (node (lf 1138821) (lf 125351036780555) (lf 1138821) (lf 1138821)) (node (lf 11611185285) (lf 8855337969871575646252) (lf 11611185285) (lf 11611185285)) (node (lf 1044953874296242312) (lf 8781442887394336833544) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 7584211049)) (node (node (lf 9887652997285959254020) (lf 1116998269764829248) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7449485359) (lf 8855464076158700388406) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726248130400518164) (lf 7305649325995941199894) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 17249018097)) (node (node (lf 47832447049751) (lf 8043600157037493141532) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 1026926275002662976) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 8781442903887011250214) (lf 52232909840411) (lf 52232909840411)) (lf 3260711)) (node (node (lf 121506572230805) (lf 900825483422728232) (lf 121506572230805) (lf 121506572230805)) (node (lf 13490495683) (lf 5460866824533992112136) (lf 13490495683) (lf 13490495683)) (lf 127558718603428) (lf 3424613))) (node (node (node (lf 1409359877) (lf 123156845395979) (lf 1409359877) (lf 1409359877)) (node (lf 819750800901554310) (lf 1080987067414872108) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13557596300) (lf 8191264170624869285896) (lf 13557596300) (lf 13557596300)) (lf 811059)) (node (node (lf 1302667) (lf 1117009265149542484) (lf 1302667) (lf 1302667)) (node (lf 62126769446959) (lf 1026930672914726970) (lf 62126769446959) (lf 62126769446959)) (node (lf 65427317907479) (lf 8560181045397803286550) (lf 65427317907479) (lf 65427317907479)) (lf 3514795)) (node (node (lf 10805764233) (lf 1008911880116764700) (lf 10805764233) (lf 10805764233)) (node (lf 4362575931) (lf 9150611991234194735176) (lf 4362575931) (lf 4362575931)) (node (lf 14832853205) (lf 8560181056392919564330) (lf 14832853205) (lf 14832853205)) (lf 3391803)) (node (node (lf 253975) (lf 1117009263874179112) (lf 253975) (lf 253975)) (node (lf 47833655337027) (lf 6124985639985762959368) (lf 47833655337027) (lf 47833655337027)) (lf 57731273498697) (lf 3252619))) (node (node (node (lf 11074183301) (lf 109960491499578) (lf 11074183301) (lf 11074183301)) (node (lf 10920940888539839889416) (lf 1116992771199549494) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14966972619) (lf 7969660049559096819724) (lf 14966972619) (lf 14966972619)) (lf 8121147479)) (node (node (lf 792721505079361672) (lf 136354475335800) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1080969475564880016) (lf 15033221178) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 9076798002144061571222) (lf 7969786158045244817434) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260687)) (node (node (lf 828750302433935496) (lf 8412697168098940895260) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 4362477601) (lf 8412697199984778100822) (lf 4362477601) (lf 4362477601)) (node (lf 8265145767599913156766) (lf 891820490707484740) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3293511)) (node (node (lf 15100813471) (lf 1117024657037197352) (lf 15100813471) (lf 15100813471)) (node (lf 48933166964805) (lf 7969669054559328321544) (lf 48933166964805) (lf 48933166964805)) (lf 62129453998121) (lf 3359103))) (node (node (node (lf 9740205152082650513412) (lf 954868683179196480) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 90673421184014633310388236) (lf 8043735279319965663286) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5839151123) (lf 828753600833699860) (lf 5839151123) (lf 5839151123)) (lf 136905775325369)) (node (node (lf 1243039678052057092) (lf 1080949679992406044) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 11946721428) (lf 954868680964603968) (lf 11946721428) (lf 11946721428)) (node (lf 123709622509769) (lf 7305793446681575456800) (lf 123709622509769) (lf 123709622509769)) (lf 3244315)) (node (node (lf 981871590655615114) (lf 1116987273641295912) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 5033746499) (lf 131956428636262) (lf 5033746499) (lf 5033746499)) (node (lf 6913024035) (lf 8781560015069509140550) (lf 6913024035) (lf 6913024035)) (lf 3359063)) (node (node (lf 12013838499) (lf 123156845510700) (lf 12013838499) (lf 12013838499)) (node (lf 99135754527523827993837576) (lf 828752500516749320) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 15973761194) (lf 963856091224653852))))))
set_option maxRecDepth 524288 in
private def p28576 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3940c3816e9dbf161c01c4edd8d561a6276dc6a91b393b6633786829cfb06ec03683091cf90f6603b83d89d1b07242b34e09891214ca3a2c7950e891c76153806d03763a3438e8e088e871a5c1b7471d8e3a1efc3a14ed794aa0d345334ed582720bea3b5c7470ed51bee3e786fa9da7038c0904ed183f63b3e15b824180ea0902766c1c701a13b2e0fd82268e5b1cb41344ec980e201540444983869a29724c0c98113053b1e28a85789d8b102c0444ec39c62028a760c91506a2249a75fc0fb0dd71eac3754ebd86be074a36fc1bf0ded1aee22886ba81671b7c0594ebb86121ad275cc7570d811aee03480930d763a7a75bc4b30acd3ad604a809b088139d673a81d69d670dfc2124239847202ca758c2a11c111d663ac87678fa21d9a36cc099055a034203fc06901661b643e786c100fe001c3dc4e3580d23ac23adc0b31c6a048a36ec0b30db21b743e787bf0d821d6c758c07d00120f12757c075055e0342756c3f108d53a9e0dd808f1d4d3aae311846c9d531f8c34e46f786121bda753c0e71d4b0c247284ea3807a028a74fc44900d20dfc74f4ea180d23a7e1f383c69d3b02cc36e86c500fd1b8e37180b29d3701a40914e998696074a74bc6c50ee13a561d285a29d271b6405947b99c1608da390c7d70f72190a36ac6d50e4126061a6898094a70d445294e9194ce0d545554e8f80d2092c020807a9d1b0cec1ad4e8b9c0a020a744c327063938e61af82cc9c67032c06282449c370d7416f46f780d21bdc3ca8721046a00540038e1a8def01a436486f71c7108e671982389d0f0d3452a4e1f8166387c0eb4e23803602cc71186ae8e631e5439847518f7e1d423b0c7470ec138c671880b28db71b6c0594da9816611c46d486d89d0b0ac43184e839ca6074a740c069013e01f473fc6c50da139f6073812084cb0cec132423f80ea08fa73dc09104c939e6733825d0e521f22733c6531ccd39de1a282c106c51cfe3eb873e9ceb1bcc3854e738eee1d1c36b4e718e621b563ca86d49cdf035c14582d69c97025406b828b1c951ade35b87769cdb19e4735c6950f861f5c3ea47298f6a1ca226dc4e50286136a380c0b30e0201f2734c13706e11afe35f877c847f0abc11f4e678cb619e2732c33105f1398e3f1878f8fae1e3a3e2c7c70f891b8637080b28ef71f5c3bd4e61821a0bea72fc33106e139762de8d9e9cb70dcc3d9c0d50f651b9e37387d10d85396623385628e33034c38c472d8166388c396472b8f9e1caa72bc1f50b5e08ea72ac7bf0e39394e38586c58f7e1b12727c06d049e393a728c06b016638d40934e4f807e01ea367c7d10d9d393670382ca9b43190c34a8da10f6d383e2c886431c1e1e6a725c05b0159392638d8e478fa21cb2719ce330e3938f60368e3c9c631b643e786cc8e33025402880ac8d771d8435bc0b30d761b8a356c7190e421ab435b86c10ebe38c2722c6dd016538c6718807e9c8702cc1e386dd1c831efc3ad4e3f8e421e543af4e3d83ea08da71dc0e70d6938e603d8005024138de71a80b28d6b1ad405946f38f7e1bca71ac6f31c671efc36e46b58d6a1b7a39dc6b70e7538c600483c68f6702540d087b28ddf1f3c3774e2f80f6381605987019c0a1b0237ac7ab0e011ad635a86f50241385e70b87189c5b06e40904e2b8f9e1c6237ec7d10df91d5e3e787569c5302cc36c86ad1c4f1db42354e2581661bf4711c7d10db5388638381d49c3f3814383417f812e05fa70ec0b905ad1c7e37a87ab0e3d386e090807b1c331bbc70bc7cf0d81385607d8e138e1238463e886e69c1f1f843db4e0d8d6e1c82705c72101661adc37046b38da21acc37480fa8307025c0c14e0983ea08d20c1c0ed03050b261648e0781661cdc702c7cf0db11ece02c80ac847f07ec11f46bd8d7a1eca701c097030538061d4854b095137fe10282070ca11afe35f87ca9bfb04c418f41e183c206b2334c6690786130a6fdc2e905f537e633883290d0d37de33886a3065a1a1a6fac1ff007129161638a449be707f402d82268e7b1f8439e4df1866a0bea6f7c331022a0bea33dc6530cf537b62a086989bd719bc28386a306661a1a6f4c7790f1b1f843c64de781ba0b5a3bfc7e10efd379616a82d101a1378e2a0842f0879378632b84e908ee125a6efc4d509a203da6eecdd707ca30e26edc6a10d15376638c87cf0e6d1d063e787409baf0fdc1f18c3c87a701dc1e9400180120014000844b07c612e41e281231bab1d746e9c7ab0de937460e485629b9f030c06480389b9b19542ca8dcb8d2a1e7c3e387d883ff07fc10086509b9301dc22e83d29b8f01dc22e83d09b8b19bc2ae4dc38c6218e4158846701a137062a384409b7f07242af4dbd8d461a2a6ddc44908dd1e463e787909b73151c2224db7816e03140f64db5819607b26d9c07101b602226d8c071082202226d7c0dd06ca0b7a6d6c46b1b571d5c6d4c7cf0ed9158608182190071138e158861a89bb138c32384dc8abb1584066855c9b4f089410e80389b4b153c34c4da38d2a1e346d0c7e10fa5367e32986790b221f0c3cec7d70f391cd613e86950e6a1ed43ed4d9d8a8e1a623efc7e10fbd366e350832f0a2e1a1a4a2cb5709d62d92499c945067e0d1c4994945928a0d0c5594d99890a121c01c4d9784060acc1234d9588f614826c9c2c50c1209f233bc6530ced) (ReplayFast.packedGroup 6 0x16cc3cb879a867319247e283351f8607ac0ee81e7029e3d442dc892f0c9204547e2867106720d5448d43398c920cd417c8fc50ce219bc32c833906aa247219cc4770682083c1aa89030442248c19c868d8d221a34707c57b1c1d3f0e33886491f860d0c7e2835512493f0e3388a5b06a23f0a7e2c3351cc13f0e55886a306662b7c7e0c1eb06e13efe35186989f7b15147b64fbb8a8a12a27dcc6710bc63ede34f86849f6b03ac0bd4fb38c9237c27d4c6a31f513ec62c08faf875616727d6c4831c013eae233861a9f530ccc1b848d98d3e1a62438c87111b13e9e32685a29f471df434a48719f4621c27d2c6a10d313e8e2a388d89f430cd43434f9f8a7e120c2554f4b885e3d2a7cec77b0f3a163c31e84968a4f154c2934f9b8722378a7ccc22105fd3e5e2f2859c9f2b02ac2224f9386620c027c5c5410cb61604217852d1f1617f27c8c67306393e3e1d784b09f1b1aa42b94f8b8c1a154434e4f89890212aa7c3c3b30b453e1633981310639225e352869890e321c41a68f6d112d3e0e2c085fc9f031504217852c9eff161401c4f7d8f9619ea7bdc65b0cf53de635386989eef16142c180389eeb120c2964f6b8a6e3daa7b9c155034d3dc673586769edf1f1433d4f6d8d521a627b5c4790a491d7e036875f1c8238347228011046d3da604984550f313d9e2a085329ecb0e0420083d08f6f16cc3d187b69e17074c785809e9ec70dfc1f58eb9878e3ae40404f618dde1b327afc18f013d3d76021825b07ea02027adc54903593d6602183e1078e353675c807c98ef31dc6a883f31a9531de1f083e91a9931c663b85af18e1156e2ad84890a593d5e0e580ed02f53d5630f85a90c2915de28a85758aee1a5c2ba4f53813e3c2c0ea4f519b7a376c0f64f4f81b636c602b8db09e9b06fc18481209e97122429e85570a593d2609a84cb02d13d1e07581c5033205ea7a2c22705d60bea77fc38109aa3bfa07ac17b02fe03d42964f4380aa104c0444321854207d419d830906413b7e2c48ede9e8300d41ec4f3f812a06aa79ec38d07161942396c09105460cec3964f3b8a8e10f270bce17046d0dae1b5869886cf0d9c34c4321864209a279cc4790a413cde0f88e8f1c2e08d279ac2e905f13cce16d8f318d4e0dc2797c46307b13cb620183d29e5711343cc4f23807a3c8a794c03d07e23bea793c6cb0eee11c2792c62f0d313c8e0c480a09e4316042ce4ef99df21bc278fc2b10c5a0b6a766c0731d993bee77d807c9e3b1b340504f1b889e1e6278cc54b0d313c5e19d82a30df61cac78b801504d13c5e19d81bb02dd13e627c84811c013c561bb83c49e27185c0684f1181d204d2787c1d51e1b0284785c6cf0e113c2671f83ba9e0f08dc00c83c69e0b16043014f038dd21b42780ce9708d53bfe23183d09dfb1b440504eef9dde03ea77dc6c31df31b3c0504ef78c3a17ba38fc1230e3e08ea779c7990dc61b043b08ef29deb0fe40414ef3810200241e24ef182463bbe37786e4824f12f40934e218f323882776c49501f9385670a81d49dd70e041ec4ee98d8a0202773c4651da70e041e9472f87f238e2190c3210e5d3b162d68ec386ee0f1a759c46501a13a9e1c0840307753a8e2cd83ba9d43130c3c086429d371b140414e9387020eea740c73104cd395e2a381ec9c7f0e1c1c286509c73188c227846c9bbb102c76443219caa3ac218cc3190c920c826ebce3f078d37260468ec28f7301b43dc423980da08e2356c06f0d59364e1c48dc88ac304442b04265812209923f0c44d08e11f7614e8e388fb7024c75947d9854e3a9a3ebc06f1cad1f560468e808fa316e46ee47cf83663b4a3e3c0771d891efe0d98e9a8f6b112c75047ad811a3a8a3d5c3f91bad01ee034807a810301a4040407d80d201f2041c0690105164e32a859282df023c0b7423580da08d2051c08d0145099e048826682e3023c0b84173811e05ca1e3c06f078d027e046809e8847024c21143c580de0f121e4c06f079108ee036823a846f01b411b412780d6049a091c06b024504960358124824301ac09040a1811a028224dc6570935127e32b849e893b195c24e44998cae1262134c09104d1109604984248cf3194c33c467d8ca619f224bc657092d1ea61a28d928b2b19542ca458f8caa163a2c8c6550b211e963e387a48f3f1f1c3cf47a78fae1f52399c7d70e651c163eb87048d631efc35847878f7e1e1a38ac7bf0e291ba63df86e88f331f3c74947658f9e1ea23a5c7cf0ec91d263a587488f031e643c0477d8f321df23b1c7990ec51e8e3da87a68f431ed43d046b98fc21ae23cbc7e10f451d1e3a387ac8f2b1d1c3cb478b8e8e1e2a3bbc7470eed1d563a387548e2f1e5438b47898f561e22386c7ab0e191abe3e886ae8e9f1f443a747138fa21c4a34ac7dd0d291f563ea86948fa71f4c34a47bd8fb61a523ddc7d90d29190e3de86428f6f1eec32146b98f6e190a00dc6b900351ac6358801a8d5f1abc00d4e8380d23a0a1adc33b03760a8c1ad4eb180da3ac2716c0e700d638b2770c1b11dc13b960318db0848f01d4123424380ea090a122c075048909be04c826e826b01cc09a40ad812a02b2044c071011105f604b817c82f7025c0bd4181812e06021eac07707a90f5e03b83d687a301dc1e84dc78712371a771c0551b65365e03a8d969d073a0c03d4ee1811e)) (q (ReplayFast.packedGroup 6 0x58484490a98ad2429e2b68698a11301c48448bca8f971d747208dd31c8a003c09147638ec61f2a852c2a70ded3e262a58f88a14701048524ea3805600747514d0fa0ce343c0208e8f03e2428a781c59b0516089a665c18f1e05319e6338ccb031631a2633c18f030e319a83fc0c900e601c427e907f02c23e7c6e850a583e2092c74790a38d861c4c10b50a18d82427e3778f4ca13b196c34e509b885e17f2170c309054e0b827fbc1b91fed421e06280271b4a05f25d1cba3174a062c5f14ba3831e061c5d14f0381423c0c07e507980e202340498bad086e3092616c2a9053630b43168c14988f3d648438c4720f20f6c340807700e200ac00e85110a0e230c84e85e32135427640d888b018e02dc03b807111b60b7c1638c1507ce350a84dc8d707760f0c84cd0851845425e7e5807ca12b01dc0388c2307ca30aa75cc019000e3ae2849c56517f5424603b807300e22f841f28bdca11f01dc0388bfd07ca2fd2834c81b11ae41f48344c47a0f2311c7ac80c9018a141c2b25079a10e3d6419a9075212241e484750918a323d62843c333210d423e28c884ca11b010c03e839b0e9e1b0a843d0751eb2141c06480c500ea41f484350318c1640c2334c4770cd1422e1698372a11303240628564a10f15946944bc380ee2f0c1f383f1190d2f0e03b8071178a0f745e1508587ce0fc46af4d878ce20cb481c4c4780ee01c46238d8707f630ea623c3e707ca311a83fc07700e2310c1f38d80a0f711dc24b4f59903641ec199831f20fe3d6283dc07300e20cd40b38165021a36da18fc67106520c7a7acc07520f634a21b1c2c706c5346e1bb8f589a1301dc03a80711816342412a8d1aa10701dc03a807107c60fe46055081915a13a4461507f90a208c446b507d90a2235c118881aa0f70324062807700e615942b1866f0912138283cc35110f141de81c86490d460dc40a78df0a0eb01d40398318a0e7038c3ad5071850a0b5a837c07500e2301c68c82551a0d342e127824b1a1541b6110906b9f4e0be218fc07500e60ba418f506980ee01d42e683c31a65419e03b80711846092c68750658d8e1d741f38e34a0c70a6c3dc46ad8d5a08da830c64b0c9e083282fc543035941761bb83df0789416e0f89059855208da82bc46b1dd33ba43b84e71889210941cc87698ea21da2381c46507a5099619d827504ca05bc00280151ce1099638186f50e621b4c1328007013d05ce28f81729ce30a64738505581aa066c0565053816e02d41c1806100714146150823a8ab71504213855aa09f034c044504d80ea090401780d0a0971f0c3ce858ea09319cc3285047864e37ea822c2ed02160bfa821c3a1076200e2820c60b068a084c1608282a07f14347cf503d86de0ae4314503b8a3217ba3d8c79f0f6140e635186849c2f385c040485390a640b443550379a7631bc13a8d46a06b026c04c86450c0540ce2cf864d05f140c61098594a01f0cc4351900ea05f1404804485386aa214c816c5471d6940ae0f58372893b18f418080f90939190e321877d092d40a62a78440a04f1e9c3e1867ca033025404c9018a04b14242544f6f9ede1eea808c0c3017e026c04b90110aca14c2735c6531cd6408e2ee8678a04311e424c501f8136025c29f84830a6540763de87a10b1d406e04c80c30182026c80b4f6388a23d8a80cc2210525405e30d8600a02b025404c82d3052120a62eb85cf1051404e7718372a023026c04b8e089cff00f403e8e7f0f59403e0f18370a01b04340d2500b8d7e1262804c66f0d0d211e42386a910d53e8e35e87bc9ee33e8c24b485b8ca63dc2423c84720120dc40f5886a908f211c198835110b5402642d8351108d401e159900584060902801ce19024140061578ffc841718ec31e84c28413082410586509fff024414c86e09ffb07ec1204ffb8ade1592796c3811e593fe62d783c89fef039c3ad4ff58126114c3cc4ff384b634aa7f8c2a7038639127f7c11106013fb606e8feb839203427f4c46507ad3f9e15682851fcb07f41374fe398de01146424fe18baa173c5a04fdf8c0e3f1a7eec5c30b9216f459e4fd780e63f5a7edc6290d7a1f226a6cd4d0789398e73185229fb313cc3c586ca9faf01dc26e4e7b807a0282738c275013e39c473d4fd58da602827e9c1b901ce05ba7e8ce7f013d3f3e224875a9ddb013477646e787e61254373807c9f9b038c0738c4a8dcf1b9c07e4fcb8d5e1b0a3adc06b0eb53f26031803883e70a640f9827304cd3f1606780bd0482008c04442cd8c460b327e1c1cb01da04d271bc4c91283118c1eb42e1836638dc09242d985c202ec16c493b8a9e02ac0d643398c920ce46f8493388ce138a3cdc60f0b8e18a2346c5171bb50ce67e186710cde196432483351f8a045417c820f06721e6c19f8343068224e448b893b120e0b9423b822111ee25042e0868c8f373b0410783350d220d1c1a48a4d15522ab44fa85171bb608842dc898d155e08c42bd8fc70f361e5c2da85b30786183c55285e912653f1e2bd859086730ce41a186a3066a04547e38fc1158d3f1e32c86711f860cd432482f90d460ce41a183491f8e3f2c3378fc9159a248e0f589229f973f0452b4fc988ee08641218221041e0cd449181eb026e265456e82310b821a341828ca09f8f1a8c7e089fe92471a8c1b843398d460cd419c8370923b) (ReplayFast.packedGroup 6 0x10dc61b81730d3230ec2b88dbe981301dc03984dd0d320da42b88db6980301dc038843b07da30ba5f9c7ff1f121ff25f8c07100e6139c07c8160834701c403b807317ba038c0dc81230de2384437e87f5175e139c07c818501fa05c40268c2f086e30dc28f8c3b02c2032406281a30d3215c42b147f580e201dc0398bdd01c61fd45f281b91de22f6a3fac04500e201dc0398bdd01c601d460580c5004e05f40c280fd213e1b9225fc4e700ee01cc7cf88b309ba155c45b43ff841601c403b807317ba03e41ff84bf187212dc61d87f51b392f6e022818b01f91fd603980710ae2058225fc3ff1b3a082c038807718460ffc0ad8bcf17ea01cc5ee81b30a2e139c0718075181615b461d84bf089a1fd40ea870b171f1bcc7a647f587fe1aa4038807700e62f740d9807518162e3c10580c7016e064c0c887f505be30623fac29b0fea18947b7835f113d1fd603387f50d6d2f3e3528d9c9797063c7874bc7808a332a466c59d0ec7192c25743ff80e201dc611807317ba2f1c61c83ff0d020cbc83443ff80e201dc105807317ba2f1c61c8763097e12cc07c83db0a36237c1ff83910a9612bc24188cc87ff0ffc2f0881a8ec701dc03884b3019203142b28c3a87ff19dc3b183fe978f12dc2768c4711bd2f1603b807117e60f745fa4bc380ee01c45e18c2f07de30f25e1c3e517730f74619449b87ba305a105cbb9041601dc038849b1a26308a5e0c07300e20f745ed449b8416126c0aa8bc2977f0f746044bb987e22ee25dec27901452ee61f3820b093601dc6af8155190d082e5e0849b02aa082a38ac3671e4a419a105c20b0e2a115c03883e707ca2f345e28071178e166c5de90af00e62ee40e08067177e1ade35b846e978f02340498b9f086e2f1a5dfc07100ea2efc0f890af00e62ee40e080671c8a39545e5830904752f2e30e80c9018e01c4307861b179d2f1638a83e717820f940388bcd09361a04105845707b6322403890af00e62ee40e0806708de1db47fa8799178e023421b8b9e8e2b2f0424d820b179601dc0388bc507f63234600868100e631ec0e0844d00ea32041ed806717e2391437187150eee31f42378c898c3a17d263ec58b0b3631f4020824b03e2085a641c1f10469300603a8077054e32025f8c077011a024c62d843719112f2e5e08155093516c630785b0919b154c4664bc1893601dc0388bcb094a2f041f38c829797082c5e5807109360f9c5e08071029e2fc40398bd9097a41e422b807100e62f6403a8c0700ce0b825e5c07100ee2f2c61144e58c9213925e4c65f0cf5126e105855100ee309c645814d1802126c5e48bba98031544600814d829a15d2810c3090469322e03b902107ce0fe4645502180ee01c48558bc4984f01dc61383e707f23592234c3e707c611a2600c3e707c615447eb807300e22f7c25e88c2893f1fc4170449b8aa23f5c03b807300e230e45ee84b7118511a603b80710fa23112105c46907ce082c24d849f08d230041fc80772152359271ec2a11c793cde1258f369c170ae41278d0898031aa43528c0107ce01dc8338c0387f23542600c3e717760a6c12786df17f301dc03983f9197911a624f849b041601dc03980712042309c5fc8bbb17ba0bdc60081f121521aa4352857120ce2fd460c824906be382c234889897f3309c038902107c6112c2a382f71806428c03a8071181e07c40398bdf0d521a942b8906717f230741248e0b853606cc033830906be08d43f78e0aa153151c851c14d0af1309e03b807118460f8c61350898492418a841c1b303ad408603b807118860f8c61d449f893e082c038902102aa30a2833c0c7016e0b7a810d0a90935343e29b9020893f126c10590a9093d2f2e015801d07b60eec2c5807700ea0f9c1fd8d691a463a8c687449f80ee0f9c0aa8d668937082c62388df1796126c27388d70786172432e88c30cee1f0c3bd906707c2139c27e88b7093e14ec0868802a0cf126c1058155188e237c46b85c90936139c32e86770f821f7c5e5807500e2301c2d7869c9a270f74610449b9a262f2c62388df00e222dc277906709360f74618449b80ea311c46f88b709de01c48338c0f00e62f7c5e5807707221f4433e87c30ef6126c23a84bb118613843399088a0cf0f9c5e5cc4711be082c03b80711796344c45b84ef20ce41fe61c83f11af1419e03b807102aa4262747c34d10cd2f2e1058d13188e237c03b8071116e13bc7478bcb17753a3e1ed807700ea01c40aa8c231a460fec6b48ea320ce206a689c11504152f2e61c8d6517930bdc5e5847e977701dc03a90831a6111fe1fc8d1288fb0fe41fd8d8284172eec03b8071178a0fec6468c8307f2322c340847d11be1fcc1f88bc300ea3204033847f20fe0ecc461820b11a511fe03b8071178a0fec6468bc300ea32041ed8ea3179631f223ecbbb00ee01c45e283fb191a0fe46458bc300ea32041ed802b003a143475183bb179231f2105c65f0cee1f0c3e0879d0efe082c261859308fa11fc02081f11f963a3a5ddc3e71775422618488509797092c40d4bc98b16428a5ddc0711796422485687f3096601d45df807317722f04033844b07c62f240ad82e1177542b60398071215a140c0b050af80e201d41538bbe83ef07e40fb86b8a15b15bc855508980e22f048448bbb02b642ae1f18bc8a11301c45e5807303a2))) (q (q (ReplayFast.packedGroup 6 0x10d421b871306ce1fb43f7820b008a0ffc0b0802902b61c5484781b317951fbe1ff81610052056c0d1807500e2019c5d28ba908960f940d98bb520ce187431686b705522eda3f6c071011a0f9438a8bb48e2711a421b83db02c20ffc0d1807500e21c4c0468ba917560f945da87f30a1a3a8c5d382490fd51c4e2348437086a05841ff802902b6068c10580f9018a01c4013871317de2e94225908f0fda07040dc8bfb17c614ac0d6817c8fdb0114038807517da0a6c07183db00ce0f046e48e1104f2201c5f5471388d210dc0b083ff0052056c10580e30346031403a807100ce009c0d9871317522eac225829b08fe1b7c25e81d5176606145d187818a5605f2389c1b30416126e0228bca88ff06cc3ad43c18de20f0436d446983460ffc234807108fe126c14d81610052056c5e281b30416038c033871303ae1b7c19887ee8e2701c41ff847f0346126c0b0802902b60d7c5e246df8e161c1c379879907830f04091447f87fe058401483db17861a0423f85f28987063c785447f834601c41ff820b005205845e1862d08fe1164234815b178a06cc07187150986151c3f944c38552019c75d447f87ba30d2234c07500e22efa1b5c51d084905860d183e702c10b767eb88c282c3068c1f1816083db1f147334161841603e4039807102c207b42a382dc83db082c01480e30346112c03880c5016e0dac0f6846900ea303c03382a7061206fc35a4469811a023c5d8819b17cd0dae03a8071181e019c1b28c1d05360c240df86b506561fb216ec1a300e2112c2348075181e082c07180290d321c542b88c1d1fae310c14d81c1097a1fc475240298346082c0398071003a00a41ff8bd901c60f742259095184211fc0e084bd0dbe305416e804500962eb47818bfe85bb1c4c03883ff07b6082c0398bd901c6309c0d1844b07ba308423f81c1097a1b7c60a84c30de21b3c465909500ea301c06380b700ce1e047518bff03e21abc1bf8c25086a10dc1b58bad01461d6c1388c2d05b91e06038807317b201d460384fd06320c24427471387fe01c40d183dd20f2308236fc07100e62f6403a8c07053641e43ad447f91960ffc0388c2700ea01cc614856f08fe01c40398bd900ea0c2460344c387fe01c4105807317b2038c03a8f4d180d0ffe1f381a2842f070425e81228347068c105807300ee32d407183ff042e130c2b78d67038211340398077196a01d4691806706320a9c18487ed0d69130e0d1807700e632d403a8d23061211fe18c8850842f082c03981a300e203e40b241a387fe068c03b87811002300c40083db0dbe082c0d1803f00ee00ac00e8bf901c6130c3fe8bbb049e0a6c72786c30d923844389873b100e11fc0f887ff0776162c10b47ff816e007424983b301fa061405682711dee0b2a3fec07708f9130e5fc80e300ee01d43ff87fd07fa130c69947ff97f2038c01f83db00ee2eec72786c10d861bbc3678e11100e1ffc1fc8c728fff2ef43ff48079d46124c07f480182b60ffa04fc279013d1ffe03b8073193e038c7a646df87fe068c3c0807700ea01cc0ad8c770ffa0fcc65d86df1a5d1ff603b807500e632f469886df849e0a6c36f47e987e20fec6bd478186ca1e0438a807702b611f23c0c0c5016e153c72b43ff8346082c03b83ff19f61e0467b87e900ee0fec680871508761ff23f4c077007e31a43f487ff0da2027c13880c7016e2eba3ffc07700e632640718075171e33ca3fec3f119fd1fa603b80c5004e06140bd8c668f03082c03b807307fe3264071807519e6068c261d0a11c9d0ffe3c084c3036a068c105803f07b601dc03a807307e20fec0ea870b0d8a1ba403d83ff0ffa393c6518d2f0fd234ca3fec07700e6352c6aa8cad0fd33a8c071849301f9130e46581a307f6130c3c0820b007e1fa407181b31c291fa603b8073197e153c38a44c38f02082c07c807300e2057c0b084e70fd2068c105803f00ce0fc41fd88030a1a140c28b84c30ffa1ffc40381b7089a11dc32f81d50cee1c2c38387c30f821b1437987990ef61dfc03d8497098a14dc3e78801045a01dc03a8d330a821c525d7c33105ad1e06105818503460fc41fd8baf0f012fc62a08440975f009c062817a8f03061c03b807500e6019c6338cd119c2324c6728ceb036610ec21b8ce70e2a024c2248cdd1c9e0a6c70244c389ce143428185170ffa1ffc40384770cbe130c3c08f7c9197082c07c88c180e601c40af46b3831e1acc45943ff9c1601dc684824b1a19068e038807700e62f741058c2307fe068c5fa81b301c6048c379870b03aa0614038807700e62f740d980e302461bcc38580c5004e07540bd818717c922ce0c780a08feb0a2405641a380ee01c40d1815b187112fe33983228347031405b84e7034613bc25f8bf10fea151c0f6833711bd1fd634c83691b6e15c43508fd7119512fe1ed81a300ee01c424a8c2f09de01cc5ee80e30a9e12fc3fa80f903591fd627386990fea15447eb81e521011fd603b8071187615c47ac88de897f00742a7807500ee01c4605807317ba10dc0558c3701261eac224871518320a6c3ad81b303722fd482a8be4834701c403b807309ce03e40628027097e1fd45d781a317ca05f40cd8160834701c403b807317ba03e425f87f5175e139c07180c90372048c37886fd03462fc45f98c01181222cc46084b102da) (ReplayFast.packedGroup 6 0xf026dbc2310b65368e09d8141034d368622f855e9b3f01dc7594d679e7a0f626a5c0bd0ac934c608682fe8917122c6d34d2f88ce157a686c2c7141132ee30485c30c1e32ea684c2c50586269267fc3311cc133ee161862899ef122c328478d865237ea291c78d0a4533ce28c8337866e36f2673c2c712ed3396197868899c30b143144cd182b63dca665c7a71d5132f63e487a30b6512fe09884be97cf153c0538be699770b0c6434cad858609f25fdc53716dd2d9e54084ef14ed2d1e29b8b109673109c21e4b2f8a6e2fea276c4ed16ce2ce2276cb4716b213b45974b6789d613bc5994b39967213a45b34ca3855a035c16d4c9f812e3cfa64cc0931f9d324e06780bd05b5323607e8e1303a9322e0358e3a99131534087850f096114862908553160d321e7ed8e66990311941e84c7d82d6149263dc059015931de5498351163131ce02c80d7015931a62a98b6698cf0e442574c4396a6289446589bc96932d2429c89529883182c3d3495d8a7614dc4ae4c3f8426367a61dc5470ae530e63cb87c0986b15ec32e8e5c985b16942cf83b71efd30a67428638984f141c76c4c258cae3dc260ec65d18392d862758b60983b16f433c495b89d6256a60dcdcb0b2130662f085c913a922c600d88b090f3006c43c4c058c0e301260bc16b035130466d18f6a981f170c60181ed83da1f92606c1cb01da05f2604c7c30cf130162e790269807198c307869c98032ebc31482490b651eae246865088fb11f43d54bfb88f23dac6f4849697f3154c5b147fd8ffa059a5fbcae1175e2b7a568c34d15a12b9e1a68ae697eb0e546f04bf3876e088c2d14bef8bca0eac20c4bed838a03425f5c2d307fd2f9e1db844497c71e9c5efc7c31ccd2f6e195831897b30ab416f47fb80361fea451c01b1145099614e826497af073c7a4472d83761cb207fc04d01fd082e2dd820a809716f402545b18cc616c25eac3791ce12f4e0368ff097a311647aa465f88ca3d02262c65f09892f2e0728bda82e706f40b94bc588b23fe25e1c5bd1fc12f060e48ffa977f01147af452788f6149a5dec6a50c712eee22887da8faf0a943eb47d5807a1f5240cc54520490816102881889fb018c27e43c188920f025dbc1cd0f0122ce02288b29767153c7ca4bb18d4e422a5d7c5bb1fbd2eb615b82468f9f01ac3e74bab81b61f1a5d4c6a1205d2e9e0869046974b01448274ba38b5e1ab25d0c467056a03425c8c46309923d925c7c5090ae52e360fd8246923b141426e48cb8b82084c3058fc6909f0abc12240ff892a03fa36ec6dd0006004c6a64819861a090a403c1fb0485200e2c0859e90031b0403e47ff9c3201f23fecf1102d11ab675c86ac8fe707d482844c589d611dc26247f181ba15d23f7c67307a91c562e887148fdb0f9c3f447d18fa2170c2ee89b48fa326e42e38b4288fb11f43e847b181b60b7a3d5c47d0f56311223ec3e708f91c562ef85db13b11c4e2dd85d10b9e2d0a388cb3f1fba2cea1dfc03d077d1b7e3d886288c4b0fe423844fd850a166c24fc1fd044d11a60e68fb487ff1a9c31b43c186f210921dfcfd100f5013e02783ef0b1a0e6a1b0c69f066a1a12183c587085a17f2105c57b1fbe183c48e41a38c8a192c6ff8193855e09020c8c05d0159027e04780e70372388a025c65d0af6412c33c4029916e13ac461401d8b5e416200dc1a3003600741f3807300e20f8c5ef401d80e601c400d8029034600741f3815b17a100760d183e70416006c039807100962e840c781d1003a03e440180678a9e06b2025c071003601cc03a8bd5171a007427380290346082c183843b08960f9484886810e2a237c5eb829b00ce200c0258191032619f446d87c30c4a1e9a033c071003601cc03a8bd50052068c00e9091060e10ec38a8bd70536112c055883d0096236c161881a80971fcc033861d036a1ada015c18f013d007610581a30052006c18383ff21220f6c2a3807300e200ac00e815b0a1a140c5e883bb1d46162c5e9804b0e2a2f5a025c07100e601d45ea81f108960a6c124836100e201cc03a8bd5049207c402580b7003a1b3438387110eda22cc10a846f174209c416280ad030a07621b0ce2b046e0f0c40c430787ce2f02170c54b095d07e629b8479092d05860f8908880370584105802900e2056c1ff801b013a07e434b85470a82421c2a78ba3100507e6389801b013a110200dc1a3041600a40b083ff08d21c4c1f2844b00ea01c400d8c0d1752304c049843b03f21c5460241f980e201d40ad8bed0366038c0fc829d0eb507e621d807100ea032406284b3097a304485385648037082c0d1802902c20ffc234871302b60b84286801b02c20b8410581a307fe1c4c2a38503089601c424f83c3077e12f426084bb054e13f40fc8093214e30fa0fcc1b30896038c038806707821b7c35a86b70ece075c0ea83070c4a0d84163819320c607e42118b911b4113f610581a300520ffc38981b307ca112c071806709fa024c75d44fd80e2306c38a8c40893f019c24f42e18346082c014816107fe11a4389844b02b6019c3f684b309fa006c3f982e080370f6c22580e300e2019c5fb908f01260dfc7518beb009607c400d876b08451fb63f681610052056c1ff81a300e2032406288c3097a424a3f6c1a304161fcc0718067054e06cc2258eba8e2711a41ff80290346)) (q (ReplayFast.packedGroup 6 0xb7403a807310ce0d545ed88508d0317741618609190d0b7646d888b058e02dc06382df11ae171c68e8d1f045e0b7446f85f30cba0f6c81187c10fbe01dc03980711806183c6ab8cb1183e06fc25e84570db90b7616385c71a3a01dc0398c470aa2183c6ab8d49196212f434082dc9a3f235c46d888b058e02dc06382df00ea183c68f4d1d80ee01d46ae8d550b5e3472014c4b30052237a105c663041500ae022802a9e93112c83242cd853e0b32280c66f0a012d260558f4892bb25745a44d9b8ce2366a35ac06b0d691f2e03587ca9baf16bc6eb801ca09f06cc8124ff787e23fc6021807c9a9b41941f38dd30f7e005c0028d4c9fc3023c7fb4df580aa37d2620c65518813f7632a87a68a0314043414f25826a0bb417d4e8585623fb2221c0950136110a6f3c2ef0f5533de2c183a70b392d9e326864506392cbe37e86c282132d9c54d41018202042411082950a9e2cba64fc5850436167a5f3cc6916dd2cbe2c08f24906b16042d141758ce633da087c22510690426084810f1f2a3e24597810f1f2a05d45784b2f95e22e9c1a88a9a82eb0d34824410f9f1205d4084cf951d0a153c08c8c9f021e288408081090359043e257864b165d04261dc810f043a20d40ad8108965f288425785a3090e369a510c3a7090a12ba454ca07069a28620bac1751162153c08084450a9e04045108441076e0e442c08f950202108404d842f1fbe3f842cf8da7020e06ac0b588a9069a2b8a454cb03165e2c62315caa506aa29820f0c09b209d05d62c08de70a9e04047bd87c30ef618ac2cf8fdd013622a42148027020e18d40d5861902ea034408681e0915316042ce83910b3e026c1c1842f1152369a315cf7b0f861dec2a786990b02040431585ff1f0602642228be7060e10bc1c8859b1fe222a6451801b03f222a283cc0b501820b5a82ac0cf20a9379e2a78f95020216048408de705ae02d405b8441085a369431781a9035a41e42cf5081855a0ac42ff507981d6369a834c2ad04dd418e031859ca0b30b041304e1d8196387282ac0bd05ad414602480a09cbf1a9c72f504f870600e2825c3311ee5412655e84ef158d40be4de823116a9409e091800f0f3140960718122820304047cac6a71b493a165d3801b10f20d44426448b89163e524bec34512f9122e3d5848a82033e240804e7981f638443b74d0b81723a122ccc46307a504060808d0b0b3216042d1842f1fb9368e27384dd09d914863299026820339e46858599012a02742c085a30b3a083c02d85b91fba10846c9854f085208746d2862b0bfe098c13780c701963f7c6d38563204a2c7408382fb1cce2ab43e187330e7e1e3c508834105021a3c817816b1b462e9c08080f708ea14841aa8a66a05f0d0419e86410a4a2c42812cba71efd402e1a88a569fbb16047c1860303fa40927cac2e920913d7e215843c9443160c01b842d144139e62cc854f085a10f2685cd0b0c9a08846984d0b8b323b6252fc5af1a3520d66d38fdf1069263652f8fdc906b041c17d4599906a09c44c688030b32087421b8a2094fb29f41aa8ac299a30d4460ac34d149d2bde01f807c95972bdc1a68ac294930e047ef498d886e3e524c0c98d130128868128f82943b30545ff8d0b1a0d25f6160827a92e72c0c1a68aca906b01741c88ba5012a02ac41a82b901ae0b5c2a783b3074a031c06783d314923e247ef900b041e369c08382fb174e25f423e89e5143a25cc510897f8462172c73c497d89ce33440bb8f5f12fa27941a88a0892fb25fc2f0897c9ebf3d7c5204ff987ca0fec6114a49906a18bc6d247ab8ce61eaa41ac437106925f62e4897c906b3fe4055863500ba025441a900b043a1664812497f949217344bf50258c061864137500b8b3e19342c1858505fe3fee08380389ff3166c055805d012a20d41d28ff19a623f7e17582ed00710bbe1778fde9edf073c0b344e59fe2057c0978e0282030404095848d09ca03da7afcf5f1ede282a7f8c12b02bd3f862cd8d308a8712242a14f959f0618ac6d24c159f2a30527efc2f1007126361a8835513193c96792859e9fbb2ad41aa8a709fa305dc299410f874e043c7e7d04505fe0bac01c4f9584aa0924603454d9856351c1278d2a821315346cc8039021212aa7c4c549112d076e0d681ab03b6380a7bfc351069a295a6fec6731bf93df605590289ee704341804a53869a294a578cb1d15f613bc5784f7183ca15d27afcf5f0cf93dbe33e87c30ef607e47484c159a32342c60a46dd80de1b7252fc351069a297a553ca6306aa2a9a7afc3510f860d343bd8a5103f229527acc5491f49199e32d86669eab07242b24ef19de234641298c149e93153c2214f418fa226dc5a085cb16893cfe34b81a68a87150c2964f11865e0c6a785c81b0b96235a396c1f50e593c0e15882de9de3094412d8c069db308842d141ed83da427275dc5491ed93ae615682da9d6707942bb4835803620d2754c279077d3a9631186b69d470e041ea4e638b7e2e2a3e9c5d71359148e29187d28ccf19943338a8a8d3b1d9c3b7447b8cca154c23d8e630d393a1605e85669ce30d445894e4d8c4e3932730c9a706a2261a516c553145939761d184ae9caf00dc1134e4f8e961b3271dd00b0cf938562de85d7139d382e08b80a700cd37a63cf8bae99e717a46794dcb80be3b2a6e4c6db0ece) (ReplayFast.packedGroup 6 0x7de34f8321040a0f9c251863908fa30a40fb830918260d9c61541f78d3e0c8410283e718561a7c31c86310642081423e867f10be185c61484a309423fb41f38bfd03662e4c225806f05720d9c60982a703ee2fa40e684fb01a2035c5da88ef011a01847228bcd0de61f3a0fbc2a700de023c3ec8e45078612ec2608e55047208ec0f881f70e4a09820b7c0e70da21b3436986f30df61c347168e9902dd15a62b2856911b1128e34f8321040a128c3f4c3e507ce2ee2251c69f0c720c84102847d02ba0f941ee8d6288fb11f406d808900ae0f941ee83e31af90c8671b894109a61a0a102c69f0c62185c614863910be128c43a847d187a1fa42508fed0a2e144428382050aca34cc0e781cd197e33ac1908d6889f7142c27d856491df23bc2c090b30d3215a472c48ef87760e0c6e08bf10ac5128600f8031218a355c1dd4367840a12848494321835e34041908e7d18ea1bcc0c490aa86430d9c7378d151c3a0a1c69f824b06410d9e21d836690eb128c34f863901b621d44498d7a90eb0fb46c1815d1ad1128e34f8639094621d4474c0db1127015c04448759126057443a489387ee0fbc6bc487587de357a437c5170a0e1572251c69f0c62185c614863908fa0fec1f78c2f11b2128c2b48435040a30dc60584490a82158c2ae81cf039a12cc5ee87d917c908168008803040a091c0118037077508163388685048208140118f0890bf00a4415c5471f492056862881490430d3442f481590ea20ac43785d71042205243ac86f1056175c477486f90de224c410c01f005e214c4108874918b026c04c8602917722ec27588c4893311dc27584988887152c1d98442905315142848f8e904320ac80a9019105220842ee88e8905320a44154291812a026414850d7813602541d5843e91d7181c86288ea9b0f16e41f587e89aaf030c05f901f0a1613ec2af48ef869a2032415d0c5105523b6627858d18b1239629e8532913b1a5c2204875844e3022415c85310562394477887511da174c41148758ce216e46ab482b90a616e486b85c10b7620ac6c386711aae22741a68874a1af23ac4378d8711270d3444950d583120752869c4a50775434672083c6a19f192417c50cd9b2611023b1c54b07661d8c7c350cb925e14ec563507b806a123c562cf6720f614b2495cac50a7214dc4954ac5925a14ec56250c995a614e44974f5f87463d7a863c4270ab214b2862c09901363c122abc4ff0aae15ca42dc60710b5430e0f5851aa183038c0e081229b7f14ac6df50bf8eae1e0a85ec6cf116542ee360807aa1731d5c3a650b7837e409285ac57b203936de7428630915b0134456466b8cd636da859c59d0b3e0bcc031821d0ca238fc2488038a1633a7442786329f730ca47dc50af8992371a234cf6708d214b2856c2eb05f1379e6f380389d0b119c7424c8d81c606cc64650ab8e1607523b4c37908461da41cd50238cc2408a66cc091011e3362854cab106aa29b25d1c4591745428e0da86e2a143152c258509f8cae14ec3d34ad195a22c326ebcc5918a2316c22c81f106ee0f7c6eb4b8b87be12544a449df93aa2e2c4ec89df0b7627724ead09f2142275c2e189d4a14316f42e789daa13f172c2eb85dd17092e2e5c58b890b8e2e1a5c5c5c10ba62e2a847c041211d427612d8082a12b010403e5093848a09041898dfea123039c0914209841209ba3f3c1b30fcd423e12a807aa1131c340eb508786fe11441e3507d807a01f250dc6090c0e286a83dc1cd02f5419639d87dc9c0f0a7c70382cc9ceb06cc73a8120808f062402380a0a0bb1d5436b503d924223f411889689f9711741c483d89d973b2c7dbc2e9064a017c17d475f8ebe0f1c00980190f713e161f1846a9e1710bc7b34e9d856e0912747c1150601394e3e08bc89c77112423645018d4214026aecfdf0072040c17d4d5786523eda6aac47709d638ea6a4c2e917dd12b608a850f0959347e3078fc70f3a34763d7903c99e70ba418d4cc184520c6a658c4330a59311e1928dfa918f08844634c3f8a72307e1a187a698130c9479a42c9889a0b22600c06303c12fbe1938f848fc713ac3f18f7a97b701a474e4b2f807e03940c38171165e01f248ec20507b2359c01b83130485237e0e084b72049236e22b905c91af112c25c905c91a711441bf83c4918706dc0ea48b781da2eda373c03f0dcd049e0e08126915b0ddc1ef888b892a0e62433c5810bfd214611885b6908b1b1c03e483d869a211240dc07500e62f6a3f3c1d30fcb394c03e42dd8c1e33020f6cfcb010100a640d802911be0c7c0f682dd0052237c00d8cf3115907b6445835110a100a645b82dd03da235c00d88ad00521794469857b0cba3c2c35382d30fca183433c87c90f460dbc2d9832520f91f960f68beb05b907b646b801b115a0b7401485e511a615ec32e8f0b107a182c61f402991ae19747858c090f3a235c78582dd00521f9446988cb107a1f9c2a881ed0c1a219c45bce8f1115219e35382d30c651f9600d88ad0fca0b723f3c01b115a01dc039891c8053006c45682dd00521f9446940299186006c45688d70cea219c3f383a90051219e00d88ad00ee01c420c47e78ef6006c456839100961a3c83d83a9116d1f9603b807117dd1f8e3e1877b20f50b7616e80c9018e186a3d2c57b0c0e1f8c3f287e70f3a1e9435e8c0085bb)))) (q (q (q (ReplayFast.packedGroup 6 0x316c7198c51035e101c2008c6318b2094c33f804318ca2f6c3ecc0910126314c2fd8c5c825f38cc628806d035e033406587d91892072c0e78c4b18c20a9c047812f173e0f9c0ab861d1f1e04bc5cf83e71c66314403687d91892112c0e58c4b011e06bc1538e450d8a39042d78ec580fa00241e3412f8fb231247628147025d3c561ee8f14825f1f6462481c7039e318462f857507c612d40978b329d8b112c3ec8c490396312c04781af1c66314403682a71c8a39040e78c61019a032c1ed81570c3a3b1462f84b5178a3e3a3ecc44b1c6631440d787d9097a31840e6910f98963f341538309221d3b161ed8413081e318c7628c588fb31f64626844b1a9a2e7c8918d148fb3112c7198c51038a07246258c61097a1f62891c44b1c66314425c9123189a07143ec8c4aa2470f8c22591230df244963bb846aa24738cc628830911b144865da8b9ea23f115c62d845b08a6319462e83890e05446e2718c6487fb38cc6288253223631841fe80830d8a2f4a88ece3318a201b40d78e2f011e312c0e586f68cff094c154867ea23738cc62881af039e4294624511987f611345ed51178d363192719ce33064e315a88ac2db18a9444e30e84e2a2231514257510f811e1ad2886d001189d442e03e80090f6944266cb809118a5441e14282daa1771e6400390baa20b111c1fd8470a20711941ec51018972048462f81b302b6313287fc45f18c142ae5dc8c6495e72bcc1a68abe848b0abc80082452156313a87ec44906f2108a87dc40b18c543e63138e3a87eb0f6c1fa83d30702316287bc35f03ad43d60df806b06121c7c7228e511caa005411d471f801e004438f4da98c4636a23a2c35f0f321c1c370874506060c441ad8c4918961ad40e980e121c543ce84a86c521b943c625984bd0b4143be0e081b71892313409f8eab173d43b604380de9b6313546304157889a36a202bc055189e092462a8bb518ae036c0ab8c4d02ba0934631806d00ae3164012870318ca0aa462481b318be36c41f6844f18ba371c259846b204f1dc43b686f3204d36c62248093081636c40448c59004a1c0c63290eb18a201b41548c5702ba051462f8c4907da06cc71450eb88163f141e950e9803e026c05a881518ba318c044840b1f86316a873c5ad0c3618b463150e580e2036c0684f5b9eb622da870cc6121c212d486c8c5ea1c706140bd50e198c22f943ab90b3078a004c0048c5700fa0c443628bd318a1437e0da829d0f31437604882a31c89436e0a08c56a1b3052462b50b38262112c2248c5b1f963172855c24b2153315c1888c509f9338fc7e4509380ea423c03d8c4f007607ec02180391c7e3162802c1bf18ae0c446244fc39a2a0dfc22486831f093e3e30d8c649eff2ed46244f59817602f430d4d5f852e0a6414d8c53200a314265fc29b089601bc233846118c231740498cbf189a06dc7228e411abe3ba61f18d149abf234c25e84b51892051c62f4cbf8126112c0378dc51abe390472281c1197d3aae6e2806f18aa095402080810d821d5c7158eab18a20a6c0f88ceb046a3194181846708c2318462e8ff511a607040de84b318923f0c6254eab9b8a315412a804101021b2439d86c10eae39f4632846708c2318462e88d3097a12d46248e998286317a73ecc5504aa0a7c3119007059609cc6294e5981b22e7c6e2825500820202476c20303f60a4a2d0c13518910a36103820318a6083c05e80db18aa0a341398e590816101463185a111da095c4bd4e59806e0f4a6d7cdaf18ad357e4698cbf0972357a70bc62708e137161f383e3173e357e0ac8c5e9aaf0c4462b4d3f86fe0de462d8c591a6710144494bfd82ae315a033c5af08b2188c6758b9f18ae05740ab8c5f189a21d41f187711c820f1c1e4837f17fa12d462e806718c100662d784591c8239541e380190039345662f8d0182ba315a675c2a9049e2e8e1f38ba2997f04fc624467f8b5630dc33f4c75836a313261bc0030022385a614c093089201fa609c62708e5302e25981228def1bdc624406783a206cc0d88c491896019c45b4bff8376312a5fec013053e188c225806f1b512fa68038c5297a309546274765853e0f942258bd10eca1db47554be598ae2f860a28149173e0fa462f4bdd836a05046264bcd89aa2ee634d8c60976b051462b4b9388061c0a4c8c3dd07ce30c2269c34d132113362668a6b06aa2aba266c351069a296223ed0a906a211f2263c4cd098e1942268c4d109a637fa577cf7f14b729a41aa8aac931f136432849378a9e10f2477cee91c7523a62328ecf006e0f6246cc1b30972049243ac44b07c611c242fc02507a51f3e22786168e4b38ec341c76f0ece108a33fc2a904a601fa30bc3f908e23a5c03e45699ce611b22a6d00720020a4a27dc75b0f96128e00b83c4894312846888d2b049630aa250c4a104a609345ff44a19a0e0964603447b9de21532102c563202203420fbc69f040a1a2c199869f0d3214d431882050d0619bc33881f70c1a128c29e8f5909422bb4552893715de05b423d44a38d3e1a6410286830a823712250c34d149e0d445524367832a4102190c34d131d0816437854111b107de34f8639094623a434f8321040a0d9c1f281f688fb0d3452d43678d3e0c8410283e506ce1a7c190820507ce2f821b3c69f0c7218c4190820508fa185c0e784cb0ad1) (ReplayFast.packedGroup 6 0x7462d912b18c217dc62e817308a6389200ec4d7003231941588c55056e314400e872d18ae05145cf8be10282020c62686c706be422200ec24f2241006600e84d7003231541578c5100da03b4625872d011e449c6ef86da803b03b462584d7003231541568c5306760abc62881f5224e391c13440198032314462b80330622090a00cc4d70176008400c824f00ce09445cf8c5b0f8e318a00cc72d09ae033c0768c4b011e449c01a801918c2116c00e8b9f00ce316c09585ab21f60f4a095c06718b62ff4626806d0dc21cec05d8161189e1f7431090fb1d910076396806d01da312c04791270dc238340958c5b21760072095c72d00da03b4625808f224e391436284d7019e00d4095808307b60f4200cc44f0e5a01b40768c4b011e449c72284d7019e00d43ed8c5b17ca00623edc4d507b11cb60768bfe8deb094c04144d7a236314403680ed1896023c89381bb1e5e135c223846508ce11843718c5b18c231743b5851f0fb517e600a825104a631548728b9e89af3cbc0768c4b2236314407880ef006a263c26b912d18b9135e01a8f2f0dea44ac62d80ed1896023c89381bb2236314403680ef01e2263c371876b06fe01b400a84250a3a135c32885f90e59135e26b85668deb3cbc0768c4b011e449c0dd911b18a201b401a80ef01e2263c371876b22521bd40708c61225e317428f81730676314c2fc8651084a0dfc62d84d9220544be625912d80da17ec396c72d18a5263e8968c6108ae114c62d8c5d0bef440c2fb898ea25b44ac2258c5aa2571354881512981da312c0dd911b18a201b4047912701661134630844b0892316c62e84d51f953cbe632812b1772377c01a8f2f18b6315c88d8c510b5e01b40768c4b011e449c0dd8e450d8a39040a28be11d8a2e7a6efc0ef01da116c22c845518c2316c62e8ddf1f95446e6ab911aa24f19fc14b8bad806609023d5c03500662eb42fb82f10f56440a88dc033048d3ba61f38ee9173d185e6c98b9f07f2113430b8c552236318c2018c5922473fdc36587771d59446e88d90950106313c129900118a1446e22e844d0d961ddc238861d0c3e446a30bc45d173e0fe4226861718b23cb4631909d221f3a5c70b4617973e01a422680431fee185c36291050c464374632910b8bf6314a882c1c1036e312486d8c4c9d0701a42269122840f081c10185fe8d07113c62e910b06f21a0a391c03707b23f2c88183d518ba31943918c510406081c30247238126118c63083db088e07bc03682a91d06318c30f8723173e2ff46268fcd836e055a391c5ab0552094c11b87230eee4412741c40b08062e7c62c83790d063ab25e6cbcd02692fa62f689df18c523a60d980e1000a3f348718e82898f06fc035910f098e1b0436286ef024a0484259800f21a231944748c5b089643745f444c79fee316471f807d07b60f9c1fc8c5b18be068c26383d4a21f010488650d1889e0aac7224daf80da314c04886c10f3231d662b8c13837e2f746244a5f98b2316c1bb844b00de026c1ed801508be304c6328a5f189a31d403880db1d5e1b646288c530b5e06d486890dc98eb026c6098c6518b631645cf8c750b5e31440d190070bfd31d62258d1a94bf316c2258c59002a2ff406e8b9f1d5e297c6284c1388be316c62c80150562439420c862d182636bc6264c13802a117c15890e5173e112c03785fb18a602440da82a322451f3e62c8c13081631d45cf8c650086188c3e74c1387b6304c6314c7583a211942058f2d173e31647fb86c70e1a31d487b510b98ba3e3e224846a9baf119400a82b121ca007c40a8bab18c5091668a8c5118b607c400e87230eee375c43a86230c3e31547a78c62824f070c1f3845900de0a9404880b30f321b8c6e986c10ec23e3c2d78c512002213c6278303008202041228c49097a128c0934f8f81220a9422c806f0dc61d843cc86c107ce442a7a6c2a504cd39d673a8c51055e153416d4e758b5e24cc63247cb8f960f12719c5990fff0e247c743fd889e0ff2126c015052e0a7c12643fd836601ac30f83f7204e11c2126d0e518a904be1268251189e3b8c62a4015825e2e7c00a83db0172315c0ae8c5f11260fb462c412f802a04bc62d80cd07e20fec0d7cc5900ff3cb463140159c66314400a844d18c2073c6248309039231340e68fcd1e9a39d437c91270eee1874239401587fa01fc5cf87ff221e31347198c5100da06bc15380b30e1a005462481cf18c2055c30e81d7224f02e4065835d06be0b7c62a40159c66314403687ff035e0a9c7228e55061208ec00a86b48fff04bc62d8e3318a20334049808f015e31746258389039607346248c6121ea12cc25b83d10812317a03fce3318a201fc0478003001e312c0e58c490ffe3d3203fc3fd1c6631440d7912718c6094c153807ea24f38cc62882a7019a04bc62d8f2d18b238cc628806d035e448e722911d8d8a3fda887ce3318a206bc0e381c5221e31221fec12f18b638cc62883fd173e448c2058c630b5631943ec8e3318a201b40d7911d1c51448e0978c5b019a0f4c6c98f8f870210fa1fec12f18b6033488e83fd07a60e047c78c58a23b38cc33fc2a718a10ff60978c5b1c663144066867f18be3e3c62c8f2d18c6094c1fe800322393e3e7198c5100da06bc0218ff7223a1b0411886ef0f32023c0078c4b0242072c624467f825e)) (q (ReplayFast.packedGroup 6 0x1b402b8c63102a01c400c87390e6e39547b4823720b631740f78c4f0712015401c471b80ae318c40a824d00e2005406d86d918a61c6c1848f7e8e3738f438d876701b61c7471e871b1c8e07d4134c34d04d11c7600c80150e3a312c701851d0a56317422a8d3f08491c7e14d844b07ca16b470b87711c82395478344d1a0ca1dd202bc4d118ca015c62d840b0ffe1c0a02bc05718aa357c5da8c4917fa313468a811f889606cc1f184b9023e004c27d44d180ae31546af8bfd189a2ed462481b300d6113c31184d118b6340462f88750972409a08fc3e3023d134620584d10126364c62e44d1889e2ed4624806b00ae31546af8bfd189a06cc7524057a1d21344632805718ad134600a8dd7048a316c7e18c5c80af3d3c62c80db17fa43a4396808902ba1c7c0128c5f07da134462d8e3321d615d402b44d198be0fb4259844f17fa31345da8c4903660ef47e183770f96134426e472d9e9e102c62d869b1f86318452f8c5c8e3f3d3c62c8bb51892057462f871f097212dc62d8e3318c11c7e62f83ed17fa31342278bb5189206cc59985751c66316c7e183770f96134662e845f0499015e4d8805718a1091623082b121c904ae6268015036e06c46308c4b08be3d6c295855e823f06cc25c87ca80cf112c1ee8ec2803b316c628801d189e13446328ceb048a2e7a00ec29b00de111c05e8019002a019c632846108ce3174630809306fe3ba400e875f0dc21e6472285ad1c1a1b047208c63078a43c425a830318be04ac7a18b9e803b06dc0e08c4d18922ff408f8b9f003a234a268c29b0572118462e846718c23ba40498447197e2e7c0208eab17b606dc62643e1857231942308c5d08ce3184049806f088e07ec1018c4f18a60a6487786e10e6207ca103c2070481051637b83e118be0fe42318c550e3e0f6425984d509a231240a286c10dde1cb23a0c2b3056e314c63281bf01224342396c243060606fc092471f87c2317c1fc803706ea0e2462e84491d9e3194311872487c32e441f084c91c6e31647e584070086317463186f718aa096c31388ee86b70d6c62b43e187b638da1adc35b098e31521adc2a304c602440da830300ea01a400c801505721c7c12d825518ae318c627874503f6111c1ad874100fa0f8462c80630e591d062238075003200ec0218c590e5b07847968c5d08a2316a1adc35f06b50f861ed83e107e6447c62d8c5f1c6e31821adc019002a1b0436387410e1a0d6c0e990e318951c7e0da830318aa006400a835f0e3e315c1888313061a312484988e920051c7e629809718960cec40646f789be213a2fbcbd718c1137e62b84c786060c44189830d098e312226bc24f1d3511fe62481bf0ded0bc622c829f08fe314c04882f1091b317c1f488070622312425c81bf09f511fe80382f180ce3142157c4bd029231220d7c1b521ed05ce15b904c82830e045c9411f896a3a62013c1b71fe900660a08c5b089600640b98c4c803b1d8436580828033050462d8dc5023e31940138bfd173e0064624912700d600743ec81bf1de5009e08f8c6505e231440d78c61004e00b40b98c4d17fa3a145cf824f18a905ce08f8c650fb2007400c8c49224e038423f411f803a006462482f118a2449c0a08c5b0b5e43d200ec14118b6006462484b918be12cc1788c51035e318400e8c4b01c205cc0d9811f189a2ff42b782af173e08e46328c5d0b5e0dfc3da875d1ba6440462b41738032312425982f118a20c240b980191892449c07086b5035e318400e8c4b004e00b400a809318ba117c2958d0b01a105ce0d78c61003a312c00a80cf02e6024c62e83fd8a56159a0b9c01902e63122178cbad035e31841598c530122449c00c8c4900d606fc371876b05e2033c07080151d6e1d6a178c01d1896050462d851d0a562eec62e42af88ce2f0211cc45f1b7d06be0a08c5b01c2006462481af038212f48938e510fb2445a0d7c1af18a20c0c0198242835f006462483090282316c0d78c650b5e006462481c1097a449c070871f1ca106be00c8c490382050462d84bd224e03843ec875a803b00746288019189206e4047814118b6449c070844b06121ad207bce9f18b900760b580f7006600740d740f78282316c00c8027005a00cc00a844708b2115c6328c61056e091c06882f101ee12442468d0a835f0064624808f037205ce07091270d6905862268c608283006462481bf006a05841ec8019035e2e7c1e983db0966312489380e1024605cc64c8dd3089e31743638c6502823fdc0418c5118b2094c5c98c62835f00d40b083d9035e31842648c5f07a612cc00c8c49224e03845fe840b080a313463181b307fa048c63286f91bae1ddc3e78c54835f00d40b083d307b60f6424684b300323124035912701c215440e0844d02e62e7c5fe840b0812318c26f85750eb6409c3f0866f10e2170c4704173806a05841e983db07b212cc00c8c49224e0384091875b1ba6000c42241618032312489380e1088e118c22e8c6118ba0704049875b00323124035844708c631840e0912708ba317404987990d8200d425984b707aa317c200840918b23fdc5cf41459fee42740d74141889e1eac632412b8102001c11a40f184a630dc11c40ef88c61194855401d8606090a00cd12701c200d407680ef01e2312c04784d70e5a006463282b5056e314c628833b00da) (ReplayFast.packedGroup 6 0x3de02b8b9f08c203da1fac54d07d704ac0328c631e3e319402b8b9f07ce4154223806907d631448008c4f18ae0d9462684c7036a365c8798c5287d7015c5cf82a918ae0d9462681b50d76317422f8bb8854b0f9c040427387e20de4040809f8d821d2c21140658256318c032821518ca093462885af18b6027c6c98c5d08aa024c03b82a900ae2e7c034801504e60ab436c82d705be118c142861d18c2313c1258041054a317c71781b7038231340a18c48854b0fe4793808084e704ac6318065042a31941268c510b5e316c04f8d930c01096622a804307e20de43b487250b163bda04fc3db049a31440958c6300ca085463282a908063164139809e842b18b4781409f802a01dc36c8057173e010c126809f18a101961268c510256318c02b8b9f002a019431682d118ca0aa42d78c5b00ee09642018c59008609cc36c821484e7118c22e8c6118ba024c1574259802a09cc12c4065849a31440958c6300ae2e7c0328f1f05b631940678297055a16bc62d8f2d18b2010c10a85ef1b263c1210ac057173e0f6c04fc44f1b5e01f2032c24d18a204ac6318057173e01a400a82cf054a085462d807708063164021806518a6024415081f5055e318423180d1012e00c404d8c4b07b2317426a844906f2027c62442af8806316402b8b9f220a3a0a032c12b18c6100c03b80570032005414286d900ca0f2c1e787231b9d085615283db049a31441388057173e16bc2258e7518ca318410a8be9055e314c2fd828518ba313c125804101021b043ab88d3096a146462f42af98c2015c5cf806901220a840fa81c31d021b8210ac44b077a0f6c138812b18c6015c5cf858b042a313c2cd828518b2105c629837701222f4c7208c57055e0f12152c12b049a3144167827118c6015c5cf85ef0b160a9462d85af07ce319410a8c4f050a138c2308f04842b092c0f880410102085438b86c8854b0054077825980ee034401883d28257015c5cf812b04ad093602b86f7173d04ae0958815002a16ac2d68c6518b608fe1588d9e825704ac02b8b9f00ea31441298073054e11fa095c81500ae2e7c00c801502560934129825918a2313c62b8eaf047e07ec1898447061a3f2462c82a51a36316a152cc6504e7118c5dc424d80ae2e7c12682578dee3142128cdff048109360958c6500ae2e7c00a82a904a21b646298e3d1c561b0412b8c5b08b2093212bc057173e0fd402b8083173d09461548057173e111c1268c5b08c611746308c5d07f6070c614424d87d61ab2095c81500ae2e7c00a82b101a20fec232846118b6317474f87610d9609347b18041189e40040958c50849b015c5cf825304b24434628412b80ae1bd45cf4057849a316c02b8c63102a095c628812b017602f406d85f90e3e3152095c24d18b6015c631825718a216b40958c65102a01c400a827304a23154158824501a2317422583e508ce0dfc63083c71b561f82128cc51049a015c631881500e2005412882a5003a0342152c05718c609441268c5b0b5a04ac6328bfd189a0ad46298e3d1bb21f72139c24d18b6015c631825718a216b430e82730c4e3152139c24d18b604ac632805718c620545fe8c4d00e20054158824505be034462e835d08960f94233837f18c20f1c0db90890eb9095e0958c6500ae318c40a8bfd189a01c400a82b7200e3b3c7fe81b518a6008c627825701a202241ed88ed04e61874313911484e72ff4626812b18ca119c63084470122093462d806f08e2055c3b982990e1a31540eb835d20a9095e048824d18b601bc02b8c6301b6315414c827304ae112c726424d80ae318c0958c651bae3154313824d189e095c5fe8c4d09a20a92126c12b18ca375c62a824d017611945fe8c4d1ffa3144036829b054a2ed462481b3010e364c1eb8c5d0966112481342a580ae318c0958c651bae3154126862708ca0a9404383d28d0736c462442cb80720a961c0838918b231741f78e3a849b04ac632846500ae318c40a8071002a0934068428d8c4e1f72126cbfd189a04ac63281b5056a314c0488dd718aa015c63182b718a2094403682970c4e1f7439c87371caa1e647588449089a0c2462e8c6118920e24895412b80ae318c40a8071003204ac2d585a918a2316c227861f049a313c02a81fb1ffa00e405d8375071204bc62e83db0e49093602b8c63025616a462d85ab18a2093405d828d0481093602b8c63025616a462d861f089e16ac628900718a60a9440a8015025e0f6c2028c5908e21a0c3ba845d0e763abc62a825704e60b2a097c0891f8a217a095cd1510e204bc62d805718c60f9430f845900de20545fe88750ee21ddc72083c707920dfc25984b5097231746308c490256117c12686e2846f43fc62e412f8c1a08dc02b8c630c3e1c6c5fe84630e3a2dfc2ba8409025e3f14628471d846e015c22e860d113a18c238dc05713b6273c3528630846f015c631881500e2006411b871b18aa094412b8c51189e315c02a81fb00720e2c1c682f30ca2090c339891c8e37015c6318815049a2ff46268071002a036c36c8eaf18a6314404881f5176a01b462481b5061208ec72a90d0846f015c6318815002a08dc628871b18aa036c757471b97fa31340da835f089e015c63186210572183431a8827104a381a11bcbb917fa31340da805718c620541268bfd189a1c6c62a86210fba))) (q (q (ReplayFast.packedGroup 6 0x15c5cf8257000e007406e8c4d002a03bc62d84d518c206dc22684cf00ae2e7c3f8806500d203c44e78a9710e208b43cc40f1800e007406e8c4d002a03bc62d84cf18be13543f88c6100ca015c5cf80690c2e3174013822f0466261a077c0650eae001c00e80dd189a00542598057173e00641f3844b178a234c6328c5d0bf6314c15086dd036e2f742fb4065803a015c5cf82570f061b0400e80150966015c5cf806504a6092c6318c4f18ae052462f83f900fa3fdc278803b18b2124c27e859b18a63a9c1508c5b0896304c36e4065802a015c5cf8ef518be133c62d83e70105005600c8015026a42a40778c5500ca316c00c8015026a001c05e8057173e093c06f83e703d2020c360856521c103be003806518b6006400a813521660c0c05e80bb01de314407885af21ce3192078c00700ae2e7c1538f37189e037462681b507ce01a468d80f118b2318c27e83eb18a503be00c80151aae04d2032d0d900ca007600e8c5480cb015c00c8015026a001c05e80dd02d20c541878d66803b015c00382b921b6037a003c01d18b603bc00384630559001e077812b02c2049c00e8c5b00ca03dc628829b00ae2e7c1278019002a04d418181f30d8238ac11a80071f963bac62e827318b107ce0b0801d18b6015c5cf806501ee3144127815b010631641ed81f187020f420b0c0ef003a316c0df81c30d0503be093801d18b601dc03280f718a20a6c02b8b9f049e00540f88c53013203bc62c804307e2056c5ed86c10d92024c0088e2b0e76317411a845d01a20ad46328351059903be0f88c530132049c00e8c5b00ee019407b8c510536015c5cf8069002a0e040778e450126317422e80d1056a319400e8c5b0126317422e80f718a23cb443885ab18c503be00e8c5b02c20f4c00e80ef18b507c6093801d18b6019407b8c510536015c5cf824f00d202440fa8fff1c8a1cc4362815b18b20e040b0870318ca09a4703416180ae2e7c03280f718a20f6c26b415b80860fc4040412780ca03dc628829b00ae2e7c127847f003a316c00c8015216604d426a8160803b0ef403280f718a20a6c02b8b9f049e0054675801d07ce112c632812718a6026415a80d100e631240df87eb02b5068e294817c82b701a4745412781ee3144048844b00ae2e7c1f380650536093c0348c751d1503de02b8b9f00ca03dc14b82b718ca0acc629812718b60f9c0f88c4f089e0244403835b189a315c0ad848c824f049c07b82b718ca033c02b8b9f03463cb462c8d9304b231720d1c12701ee0adc63280650c460ae402b8b9f18c618d412d83fb136d049e07b82b718ca0194311844f0566314c0488297018201d402b8b9f07b607c462781fb024e068c62d820718c6051402b8b9f00d200640e191190f3200ec3b682ca83470f6c2278057173e1d9463188070346201c02b8b9f0086316420682f11bf5049e02b8b9f00ca03dc14b82b318a60244060825b18c6081c62d812703e5081e02b8b9f055e05160a28c6083e7316402b8b9f00ca315c07b82b718ca0acc62983db03e2313c22780cf00d20ef41bb8417100e0d6c1888c4d18921d0472083c5096612f45e08c6083e3010412a80810d821cac0f9412780ea015c5cf801904aa313c62b81fb100e0c4c09341a3a00a2f6a095c1bf1891049e1798fc881ef03dc62d80650572015c5cf80151ffa313c0208255054a1b2439d8e7d04820f8482640f7840e0054232904c80cb015c5cf8c5504ae315407b8077002a068c032844f0892319462e82b101360342032cc5718aa04ac631806518ca0cc410a406598aa01940938c530542015c5cf806918ea02447228e550fe60c0c07b8019002a0c245e68c488347049c62981f50542015c5cf8c5501ee019403480cf088e118c2328c6118ca070c04886e30dc21d1c39886151e9a187413882da824f015c5cf81a318ae092c6278c5501ee01dc0958c6300d2005436c8285024e13f4231845d08ca18741b28c5918c231746328c4d07e2024c1548fcc8347315407b807700ca005411b86d90346111c231845d08ca313c6308c5d18ca07c404982a903861ee211bcc5718aa03dc03b806500ae2e7c034801518a602441508e3d1caa383411b882301a2111c23186e1055b070c630423798a6024402b8b9f00d20ac46328c1321a1068e62a80f700ee04ac6318057173e005436c828509fa117430e8c5918ba05ce02183f111dd03de07b8c5b00ca005411b8c5d02e6314c04c86d91d5e31440398c4900ae2e7c0df82a70d7505ce62d806500ae2e7c11b8c5d02e60ab4628417384c608dc07b8015034605cc30242ad854231d435d423798b6112c02b8b9f07ce03dc032812b18c601a400c801501363abc6288237055a0fd4629821518ae319460990dd1c8239541e487d709660c0c18485a087eb005483386d8855b03dc00a809b1d5e314462d8065055a319415880d100e63124885844b00ae2e7c0348c5718260c241f5d0dd1caa1fca156c44b00ae2e7c1f3806500d20aa4263824b189e315c1b28c4d036a0a146298daf21ba39047624285855a441a11bcc5b0256318c317869900ae2e7c2258065086a346c62c4127855a41c207bcc5b07d6111c03283f518a2049c632846708c203dc6308c5d1c82024c5e9412780ae2e7c15484c70496313c62b828518a6304c09386bb046d131e02b8ba3173d) (ReplayFast.packedGroup 6 0x21c4238860f1951263e193898785d20c72328c651092312442478038929f172c4d6494b86620db24a2c44b089e11246bf48e58aee23942b347d396421f4c594493fa08e201a493c807208e040c02a807103f60904060839f007124762f38fb091df15e40e48572854316042d04267928a2e0a0fac1f50542099a476c11f19bd23a60df81bb036a3242097c6531cd9007620590eb006e007409748db87de43e244ec0991741217e25b871c804f11240138e2690a306dc0e08c9a8bd700542f58d70909f113c6d44845819602e40e38f331c391ace07180450d65209607d86e91df9069641281a4904f375438e4825a0be060a3accbbb0eb2234a111c5e50446327c82141918882064421e420d84da0832411c50f02b5203640183ab0be51ffe32a8607183d1fae0e6817e8cff181c33f47c78f8e1f0a3f2c0d91d911f7632e85cb0cf1088e111859c8fb709ac30047d98ce61f62111cf77044616923ecc1f309c11f5e031859b1d4d1f3e760834d06aa245a3e3c77b1a1d1ee665b8c9d0b1a32ca3d5c7ab069a432a3d5cafb0a7624fa153c2a70546345a3d2c64909c11dd62e785db157e0d0c4a7411381e60602082c105022600e23b5c1b121a91d963048ce08ebf06c45974747885641ea132c1bb04c9093e1278ff284ab0cbc12a474588963c523a0c28719451ce61448df2848b026c12247378a963972398c53d218d020601e80808e5b12d446d472b8a7e3dd2156c1990559060e0e581828e4b01c46fa46438cae190a391c5471d8d1c7e2a08b388bab175460c42038a56080a38ec1b92121068e121824106060a5c35a40578516015a0cfc1cd01d6067c0d1471b8e360f8c4c8471ba0fe0fb41fc8c2e8e2f151c1d5843c8e2b1a9461d44d78d46135a37ac5cd0de91c4e2ec866d078615ec11885b48c73179431c47119d7e02ca37bc69f184d1bd633683c310a11b9e33186e38c1e1e9460145238a7205b429146e19fb619e236fcdc708791aee3298be28d5b15ec3354683869218243dd467f868e1eea0d6c6a7035918be3048cac8c2f0c9c6ae81111bf5095e16182568c2b195432b8b308bf3160408085f787563e5a2d0c6030bfa0ad430d454d9b6e18e2294c06121a513f61948f3489bf0d344fb44d786660be4324868689170ba424544d193ce0d544fc44c7821a05a225fc20f1cc9129e6e58f34891b0d344fc447f889611b221ac0490732417405043f5865e0fae283900887c3073c2b243659dbe180a1adc44b1a990c560d981d486270eac2d243118622241c19f890486230d141a08926861f0d241a18a06861b01dc5244309806600dc61683ba85fb115c25a83c5217e13c2178c7e511850b360ea8e131dd90b2e07286e6856f1a9419881eb21150ace7bb8ed8855f03ac0be42ad81d607140be416182c23e9c17f42a98922123c6d3428594a62992139c603086e0a4a00ac0150e2a09cc2ea85c9170909ce38a8b890b161c547314269806e09bc15a830684b7162409342598066008411342578ba6182430786df1195095628c86710d11094e35382d30c71093630c8f1284973f7c17f42478d2e111211ccfb7181108de174832702220bf211ac3271e6908ce17484be845f34ec19d8ce2845b0d1c19f892c842b14ec4a542078136117c7f54203839a36820f9c6470c9e0c720f4cecf0bfd06b6169836e82c30e9c1dc84a71f9d056e1d490a08293183443341458dd203f209acf3f06e504ae1a28c40824f10bc30140f1843e046c17f40ef92d614ec5ac40df97f62d6203fc697087901ee22681c30f31019616d8f7905ad015e06b8e4b0a9e39bc7bc82da80331a5c0d640158e222f0c3898b448023186c2308602800f001c33f8007053a0062003c01500ae2e7c008800700f611fc6284007800e315402b8b9f049e31440038c5500ae2e7c0328bd0800f004405880151892001c05e80bb016a015c5cf844f18ca01ec62890a50bf2318c31684e280f7112c62d8057173e11340a2406583f6001c00ec0bb0481004600a8c49000e02f402b8b9f00d206fc0088c5500ca314418490a504a63cdc631801d189d01960088019849a3152008c01900ae2e7c0088255049e01fc62781fb18a1004602b8b9f002a31240df8011214a3142008c01900ae2e7c0088041189e07ec00380bb048d004600a8c49037e015c5cf80691c5e006400a8c49000e02ec04880030022314c0328c4f03fa01fc03d86c11c5640845c68c5080ff001c05d8057173e093c1238c5080f7015c03d8b9e80cb006400a8c4900ae2e7c12a806518a20c244044065a21200660328c5100fe037c62c80190122314c101809318ba001c05b8c01189e003c1818015189206fc02b8b9f01de03c462a40f78ade08e2078c1211c32423a06fc07f001e000c1818015189206fc02b8b9f07e2400c03e407f802a31240df80070176015c5cf80690f321b04077807f18aa31640ad82551ffa313a03fc015189206fc02b8b9f00d2001c3cc86c1017a02dc05a801901de315406f8c57061a0c4c0788c4f0082095472c8bdb18b60fec03f40f183f63f22077c05709be2e7a032c303002a31240df8007017a015c5cf8069214a3cdc129824f189e318c62a801d803a1e6435a86c1000a3fdc03e8c5907ce3cb462d401d802a312402b8b9f0122003c629812109fa374c62c86c71fed005600a8131003a)) (q (ReplayFast.packedGroup 6 0x6c7ef487980363f3a177c01b05dd217600d8c2c909b006c82146d980361b62424c01b1fd9211e00d8de4907b006c6e1456180361582418c01b1b4d034600d80d08073006c01c481b80363662408c60b0c0e287a298c0f50a611fee086893a8f4b412456141ab81562d240d5842118f9085629b82148dcf2afc2e78ac08d7f02ac149467b8a6e3012332c20f09f918de2eb85bd1369186e00d8491196200e22d7c01b1dbd052613181488a47010c84b44d989b20f6203ac01b022e3fea014c0dd17b1006e03a801b066600a2039c5bb1a3d00a600d80730051145e110903289ff1aa47e040b78d2e0dca038c64f0f49006e03888b10052006c038807503d6228c27f80b68a1f1a6c694401b80e201d400d850f10362132287c07506aa143a062c0c505fd01c603880288a030d0c291407180e213fe198807480e3145403840738a2e01c603a807300e207ac0b344eb8a7a225a20dc6970c6d0c7e22583c4818b193c2574075818a0c9c03a42dd8cc204ba063c0ab0529031683a807580ea0d4441e40b7918203e400d807300e2059c08684e70a061fec453853b17921afc24c40778a761f8a03ac879112a0c7c44f865d108e0b742f688991022171c06380b705be031403b807500e2287411088310c120b0c6a18d190b5e1b8218fc2dd018e211c05b82df1022225444c80c5063e179c424888f046241bc107820a85bb211c06280c7016e01d4038881105be11ea0a6c57b197903262a28b8e818b00a442e8879018a220c27f8500818b21e428a80c510ba187406480c700ee01cc0a688950c1e186c6c284bd19890536062885d029a227c32d867b0f821f7c46c414d8c3a21e406480c700ee01d40398513112a186c28086630c1e220c6c28cc51a6e12f42d686e71b21031642e861d0192031c03b807309ce140444180c5113e233444a861b096a12dc16e40c590ba139c280888310f201dc03884eb10fe03142dc85cf08360ebc44740c590ba139c280888309d621fc06286650cf21f043ef88e50aa622140a6903e91cb217446ccc031129031642e84e70a02220c06480c50aa2159c466889f09d621fc08a903e919b217427385011106187443c80c9018e225430d88cd0b8e2042466c60f0cca01dc03986e71b1612e466346e78bce223c37188108a0321e47eb8551119a227c28085b90bce204444a86e7111d2336607889490bb2264423cbcf00511f661a0834312251f2e3ec88471bde0bb432787cb022a3e4c198854b095e018c01c8a211e8916fe2df885d170e17645a1485d8b9a170459f45bf937227642df89dc8fb3211c6f782ed0c9e1f2c08a8f93043e1f62423c115066237ec42947ed80c63d12104c5fd0c060ad4104450f9bde193c08a850f05c11fa63f687e91879143e08a8f9300c60cc46fd88471bde1924176864f0f96217401c801b0a1d217608a8def0c9e1cda287c0390e4a01cc42e850f02c91f6639b80388f970bac6f747618766152c46646b580a60222302c09717d909960c4826489f708dc04444158a360cbe2768d7084cf31bc0c78cfc84ab04241a88af0834702f41e941939aea1a6c6bb401d80aa007404480bb1ff9055e6be83dd1b0505466c083e51b19007600e82971ff900768038415003a09540a881c1127e26c40a583db03f6064c40382411d9e0c0c0658267089a055c25e801282af11340e0806b034633b44768cd50c4602440ab4267821a3ed2009c4fb00261f2a0d1c08f1915054640381a3082a007449f81511362052c12a811d124e01540fd900704823b3c06080cb019e07cc3ec8d7306060544133832f01d6380c2958d05023e3622197c11d11d20cbc302844b1ad5181603586b51c8a039c3798ced11b23332197c091011e336a133c151023a2d9c1818071071e251401c80e101d623a447286b50aca099a0d1c60d082a007449f81511362052c12a811d07b607ec0c98807200e090406580cf0fb2068c081810d0c6e05ec35288e90aca099c035884f0c09099e048808f19ad068e12a811d100e068c338832e834726c449f8151100e095408e8415003a07ec12087d903e6033c06580c1200e064c0a5892707b6015413387610aea159c295811d11d2401c035844f132223b404780e7034523b666e88ed199126464278091011e334a3b0c06b0aca06fc302884f012234e2302cd531ab2047c67c426782a204745b3814b06da0c0c30683db00e20e3c082803901c203ac47488e50242159437c82670ec22b4431189911ab1105649f81511362095408e892703f6201c8038ecf16ce0bd45f784151f961812524cd0b0ae926c60a9893e88b311641e449919a9e235c6a9494f8caa195c5ad4635868e1f3a310c44908d639cc051433b82ea379a133c33b0972099c25b8d530c46362219dc06b0c4212f46778d8f06763562310cce91b0a354419dc08f109d0956524899103f618d40c98807200e09047678255019624fc0a58151174e3ed465c836d0c42329c64a894f06762ac43078ab28c430db44d88621195526c64d88c96929f326c1af8cae8c431884592894f1651297e03784591c85261e04a809b087d18d64c881fb1d9e400431a432f865e261a524c80713cf04e48234991900e411c0fd8241052e3b3c8038193003a0f6c0a5813902a232d464b899113630d7c6554991889601bc0da81d70e0e1c3c3cc87770122) (ReplayFast.packedGroup 6 0x26d419f88d88aef07442bb47fb83ca1fea500c355140121e6144843e876f193417682eb0b460e941db803887732d4c29b8b68818b288406283b910f1259e5b4853912cd1c5e28a83ab0e2e36e47e58719082d121e29b893c8763088480c906d05f20e841d8887e890b0ecc2ea8485090e0b82111d01904452a5e2f9885c94fb0e9443f485d929e20c442e4a7b8be616924dac9b51421245643f82f88053031c01486be92072ecc0f08f7c91830d1c19f89148ec70d1c1a289028bab3e1c22188c10ec5042633a81088b7f17542df46e38cc61b8a184c02f0611254629e8f5e90bb253c42e47478a821d1a4a7c58312a11cde329894e890b121439b41ed80d207b2427c06b204d06ee14f884e82df06ec0b746e38ba61b8a184c023061129e60db8f2a88d315042344a7788963e12159d0190565043e087811694eb358c1ee8d6894e7245c1a489e294cb29341a1891685ef083c17b8c670b29293e29c812e9237246c29d8537123d246e53f85391235287e1a18349140926264c483511351286e5aa853b12d1280e0b480e902cd27de19881ac8447088c11089d502060bfa4f2c1e705aa43b24eecb6116a5276e5fc8b6a93ab193417582ed133721347cb490f9336243c1a18a0293370d241a0893091e7266c47b834511e5273e4e7890f068a250a4e7c347069228524dac3411559045e17c8301022e21fa4c8c991150126ce088887e8cf719ec5a94487890e20c24d8cd8707ca0fbc617499b86920d1c4b84999866222124cbc53d1589264629d892082f312440bc8f66908f1a9c1b7837103ba211a0aac14f02aa0dc24adc0e916cd25461d2859c928b029422047d18fa217742e58b248953206c25447e387221f8a48cc4910a5912b610e8225103612b23e8c7d1135923062c188c08fa3170c4d545bd8fa217742e58b7e846f08dc3b085bd075624623e8c9d10b86273a3b0c7610cea1f444db85cb16811d862f085db0b92276a257c105095d08de5e785bd046e1d820f4d00703d108de40a85b9064e08dc112821d128a16741d08884846f0c9c2dc859f046e25124a6c3af19110cae195812d0631251640a8b670252223a49fc95b12a51d8619388150b7a24641d283b705de352433a87610a36251449f8129106124fe40a82ef128a24fc0818830928b20542dc859f10ba1914094831c927f05943f281629253087430b49198b7a16e42ce86450c9a205448c888f02523a2248cc5bd0b7208942d2471f8e3e15923b0c8150b7233dc1d987610b3a23062c281048eeb0c9c0b245bd923216f43ba85cb163e0d3457245bd8b7a175c4cc834d13550c4618888c106860d244fa4927806e0094113491993aa244e19586a7035a23b61928c09188e228e1b88ecb0c6f04dc18c45d58baa18dc2ea88a3136514fe241853f08d123a605c8d4a91cb0eb4054843e91b30d144ff44a7894e0bea258c13d06390ed61c08c808747152c1da84ab09520e8c08243b58a96121440d8105076a12c2299c565039a14ca460c34706211f4e29b8ad28b9f173c46087d2830303ac0c048cd88ce0ac40684823822a208a460c5d70b9e216e1a6899a90230e7c21e47238d5207ac39147a58a7614dc4af477593521b9e1a689968cf714ec4b3466185d2411c193856105f118561a3909e856f29f4084c62b0f9619ec084862b056e0d5427386610f490ade33d835502121854315867b0dce3dec3e18abf156e14ec3ba89f7056e2af23bac34918811b9e1aa89288cf704243158a770d4e3672330c1eb0af31a942a385788c2b04247ca862a8a432cd42a98b3284c702ac80642158d563692084c1090f9618aa0c6c6a9205504260c681090c560d540898a76831b042455e81130c5504d60f187fa82271aa46f6410994fa00540898135042a098c1aa862b026a044c084818c84c72afc56086070d75063610a85210cc20d5455f885b1581044e09a81130dce1dd41a18950822704d4315811311d20d0c76d894c822704d41318355026a098c33086770f861dec3158ab712522aec68780f9031a0cc417d81130bea338a131ca4f0686246209ac015026a29f20d5c60d04c617fa09ac8c10c5606ac19881348a4329ec53c88cd11b106ae30a88e50cc219dc0d58355156e2b0433d8aba83571f0c3c7877b16622cdc29b84791a1e07e429080f9072206ac40848e58c2a29ec53c88cd180904d627381e3021a3dcc0b481631dc6060c09a48c194fa18ac73387c311822394084835511d33b6c82441099db60422472c8e506aa153c7b68abc8357153c0d548e58f1e1dec349869114e6293c53a8f9d068211e4687854f0722279407c81aa91832afc1aa8a78842b0854460894891b3181c29048cd94e614dc53a48119022286c59e48c18a7614e4596462b99a218aa458c6552039229e193889e9147172c59d489f822a37ea44ece8f05f6087c10c864f0e6e221244cc0bb1b691fb606b82de85e70bcc3f646e78dce2b0a00dc01b1139181600d86048ca3006c32844918036124219dc01b06751f2e00d87ca820b006c08242238036088a30bc01b0c2d153600d854c86cb006c1b2424b8036092a154c01b05510ace00d82b2840f006c103430980360c220b0c01b02c1093600d824c912b006c600488f80363dda102c01b0409221600d8d5c9107006c74241e180360782087c01b021d122e00d848a90ff))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc363018b2f0bf90c0628884ab0d2e1a1a16ac0bb01590a5643f826905290b4632a8c1a856f10cc29f42958c9a015443f41eb8e8e1504808803882a33f9c271410184de004205bc433132d01fe31b836c80ab10b4301402f8c12182c5c44019866200bc02a8ba503c60544086801880ab00bc02a832f005e0c04835814b14f6224a02ac02f00aa01fc77187e506d901fe5d28301052a014c6d94055805e1c6403f805513621f2c34b8b35088901fe596802f805e2e9c03f402f805e04d403f402f80fe0cc401780b7056e04042f181ea856f00bc6f5885300fe0cc405b810f006a2a5a05bc07f19fe02dc429807f066200bc0f1810d1ee610540af83730032132c34b805b034e21fc272842b0a8502de05b8f9500fd02de03f80b719fd07ae3379038816f02dc17a82f30c9216a419885ef20722d6a05bd04b00ff00bc6f5807f1a9200ba03fc33100fe1a9c05b836e82c31f641878934816f07ac19888531b26058418082fb1c9602da0b0c07f05a61a9c0f587cb18e6058402f8d93087e2cec1ff416180fe0b4c63981eb1b26214c19882f9016f0c3421f407f83d61f2c19882d110a6364c03f830105f61934186843f0be6167439c860280ff17cc1988161100e11ec02f8d9310a601fc1c08e93043a221203fc331087e02dc110807f04a502de05b843082c317cc6c9885306620be4326830d0b3a0adc05bc161087a053c05b42d183d60cc442982d106020bec725830d1b2610fa168c7cb03d6214c6c982d11c96017c21f83811d260f4c1108c9285a3364c19882f90c9a0c3421f87410c0507ae19881eb0d4e0dbc42981eb0d4e0cc401782d105aa1384725837109b6081c2a6843f0b57166c2f844e1805e0c0417c864f0c9213841b841eb90a617cc19885ab05f60bb442e81ea8b57214c2f9863d03d717cc19881ea8b53324c49383d289c3053c09b84e089b716a417d864f0c92136a2d4c137029e1372186cb1f0619145e7cc82210c9a167a1ffc3811dce0f4c3188c9282c305841fb83fe898f364c3818f8282c30ffc1f683f9186503160b080c4886304244dc44158662078c26343ff968a0fbc4a5402f8f9600ba1f3cd971d3a219a1c1c3e7180d094e7258e5a83d72b4415b41e790fe1e5a0eec55d070501b603685ab0b5a35aa036cd230b5234b2017c02f00da1a9c0a8c331167d01b6017833103ba2cb457c8331174a0d744d887e500aa3b8c00e8ec90d2e1aa405a88e90a3613b403680151e42087444280350702186c1c181510aa6176c5f3406d9b1a31e46ad8d351a0606dc226808d053601b470f41dd805e2be42f941559aca0f746b0402f82aa0cc41ff802f181207ac5a1825316ca2112017c15507fe2cf40818111066210c40f381dd035a1054126802f218a089a218ce5f02a910565b0809910ba127a1ffc33102aa0ffc6048e651f260bb4175811110a6221420a81e703ba093418344158d4e2ec41b9862d20d22d821ffc18d06621a9c72f81e703ba430c59c805f02060dbc19882d30c5a2d8404c81fd093e1b6444284311f050636198818d1cca3e4c26b864d05d6053c5a78bb10c5a41a42ff418d86621a9c72f81e703ba0ffc0a786870c8a40d40c643ff988e37c4429864d031b09342ff8fe707fd05560c6833102aa145c40180151db6105228bc18d112a05560c68f9302aa135a1f3c3e71a45004600885fe831b0cc40c643838a4235ba0c6cb371692063486181dd1672017c0818a030a2e087479083831e0a3e0c597c2b504dd280e0c68b3716920054598418d86622d9c59b8b4914062e1c0c684ed171a00545974b8796ce280c59b8b87171b431442e4b879fce05a402f8a03170e089c2c4908100222d825c3cfe700be086416784e396c2138c00885871b9d2d9e59b8b4916cb3b6c28d4b618bfe180404d85ae96b71fa415b4b49866641dc6de4b378be62d2459b83330d460dba59bcfe701ba2cdc78f88670bdd2d3e19986a306e52d267d485f2968b35f41fd8c3096870ccc867903886c301841dd41eb86620be459e864d0b3e19241b085bf03d52cf619886a705f619241b08b3c9683205442e85be967f26c45964b399bf62ce259ecdfb1db60dc428d81dd16712cee2cd8b3484ef341c63582771a2d06fe0df801295f30cc457c4895912a17d259ccf2502c92cde11085ee966b395c1dd494b87e23112197cee30fca252a0f5c1eb029e0cba44ac33111292116422836c966719d42f94b3183d6146c2768b2f866235c2596c30100a6052c0448a7b81b6252a44ac2f905d60c0479a811114f60e944298884908b059c42287fc870722541c1821d07752be63518af913631f948094007807e00f400347e993621fa258fc06100c60c0257cc4d702a60c02578caf107f60fbc6104af198560fc46b14ad19ff230ac1f38d688f2f041417d47798f2e1de2561c53b0a6e259225fc2e3097d154e5b2855316d92afe84c90851a2518f6081885c82ab1a8c0aa458f8cae1ef43d083950b1e18f46124abb969e14e44ab4ab7987219e2558c9390a722be23d2c7a5169614e44aa4a7d8e8e0bba539d0190496040c54b4a6394c60d345284a65924214e45464a2184964064110906d05f2044453e48c1918229923b1c76314e512162218115090926d65d28c068497088417f824b0c9a3a52125c22120320bfc125864d17e5121e29d848691b3) (ReplayFast.packedGroup 6 0x1f2370c93f12d51b66037809308a23912319c29b0492320a272c23709c909be0fe826f1fce1864319433f8c0e0cfa35fc42f1ef9168623b82588357168454d41058c120d2408281ab0e69168676d898c85433c141508fe4820b0d242ad405b875620d42c085f70b423c1405e8105087e016c3fa469d8426262a0adc50902b519be33e869d078107a633786888023401c00881e886430064190899e8d5b1a7c2f7467d88923ab223fc3dd08fd128e3778757097a115c2518216847b420411e463b80d201bc6114637822a20a231ac8eb11e117566fd805f043a175424542c5858a0b0452242c592f60b144eb4631935e0d344ce462d84423cd2222c4451bf517562c181338ce60bbc09980388b0b161410d85a28193151c28480c911de0d942b345cf8a8210bc56245898b02426a2acc6090b8e183c2ac455b8c1215667d18cfa83f707ec0f4454d835a3b2a291ce69063114361268630891326f429b89c4888b19c434f8687027a263a214cdf7071f146400c43738d3e17a43424365817a10a40c842df86e610b41c742b78c0e0ada0f1c1e31c1504b609681df02cd09ae7c0909b024e3c2c47481cd0035096632a8e0e83cb2d1c57d41a9873e05de02a842d10f105761448364820f041c4814109821201dc7c4847d15dd042603b81090ff606a2084c077035204240f2902d0aea382c0bb854f0b16043414a81a71a62073412c8e02821306a428a8bc30b1619d42fa81090a1a40b4281807703ca05747058295166a34c20aec9371b8e05720bbc42f0ab2168432585af02ee3c2a0d4c47d00ee19d410a40c7885a00e2014c0ab0a9e00a435f80c7127606a4135826d01d60b7c8149053088911f603b84798b160b76086833103c63dcc705893b1e890416214893680ef19d42c584790a46173c23c86750a4601dc35586990a6a11f4082863505ba181c2a6410580ee11e433a85230d561a6429a810508fb148c23c88c10c7501de03b8351020b11e4291865b0cf21f243d1898108fa0d542ea8ab280ef11e429180770cb619e43e1810508f2230429187cf069a1222082c65514ce29bc52689170c0e30fa03bcd9d0cea3d2c148864b0b123e042b68de3020a01da291cbcf08f22bba244ca5d14aa181c32d8a4e840b10bc2a090110912156c7048f81039a11040528205049a1f6a23cc4791db6385225fce6513663e4a24bc74b1c4d11e625f8497068611e473387c90f463b6c4ca8ae10a46175456f44979db624841aa892e88f33b6c25f8e670f921e8c23c8beb0c1a18b41a189950a46125c56f462d8cb618b42bd903d0b6511e625f86a71e323de476d8e670c6e0d244f5867d08f2289233ece671db60ffc25f8637069218f61a189fc8c6f1f0c3ce890d11fa232c4b444bf9db6006425f863714ca0d5486446378c6e26441aa90ca8c6f10bc24184f907521cac78581cd0e3d12fe25f8edb0c6d18ee35d8607153118de35d8607153215361aa8ae089a328c429c890c897f3b6c73387c31ef214d462084bf05a6153225fce670f860ffc7bc854b13d61e7425f897509a2289a25fc63708f3153415c84791cce1f2439487c30cb6195451e89790af608c439084bf04b918de1aa89fc8c5b24941aa89308c3708dc35d46038f8e19f22eac60f092d148e490834314ad125e2e086ac817f008405f42f58d4a125a02ac58700a90bce034852280e7181c039417985ea0bca05fc0bf02f1155e08a889c8543033c15044e589ca04ba268c8cb09a114f650089ec8a630a7c752415d8fd2057453a44978a7a155a11ec2df1a161fc20f0c1e1123104ce099831c802308f40084291885e426c2a085a108ce0334298420d814e40641db80a705f220d41d283270b020bfc80c83e7041a1742053c291021a43140534475930a0d544c94291846a0a421b8d09f11ed0a46148801907560cc48354291906a0eac1c885d50522180c531837109de305453043719cce298c3e087df0f861dec0fc8371092e11d47c58ed68c07175441a839107560a44187860309de18aa301c30f1cce1f043ef87c30ef607e41b8835506a2125c55584751f150a462dc880284e709b413940c1816a030416f82908bfb4314418883483eb39240fa45d18206044401c45a98c12164e161827e8b1f08c456b454d86621d0a2a1c243100e42b20f3c80d106903c607882f90432079a29fc21d09b7223c4cd441585861b821ffc5411ef10bb62dc8f20856f17442c74209856e251c1a18ab483b7105426d40a785fe153c32786490c9a0bb414a8209014e10bc0ed42d18b720b4219fcde90f750ade1a3833f12690a9602082a484d309342ff411b8b5e09a401c410b8216046c01c8e3f07fd041680f8f9f056e0412288ccc10415139631d82d089c72e143048a4289c32aec29d853712c512ae255853b0a72288a26dcb7b0c1228ea255c9090a6e242a254cb6d0a6e2d5a243c4870c12182c5904487942e181c50944338caa42d220dc41b08790a161a6892a80ef0e443e7830f050a01dc4c6402f805e292c3038a4688633fa431844158c16181c51f43ff823612a21fbcf6f0ff90f962c3826984d20152142c28506aa294c55443cb8af6164a0abc15707ee0fb41f18d7a82af055c1f783e51af10dce1c483cb0b410dc63e7853b061d0dbe5618b510a722562197c487156102de01a80b6861f2a9c1a6835114a1)) (q (ReplayFast.packedGroup 6 0x212468c80d3180e029469380ef20fa39fc36086cb04ea1d2c3bb8d170e5e34b42fd90fd1a49020605a80bd001a02ec06e8cf1109234640698c07014a349c077907d1cfe1b2c138827904ea1ddc6838d170e5e018c24f8d2d0b3617ec04084491a4903760698c07007a0034077807d0d861b2c367877701de02e445980a108d631fc22483ee81a7003407780b901a603646358cf101ba348415d8185031e062463f8ccf08f20abc24bcd250a3a112424b83c08577034c63580dd1a42036467880ef20a21b4c36b870d0eee11ac05881d481bb0374691800d070210142cc40dd8896036467880d318d60294693800d01de29dc3b8876f1c821d9c36788b318fe037400483c5054b12e40b9c139194103760698c6b01b233c44598c7f017202840b98185031214741578cce814b12a405280dd1a4631ac603844b0d6d05ce05c88b301422eec28740a581ba348c07780d301ae301c68c81731a42017415d82a500fa427401f8d2b18fe103425280a516750aee06e8d23089603bc36086cb0eee0aec23646238966132c1ad8ca08577037406a81731a4233c406b8d191a46112c03780ef0c4e34ac20682ba877310dc69242bb86be437c1b6887a82e7035467880d71a32034c6038d23089601bc077804300fa1b0436586c50e961ddc0b986231a5a06d486e90fd1a2e17ec6924173889603bc23840dd801a2e4469080dd1a5605cc63580d301ae0354603847b1a3233c47ae862720ca1b220b9c0bd001a037469584c901de05cc68c80db180e1fc414c8d2d1f9634948898e3a8533113c3f24173801a2e4469080dd1a56132415c862712821024603847b02e607967e58d2481bb13242038940810303bc695910f01010036694844d01de0034691829918d61fd467880d901ba301c68c803d03ca349431286210576415a0f2c0d9180e037468c81e5089a03bc235876f0d9e0ee43d64807826e32823fac08d00de113407787f514f2389a3fac7f5180e036c14e8d1883cb34b40f28d1901b6301c06e806f01de201c30987e10fe31dc407787f0900f301c678808d01de29e4360907c83cb023403780ef053e188c71c8fcd0ee233c436280d903c90a660068d231a520a6469280d519e2035c68c806f1a5203bc14e8026854b301c50e82a51a0d0a6622680ef08d6035467880d3180e03bc35980d71a320a6468b829f049f17ec696400d9a52093c00647f5889a1ade0778f0101de41f2127c44d01de1adc3b886c5053a346406b80db03ca31aa040c24f01011ade077846a801b34a4226800d18d6034c06b80d51a32021c6038cf101de1ace03487710eda1b1453c800300f9021e07784711c7218747ac8d2c801b34a422680ef011a0034650806b038238a2006c08d1a5211340068cf101b2301c03480868c4b301c034808d089a021e0778806801b0234694844d0c4a12cc359874b14f2003404384231a49021e0348c07010e371a359c0ef1c4d189669481b7011a11340778e2903a203bc0348c07010e229445584cf0ae903be05e83db01de349c1f683e31a423b4c691450f98fe0fbe23c8d2481df02f435980ef1a560fec1f78c071a42036c06980d91eca2e4468c8c6b19e2133c6948627036e3284035829d089a023435b40ef8d660f6c05e850f028234840778d9301a603646928c6b19e2189436687818e9643f2287cd2d0f02143a34dc69b1a59143e2878d2c8f03113c35983db172242bc6908d2507e2024c603815901b6034c0a38cf11a3231ac6508625053e01ac0d98e308d6712a41c146938db606cc33dc14719411896459815318fd12a60698c6b01b233c40a9814718fe1acc6504489893e345a23cc1850312333c0758780882b39fc1dcc2750bf6345a0f3c13d1941079683e8c0681df301c1c183f11e5a348206fc76d0e0e075c16386248097037c1aa80df0096079206fc67b14ae0d3433d804b14d1029e21782a08097012c7ca83b9014e03bc13880df0cea10bc15081e687730b7402540df81be0ee420a832506aa2a6a20ac0a707720ffc5c187f50a6a40444e980ef04e2012c12b8b7d07ca043a1dcc5351f7d037e29a8fbf15c5029e07782710a6a10546048fbf01be11f405383b8882b12240258535082a3efc06f85dd0bae12a42fc83b8882b083c24480ef00961a3c34984790772403c06f8e670cb61f0c399880d0d4e12a420a862f829218ba406c5350d3111e623c804a81df03bc025813513fe19ec1aa89ea8237046c0fe825a8fa712447e8803881df03bc508867b13d60d2c4ff467b974e012a077c67b01dd1eae3388f108cf71afc02541e586a22ab2077c1e5069a1f4c563404b8a6a012c7bc87aa8097012c414867a8097286c347880d01de25747cd804a905325742c08290901b14d47df87aa8d0b19c41948685207637e2334c4e90cd1201e03d8e268ffb179c00c45cf8906173a3fdc7f5164e0d3457447f59db62e023f8c6c520f91e2625a83df0e5a1d743c484f28fd3393c050414d8cba053460e47e58c3e11b237ec7090dfa1c2c37980e70e3a05c425987db8a3a15722f5c4ed0a3617aa3ecc3811e411c660c48c6e83d3141c0f44301822a1c6418047cf8c1233ea3e3c335113d1e5e110820c8e83006457a834d15811cae00c8af28e3f1c7c1a68ab88e43083c11a471f80322bb238cc64f1be10b161628b2113520b0c5094007800e) (ReplayFast.packedGroup 6 0xf6c09c8c0708d604960db87710ee61acc362870d20fa020c84a81d718d60af46838e4b1a31011e0208d27001a0f6c0238d29089a053c6788125194204e48918c06824b06dc22684b708d61dc442786f306ae04920a7c0471a5211340208d27026e328425b814f0382333c156851d0aaa052c3c9911d180d053e0238d290082349c09b8ca110be374c3638ff70103052c6034047808e33c40a58080810f3d8438e40818082011c67881371942301c7fb86c10dde1d2c0408ccf0e3a12cc0fb40478722010400680471942073c09c841708c613542b24047801a0f6c0a78047199e03ac0e68bb7092e05f2023c00d010e301c0208d2707b6067c259871d008e1be469187770f16102c23984f31a5618742de419f8082349c00683db033e1dc453b846b1a4611240f2419f829e067c0208d270ed631ac8418087180e003472086f311ae38b4691840b1a560e441a5835f1a32392c68385a50b1a2b720cfc00d010e301c0208d2707b61c2c3878e410de61ddc46b846b08e6348c2278449081634b46928d2b0712189c68c8245039a333c38e84b32205053e0d9818503aa1c24367905118d6067437e8cce810f047402081d1009f01e40b34041801a0f6c2738505029e054c09e8cf1180e32840208d230802101c6908d2b1fee1b04364874b0e7602946948087199e013c68c847b051902967fb86cb0eee1134756408788c6080c0e68d25014a157a027cff70d861d3c36086ef102a010c69181b300d22e5404780e70e3a38b4336808714f21e6422784491a5a349432f8389060a067c35781ef0072017c0278d06833f0dec1be8ea0810f3fdc36086ef1c5a010c001834f054e1f9c0c2818918d60a1c63d4041829e33c409e8ca10366054c6038069001a14141ed844b06b612f46948087081a067c667808f035e1b44722829d1a3201047918c6a8083054c6038069029e33c409e8ca103660034282835b097a34a4043840d033e333c047844b07b606bc722829701ce34ac1c884bb098214642738115172a015c04186c10eae1bbc71681e71a0e01041dc804b06fe421c0f685a705ce190c35c8e53137d079e0868e4a80af015c25041af9a560ef46038e410d8a41f403e808318d6002423d84a10f6a01b41588056833f34ac603800d07b6080c0e68d25033e1b1483e808318d611ec250819d1c95067e40a80030ee21b6414b80d108ce0a646964087827a32840a78cf102a6301c1ad84bd1a52112c1de800d0a0a2e54690841900863fdc1bb8d1b0b721b0436186c50dde021c667819f040610f2043c35b097613040d98069011e039c71686af05ce15fc86887b6808f209c3a2401589461c1c18a400d83ce06bc09e8ca1001a141c38f80471a4212cc00a837707e100560d784b302a6301c0238d21008601f4360874b002a348c6e38d25010e1484229836a810f348c71b8d28802b06bc0a98c07008e3484021807d0d821d2c00684a31a5221bc28e85411776404469282030856333c2e8808f01ce07bc179400d835e011c69081150a36053c0a98cf1180e010c00a861d03ce01f43658777001a1f846944015808e34840d7811502a6301c021814f19e204f4650851b0966079c03e86c10dde1efc00b80870029079e0d7804707de348200ac5f5002a34aa0d7c115035e349c2768019046609520d7c0471a42000c0d781e70d6a07de2ae851d180e3fdc360874b0782349422f8f551ede15920f3c6751a4e011c69084b307da15a46038fd91fed06be33a80031a5206bc0f386b5180d079e69384b3008e348402183f31fb201f20d7c6751a4e011c69087891a46371c692837908a606bc603804307e601f429086c10a3a1d2c21241af808e348409c8ca1096e0fb438f4047800601842638d2303ce011c69381f71a5212d40d741f7808e04540f38d2709da131c69183e30e3e0a9425c8ca1026e073c67883f70aca19c422f8467115e1a1c6928d2d0d3e0dfc3a0860f0c2606d452f4047822a079c0a78cf1027a32840a98c070a36131c691838306b612f4694804706c20e141c3826b10dd011e691844b0a3607dc3a0851f0b36341c84a86c10d861d2c36786251a4a10dc1018c6b008e333a312c37f0845147e69586270c3e34644998d2c83ef178c0fb41e78a3e054c603851f0966131c691862519e20d6c0f34625829e147e25984c71a46349c28f8c0708960fa453b87711c821b1471a451f80c2000c04441af8e3e0fa40d744c780c2045474983098702131a059c0e9194206e41c083d31b26111c23183d51a4a34a4259851f0e3a1be43ca855480cb1b1c034854f011e000c6838309211e050468c8d2d00ca113c14b80b28c47224c0b34621896612dc1e884631a5115a600186b48a1f04e460344a9826e33c21f8cd2306f2371c69243ef87e20aee0a98c06835f022460340ef829633c206fc2710c4103762b480a081af050c65040d5889e113469688831a51034e892870e814b14741e040878b164232040c2ad0a3a14ac1e08d24801b13243118d228007003463580811a42000c22483b88007003463580a51a4e034c60380d519e2035c68c80ef010e01f40418003016301a40da90df01bd021e0068c6b01aa33c406b8d190d8e1c340d7408181a6301c0068c6b01aa33c406b8d191fee1b1c365870d0eee021c05890f6801b020469080b5017a003405d80dd19e2))) (q (q (ReplayFast.packedGroup 6 0xf42a481a70083159c28e852b17aa349201ec57519e2348469383ed000231fc24a8169007a25242058d2b1bb623e44ac85d71e42255201ec00118fe061c6678547116e10f2000c003007a010402c8d2100c2348c0008ca101d204e460380d5224631ac2268449012a31ec6948d25026e13541c4866107ed0006081811d014a333c0dc8081009e301c0298cf100c2348c02c8d21008200f400080030112102c69580e118d601240c48f0e81c3014c044840b1bb631ec159857913bd013e020804e8103000404080b19a5215c46ce4081814a333c0208d2710be374c363808100b23fdc69040a580b234840588d2901c2052c0528c0681c302c40208575000102c604b806b00c2348c02c8d21007a000c23181cd176e0abc0688d250a3a0a5c04980b119e206cc2248dc881630164690814b0cde301a030c0411a4e016469083df0896448c2358c070ee204e472088d71941016602c8d230082349c22583e301621dc43b686c500c2349421b8c6b20fa301c09c814b194233c425c81b302cd02c602c8d23008229dc69340618082349c1f1803d1c821b1446984b9054a3284603813720fa33c40588c6a80b301640308c06810720546954059810631ac02c80d58082349c1fc907d0d961ddc363870d007a11ac226844f089234a46968d25176e026c20a8ccf1a321dac06a8cf08107010469384371a4a11240308c0707f2020c3b8876f0d8a1d9c03e8009084501860308003080a022202cc3810082349c00180e101d203ac6508ccf00d6023c0dc805918d6015c31081230df21ddc04180b39126301a041c0411a4e0fe40234057886e349422483db080a100c6038d2b008e1dc43b686c50f32020c14b80571de101660748ca101d6333c0dc808f00d600b41c080411a4e000c02c83db080a100c6038d2b20fa03bc36081890dde33c442f871d1a5212cc0e484630cbe034469682971e3501660748ca101d6333c0dc80e10082349c31081230de6374c38586c70ed633c40a58c0707f241f2020c0010166016402085472199016600085470166016428484f7094a1b7a02cc0010a8e054c60380591a42448c22690a71a51016602c80b30702100418483ba816700040a98c071a4601041c1844b2246348423587710d8a06bc84a8d070a8e166c7d285f080831454000403d8082348401e8c6b034233c40ce8ccf036200040c281d50e1e1ddc38380b31a4e3cec1f6810d88d6113c69685fb1e2e345a059c0411a4200f463581a119e2067466781b1030a075438586c51fee0aea020c03d18d60684678819d199e06c40c281d50e1e1ddc02080b30706011a059c0411a46112c01e8c6b034233c40c281531a4e0f8c086404180060104032cd33180d010601e8c6b034233c40ce8ccf036206140ea870f0eee0104023c437029d01061c0803d18d60684678819d199e06c40c281d50e1a016404a83db07f60fe46958d27094a1f5c059826300ca00e201ec185008234840238c07007a333c04b80d307b60e0c1fc83811a4e043c294403d807a02740008549182d00f602380411a4206140cc8ccf007a201a073cc0707f20e0c2678d26807b039c0dc8c0700d202340778d2b007a1bbc0b88123089611242598d231a4a100c6e3403d980e00f478e417183721bbc37d87991c5a0d4c7e940ef807a0fec77d404781de00040208d210006054c693818503a215d40238d2307c6112c086c17303660c5425c81670e0d011e2028eff0c4501060208d2702a606147948c068083010465080470a1e333c1f9907d0d8e1c343b584a8808f06646788049030a0284369870d036a0752020c049030a010425984b9096e348c6948047033233c47868314808f333c07381b908c601240c280a10d9a1b4c37d870d02e20c5428e8e8d19e1010602481851faa06146e9870d0e3a0c54667819919e1005638382bd03ad003614b80d08003005469480471a420034001810d026e3284000844f089611246968d231a4a100c202809b040e34ac06a8d1908f6189c30c89d080030054694810d0082349c00084b30972348c2318f548003043400a8d29001a0f6c0cf8d23000206e466780eb03320ab45db851d0eb234920cfc0151a5207240238d21001a000c20184631a56205406882971fc23d1c66740018082349c00683db0002059c360819f00fa301a0cfc14b021b011c69080411a4e00341ed8cf1021a101420881391a4634ac65084b90896047c0d9829702ce1c1c3b6908310ea385c1ae861d0f6234620b3c7570dde0f1400b8122821b33c400a8d29008e34840208d27001a0f6c603810d016231ac83e80d302ce1b2c0e7877708f2053e7c78d24816310dc6928093089211ac3b886c5010642546838e4b01623462069c03d1df5005600683db089a053c0c2801519e2034c4614015900e053c0c2844d0082349c0238d21001a0f6c0e084b7002a301c0cf86ef03da048c678800505e100560a78185008e348400683db080a348c00a80ee829f11340208d27008e3484006814f19e204dc65081ed0102067e25b83db033e079c69184031a5507b625b81c10dde1e4442f8555199e147415641e7889a1b043b68783010611c42ee84f2833f070400084a31001053e02080471a4200340a78d27194212dc0e8855107b6059c20284111a46137469584a313861e0c279876d0bba1f820a7c44d001a) (ReplayFast.packedGroup 6 0x34694852b039a01940c2817e80cb349c0438c6b001a34a429584371a42000463f8495009a019465087eb033632346784065801a34a42958182801b021c6358d27000231fc05880df033633c40db81d50e161bcc46f8ca103960034007c4371a4100360db81d50e1e1ddc38586e90e0e026c210800118fe000c1f68eed0fc2002c0078065001a29e206fc0b1010e31ac05980511a4e15440008c7f086e10e469090a1092a254c2ba8f8d0ae61a8438a813f127225644ab88f919420b1c2ee80e71a3234ac5d58d228163021c63580b300a2349c226809b000231fc0c284371a42013424a83ed08d61dc472086f30ea21e1c39688df07320e7427a8d2319420dd403b845d09b20bbc18d4087800231fc0438cf1013b063c0224087800231fc0438ccf03160112043c09d016634a42958c071a4e021c69183e908be01140c288b71ba202c46504087813a02cc6948c071a4e00040438ccf008a061445b8164810f000463f818b0596067c0438d20813b037c07d845d013a349c0008c7f008a062c66781c5027e32840868d290a5636e42b1410d889a12dc0b940fb800634ca06fcd271a460f8c06f40e791be375439640df9a46000463f80450316333c09f8ca10162039c06f8d2881cf14ac22f8dd0816302c406fc44b0946389a06ec463000231fc6e383db0ace020c0e681c90e0e1c3c6678cf10eee061c08640b39a4e000463f8c07007e0fe422680e080cb1d5c692845d08c2348c69684b50c1e1162022c00118fe019406e80fb01ca333c04b80b300c6011460380df1a32039c695847b07f6189c1df88ff136e09c47a283a1021d039e06f8d19008a301c06e80b300c6000463f80fb01c632842cd80e70faa09c413a848881cf0f6c1c180e71d45037e022800118fe03ec0718ca101ba01940b7827101be0f6c1c180e70702324c1e840df808a067c603404581ba02cc031800118fe03ec0718ca101ca333c0e58065008a000c7728d2b01120f6c0c4861f0c4e34b468c82450562349406f82da8313037400180b300c602242028d23081e062469340b380ca02740018d07016609c413b82791d723462059c00118fe011405980fb01c6328409f8cf1036a3d4a059c065016605be603800118fe03ec0718ca101ca333c04e87d507f2349c0a181a51ead02ce138809d000602cc75c827682d304fc67840fb800203ec63f414582de028207dc045104903760008c7f008a34847949051180e1b4437480fb07da037207dcd2120a21b443748f29180e000463f8045002e037669380fb000231fc071867a802f414436886e9092a3bb400b843480cb000463f804502d2349c0328d2107da125482884350da2005c0a240658c3a000463f8045033a0374043800300ca067e0008c7f008a3bea06ec1691a4e18740008c7f008a348c1f1844b01b90626225800118fe01141f180dc82d3000463f804502d20624259815919e2051c6508ef9209d06260b4861d000231fc02281891a4610246e3819d9a4a112405086d70eee11ba0ccc15919e1062630e800118fe011422581891a420f7406e418982d2000c207889282d3000463f8045180e05a477d41718802371a0b4cc071e5234841ed8383172234a473d86d10de63a8c069c00118fe12cc26790c1194102ce6038d071a322874754407b8966026c001808d01660f6c200840f081a348c603863b1a5641f422586c10eae0f24036818908c232842658d2901a633c403d8ecc816712cc0008c7f0166021c85784cf1a5232840e090250de2374c36786c720fa301c0ac8170816702cc0b48c06816702cc069819919e1034e0008c7f031e034a0ccc4b31a46062406b407b852e01ea0c4cf491ba6000485b8c7e82d310dc63580b31a46112c259800118fe05a46938189027e33c44598e7314ed06262598d230002000c65084dd02c6081c14b81be82d3000463f8159028e33c465088b30366059c36640b38966348c0008c7f07c60e0c693843702b231ac67881471166328436886f3209d021e1ed8003010e05a4059408787b6000c69481891126021a0c4c3db1b8e12cc22e8003086e31ac22681731942224c0734173811a000463f800301c607043ad9025052e1bc430286cf02e322cc6784087980e0f6c6e384b3000231fc01f8ccf086e039c6358ca10316021c050416987b642bc1fc8d268247038c0c780451dde413a07fc0e3042d029625a84bd0cf6349a01ec003007a34cc01e8381014a03be1e884631a52320434d40e19e0201f2052cc07000231fc01f83db0806100403e8d2b0d821b1c36586ef0e1a1ddc05280d5088e3baa06ac815000611c470b861f1a3208fc69640a59a4e000463f80831a5215d446f81c71941020e0008c7f039e07240e68ca119e2333c0c3831481030564603403d807a34840418081180d020e2048dc71e75020602c8d250a2a371a02ccff71d2e19f2020c46307f900f60008c7f1a420134693849507da00f465080e300b233c42ba81b308c60b340c38ccf039a010202cc1df000231fc01e8ca101c63484693805900c3301c7fb86c31c2203fa02cc0610816020c02c4061807a32846908d2707da000463f84951b8e2cac25b8d290ad610f202cc40b1bb634ac0018f2113be1a94286403d807a04fc027cd21180e3fdc36587770cfa079201ecd211a4e0fb40008c7f092a01342ba8463039e)) (q (ReplayFast.packedGroup 6 0x114635405180d21c02027c00d1a52074402082ab036a001c6928093000231fc0278c0700d200fc380404f80a23484155800d1a520744000803d1a4601bc0038d250126013c851403d880a00f2028c2ab036a003469380071a4a024c0008c7f092a0144603806500d6002c6508bc718d6019c036c0071a4a0de40008c7f009a0e643a687530e961bac21280fd0a3a06140c38c0d199d01960038d250126003469381b505560144603800118fe01940338c6b217a1b6a033c3db174901960068d27000e349404981b505560de40008c7f092a013472287510731014603483f31c0a3fc2027c777008d0106693800107b60fb41f18d211a4600f677f8162801b34a4006803d008201141c18ba518d501060008c7f1a520104603803f00fa1b2c3bb86c10df61bbc0038d25001a348c228806f0126011463580511942038c0d981210f32013c0e68ccf06a63b82028cd29008a31ac0068d23000231fc0208c07007e01f436086cb0eee073c0da804f812a001c692845106fe1d5c1e3806f0126000c3cc829701a2119c696861108d90106020803d0006224a022c001013a31fa020c0071a4a0034691845106fe01046908051008a1dbc361804f078e01bc0498ff71c76301c349861d052e18447d58d2c80a3001c79d404f800e34940068d2308a236b2022c767000e34943ed84248083003469180071a4a00040228c7e807b003469180071a4a000463f83db0082145401e80458966132c4698081194101061ed80071a4a0034691837f08a201bc0008c7f0006103c2068c071a5600fc03e81af0d821bfc3ab86ef078e01b40da90dd1a2e006c0e681cf199e328407281871dc21f9c1a58120807b34840038d25001a00f42098c071fee1b043a587db078100f669080071a4a0f6c6918d2b007a333c0e6804108fe1dc43b78e410ece019c1e0806d0a3a34ba020c8150006189c30f8d19119a34b201ec0071a4a000463f804d08a2061c0228c6b008200f4683858d0ed101060c380e5009a39e201ec0071a4a000c23f88db0532187468c8d2d05620a2c16d400d83a2001c6928b911a420034204801380b2301a006c00109922e4423183d107160034888803c801b132423183d1004a0032007c5330ab90036000800301120f840af4007800231fc0278cf1000e02746354007809e33c40098d29036e013c67880131a52113403d8439001a01040c281d706ba001c007876d08de187428185071db9001e0278cf1002634a422680071a4600340288dc708d610240928c068027001c691804f19e200340008c7f215e132400983db0812333c603875f0a3a0372020c04f19e201ec0ea4013899207340204007809e33c40008c7f000e34840098ccf011e03940d8818700ca0aac12782a680cb112c037804d0e21004e0328087000e34841ee844b009e33c421c800d0136000c0e680d1052e1a642b682030966132c65081b3002501960038d2107ba112c0278cf11a5201ec0db81d508d606143b881251c8201946034087800e34841ee844b009e33c40008c7f08be109c694807b036e07542358185030e1db466784a3181a3282040cdd5209d01ee0038d21001a1c2c38386c5001e3fdc603807b1a4610246e3407b800e348438586c51fee301c7208d2900cb02943a24051800e34841ed83dd1b8e348a027c04f00a23f2c6914051801a035c225800d009e01840038d2100a2301c7fb86c10dde1b140348003042e34a42b78203040e333c14b808f03723912030c00118fe038c06b405182b20032027c0071a42003400786c11fee0202007c4b3000e348400687570dde1d1469184c901a634a2003c00d000231fc21b8c6b00f605c46918045031e062c6788ccf02b2301c1c180070d82050c65084a301ee34a2006c08718d6003c030818500a20034667804f1a5206f40008c7f01ca349c77686e50dde237c65082cd02d10186032808718d601440278d29001a333c693800118fe10dc8508d2107da125403084f109ea12cc25b8675007a3284370813f030e33c2030c00118fe03943c287831c221bbc77688df030e0182032c08718d6013c6948d27000231fc69184b5086e34843a290b91159014602780b31a51013e0008c7f010e31ac69384371a4201446038ff70d861d3c4568d2302ca13540274051810e31ac21b8d211a4e000463f80511a4622b43a8877114ed01860b48ca080a3021c6358051015202ac0008c7f1a4e10dc6908495009a0fb4850800d199e03941c480611a0e019477689490dda102c3aa8d2b0b1a0e72032cd211a4e0fb4047800118fe061c678813f194201ac0dc806508162eac3818d19037634b2032c00118fe341c6938d21092a428469585a50b1a2b240b68de3169501860438c6b00a202ac0008c7f1a4e10dc6908495214210e40068ccf0006392c34c8ddd1a3234ac3138061030e33c410381c90ae23d4444c81ad0b7a2d72030cd19010e31ac695862700a202ac0008c7f1a4e10dc69084952142000c032895719e22ef40d68899040d01460008c7f1a4e021c63584371a42125402683ed001a333c072800300a202b40c28eed0dda1d541ce858b1e8a00040438c6b086e34840018c7f001a333c0728051015a06146938eed009a0fb424a86ed0eaa0e641ba809b022d01460008c7f1a4e01440304065800231fc693800d199e03940d882cc801b) (ReplayFast.packedGroup 6 0x6446c80470ab5033605583351441032655e85df1329027e1078235013d02ce2e6899481631214055c09f15ba02ac5718adf174e0c9c4ca8abd0bb2399c3e1879d10d6232c4ff90470cc2155c07c8747001641243018ad2815700645778671014a2af456e800b00960ca400c8aad174e24bc1a380ab159a13a422282b715c102ae19483f50d5a07a2052c3350601027e00c900b155902761ed801915dd021e30785c3190d020e1a68b28810342043f6407d866a35a203dd0630b3d01b6671871919f901a603480c30acd01a6685883c80cf160c2d1406599c633f469d8d4704ca31ba030c6551b9a1a54458820f0efa127202ec5091f5a032202cc2310001015e3388ce480a3197455b85b2807b1a7c8044027888a19c431680270bde1a22013cdfb05d219c4258400b8016009c01e404f858e174c3038fdd0e4e330412e403d950240bc01e800b008b0ccc020c543000100fe3fe8b428017002c5a98b5900260422005cb5900161e5c5124013802600fc57d401380262b1c1a1895305d233fa009c01316ae002c51282d30d4e1a6419287428027002c5128b590026181c3cb8b52802708dc022400b8096004c5ab860900162b1c1a080410016009e01f842915f5002e028800b137a004c5ab85c716a9002e0098b570c12012c00587bb007e2bec00c8a810ca619545ac8b5307ce179c8178b96801726f401f8afb00322a040098b5704e21f143cf902316b20ccc5aa902f0a86310c2f3800a802700fc57d804b137a013c5a9860b0426004c5ac847d00a21392009c03f15f60ccc00c83730ce2004c0138a808007006460483250472000c29f405186822b1a027c03f15f60064026c5810bed011e0a48734808b012c35d40418c362d6201fc34d158d00f657d8351150100b61ae8b55116a22e45ab86070c1e16ec01e802d16b230d46078c87029a070c14d8249059100f612b89bc805b00b41078c0906662a042a1902f000100b63518b5500e6082c196902f1501009e81785e900160d4457d400b866e0ccc00540138d3e17a4858400d8c161f0c3e487cd0f3a1ccc394874920620a0c1308e770086065477d40078662000e01a802d00662212000c00d180e000c1ed800118fe00fc03e86cb0eee001c0a7400b80060034603800b000e349420080591a41000e0038d250006348400680128007002c1c08003096603ba001c003001a301c0038d250016009c0a08d2d08aa000463f803f007a349c1fc80e0807b003460380071a4a01a400580931722133c6948ca101a6070437990d08007002c01381411a5a0e040068c07000633c40038d2507a21c7c23183f91a52349c0308143194207041558c98804f34ac0008c7f001a301c01f800b000633c40038d2508920fec03e86cb0eee009c65081c701a9009e0068c071a560fec0008c7f007e01f436086ef0016047481281c11a522e440b2400d801603ec0068d27000e34940008c7f1a4201341bc83ed092a0e643c0874c801b000c0cc400b9a460034693800b000633c409f8c0707d2001c6928451000231fc01f80e0801b000c67881430017348c0018cf11942002c00684b902b2349a006c00b1942001c6928d23001a234c0018cf102b20f8c693400d800231fc3ae8dd3216d002e6038383000231fc01f80071a4a348c1bf8451013e01f2001c04518d6011c00180691369000e00580071a4a114c0db8093000231fc00180271c8a38843798185030e333c0068d23007a0e0c650804120e500360228c6b009e348421d80071a4a002c22981b70aa2024c0008c7f1eae3284071875b11be12cc6938f65019a03d2001c04f1a42011c0288ca1000600f4773800c807b348c02b838307c600f202bc0071a4a0dfc3628e41000231fc18f804115ee301a001c04518d6013c690805d012a002c0db8551000e34940008c7f00061c2c3b881d503ae36ec0c28187057e02b421d8ccf1a320a1c14580ed181a0784830852c80a30a5c00581b70006014468c80650c3a0aac69680570de61c2c70d81d680af000463f80e3009e34840238057001501960008c7f01c6002c0038d2508a606dc23787710ee61bcc3868121069e075a028c00118fe038c0278d21008e002c0038d2508a606dc04985311a5a014423787710de6015e827821709660ed46914051800231fc071804f1a42002c0db8627057e34ac0eb81410e16348c3798216809f011c0228c6b000e349402c89b4808f002c0038d2508a6000463f83db008e348c0278d21009a0de402c846b180e1dc420487511116349a027c0471a460114635800b036e001c6928093080a301c0348056808f0f6c0228c6b0016001c692837f00a234840278d27096a0c7c720804680a3001c692837f0016114c02c846b180e1dc40208e41063d013e1ed804518d6103c20681af008f1dc40234041814a002a01ec1471a4d00361558d2c8017001c6928449001a34a40e88041009e34b40da8d29000e3494049800118fe000c0058c07007e01f402886c7054e1c34041801a8017013c696800d1a52074400080030016019415380670035002e0068d271a5207440008c7f00d6002c0378ca11a4600f4690849500d9019e0e7816280cb34a40278d2d08ce06d40038d250126000463f80030f321c1c0228c6b012a01940c38ccf039a034415890f71a3101960da80071a4a024c710404f809e)))) (q (q (q (ReplayFast.packedGroup 6 0x207206fc14f0066037c33c85c310e1037e32d814e808f02cc23e403380521f0c3ce87050f1e03b4075803307fe053c0238c0908fa04ca023c14f1ef2011c436847d04720c9462380df0005011e0a7804708fa0d5442a40df811e02442a48181035a127c6694033829e022c047809311ce11f400c82e91812311c01988d11ed6149c45e88dd119214242a2867301bd00ce0a788e708fa302411c808b020e00cc10c811a820f053c473847d188e03e46048239011e0234113812f0d221a3c0cb8107100903ae3e1817302ea21cc0a78237003208e43cb8c09188e08740754175829e1f0c0b982370f1e1cfc399808f01260234048801904721e5c6048c47041e0874075884306820cf414086410d1e149405388d081d7022c35384db0bca03ac1378cd882e7053c3cb873f0e6605cc4398bcf000505ce0a78019041a083c0b98355105905ce047808d01220d0419e827b05ca0ae442b80f18d4e18e2076c02901da053c23e8133029e1e5c0a7847d01e2210410687c30f1e023c049817310763dac41b8f190d5220fa0b9c58102d3162409382b51fc903c63e18733011a02443048169041e03c20b4c14f08fa0834099c85506aa21b2076c0290f861e740768607025f053c11b8c09041e3f1c43840ed8c3a1f0c3c78733029e022c0478093025e0c943cb8c09041e04cc2ea80ed1072149c217883a82670234048860901e303c41408341101504be399808d0122302440f820f0b52302417483250472022c4208219025e231c19d8587026504be3c7808f0126149c467811311a903c604680910b2500a60a7808d012205cc44d8169005220cc3048813058602cc3e1873304fe083c10981748053053c0b4823702e6226c04580290ff221641a182e90f2e224432d80b30c0e04bc3e185350a7214ec446879d110e22044a885cf090603c417b90448053053c0b9889b0f2e22443038029041e30d4438402982e600a20bfc20d029d05d6106889082e72f3c4464171869a20ba0b7c7f70a72218a0a7c17102de053c415888c82e305bc1a6882b000505be43b814f069a22820b4c85906aa212a0b2c08d0126033c233846310e231c41208c6c82c70d34001415f869a218a0a7cedb11c205361c7802c820f302411c8c470432041a0a4c98f027a37ea0a1c3271a8d05062fc82148277405480d40ef8212229c0774125846e0422077c0ef022f0d0400140ef81de0422085c2e918120c947658dfc81df08dc02580c78c161aea04dc0ef1ced01ce2d68d6480b3026c063402d86661a8c345818d1246045c26b820f02161a8c01680730d1600642f38df70a860162090c39f05bd016602c89cc822f135c107810b0d4600b4039868b0032179c6fb8923152900b626b802d0d461a2c00c89230bce2dea016c7cb021615ec32a858b041e1a8c3439035022e1a2c2dc86590c9237dc17d80cd12462a640168003046211dc17282590f6e076c30683070ac1045e08586a3201237dc544854300b20332086c7a71a39042e76d810b0d461a1c32380191c02002a085c6a3201237dc0858a8706aa2b3a085c6a30d1600642f4810b1db62dfa085c6a30d1600642f3810b1db62de2085c6070d461a2c2dc84d7041e1a1c23b865720123b6c08585950722378c80789db16d625a428080028217124c02586570f420ce43de40fd86421d041618d0c81f7088417c40f7998635c409d8c8e81eb17bc34640ef868a182c39983671fb903b6150820c801f10bc0078f8081cf191c7d040e18baa0be206fc48103fe042a066c0cd13a103760da8ebc81af151c1b240d5918a09a205bc48f016d034e29b8f38817f00cc05f40d1844a14fa066cedb10b626b2064cba7021102ae60780ab010d02ce11b8e6681630ca422240ab8386113414e8e28813b1264005407d8cf21f0c3e487330d7a1ea40a4876480bb0ecc2a5881b095d00361d484f91032142402e8247090631ec3d98a48800726540068aad013a2b8c0018add08fa175c6048e67041e1f0c3ce8bf7001a2ab404e8ae300062b74489847c808f311c19286a70a9a148a001c0ab013a2b8c11b8e670f8a1f0c02389ff00fa194c0068aad10d62e9c3e5892f0016012c0018683143e427a055cadf013a2b8c4ca8a57041a08740068aad0462090c04fc331000102760068aad15be0ccc4ca842914ae01e62a18058808f011c3cb822115c6179c189400da01626541ae804700f22b8c11b8e670f861f343998749001a2b741068797041e27fc46c82c11cee01f435d8283009606544a6892e80fb011c304804d15c100365d3892f068e265403c8ae3046e399c11a820f064e0ba402383db10d600344ff8dfb0ac203e408a858702ea002c0258d55159900363e182c1001a310203cc07909fa083c56e8047065219c41b98ae105d2144456f4079932a011c194867106e62b84163835d0762179c16c8adf0b8e351a023c995008e2b8c0589049157a2b7c2e4865d0cee1f043bf87c90f461ca43e1877b013e012c005886510d201f4566851b09320f0c3348de1098a0e4c1cb80e30382027403c825f04c20a6c115844d1c4501e652b811d01f201e43ba409d878608c437a825d0b6a0a7c22d857f1c4501f655e8d490139011e56f8abd016602ac02385e30d3e2af437b8acd08620f0c03e404795c203344ff8609132a0b0c064809f0162002c32b804b0156) (ReplayFast.packedGroup 6 0x945d380311596083439580ef09be2822018c01d00be00940028103022a146c27681dd0be208740f54027804a001431685f0804b009c012867105d2129c18d4025803a0064012882110f9009603780191f720b6400e80fd05d20be40028671003a0ba4112821d0b2e19446cd855d0a423512002c2e9064e0be4018802500ae2e9c193801d06420ba400c8d491e820014019821f04420bec45385eb020603042d7866103f611ec05b823c80670b6407e8d46806300746a4871f004a015c19388a7006200146b884ed0d4a04b421884eb1ad201a425a8d7480630c9c17482fb0206009402b8b40804b00941938148804b009419382e905f60c9c09e8318804b00743388645174e0c9c17480192002401c7fe80bb01960bec7da80d506421d047a08d47045e0b1c552401d864e00c40128abf1e6a00c4012801d006e00cc6fd815302ae018e5e785f2806f0ba43d5403380663cd400e823311d20ba4018802505f604e40a981151b460552018c23500620c9c01b811d004a0ba403189e7208e03e408a813d1e1219c42f885bf00d500c601b832705d23b5401b8131064e047401282e900ca0e9c71f8671062e000417d823501f204f42d5806b046e00c43fd84ed00e501ae6b48c2b07d203da032c019006e0c9c31682e905f608d449481370b36025c04c8095102a41e40324037864e0c644c78671004a0ba417c85ab003a2b42018c237010a1fea012c025006204c4751403187021fbc4c7402580da0e3401282e9006200dc1c4833b07ae02f40198fe91e7a19c400c832715e201ac2f880fb20aa106a036c32700d902162e285cd179e0332036c06d034600ca036caf100da021417485f107aa0f4c06180e0810b1fbc174869f1bf20f54267831c80db2bc403685ef07aa0f4c061806f8baa13f2036c5f315e101ae33885f280570ecc015405380a6245410c888480a7087c7f740498e261de45fa403b885a016a015c6a10a16039c7dd4021814a04547d940078042001a011cd0919ce283a00fc5190059005e1188015866a0102004c331008100165d28c6f002e02d405c80bd01b603646a38015010a007c09c800504e209e481b8d1103fa127c3ec85d0800b00a467e8cb7036601ac6378005030a01b41578d930a3a35b422480090e121dbc36d9083057e36ea004c7670d9e109400480a2800b06cc7a98315000a01243858d630de6302c0f8401f802e036467e80db1a8e02ec5d28c6f190a007c1338bbf0da61c3406e40159ad2005c22580d919fa036c6a380bb174a008c6b883e3064200ac09c8cb70972047c0d98167002900ae67e8d4718de321400f8267177e1b4c36b870d0eee076416388748047005c06c8cfd01b6351c05d8ba5028e32dc0d9801f06be023200fcd4718de09c413c90371fca344200bc029174a31bc0448ec91126014c6888d63190a007c6ba80171ad2115c03786d10e16008c6b8814702b232dc4288cfd04ce038c25e802b177e074c3ad8d4704e20d7414b82d680470ddc24a83df05f9005e00f8d750112014c0108893174a008c00b8d63190a35c424a8c6f007604fc65b88df0de21d9c7088bcb19c607140be8d930a3a35b41bc8453084900ee6428c6f19fa06dc24d40238112014c6428025174a31bc0a38159196e33f4011808f07a1008e2598122802f0224012801707a5007e04480531d9200845d280231ee6007a011cc8518de0614133818b039205ec671401f8112009400f85991ad1007e04488931ac600ec0108ba518de0ddc00f8ce3039a05f45db851d1ada11443f48424803f2e9463780890046007c4498d6300a632140488cfd007603940498d71028e051465b4093892a2f1a048c1591ae20e8c5c54017830a023c00b8d6880df3904379872d1ae2051c07f8cb6802f00a44498d6306ee01bc0448053190a3b24688803b174a31bc82883dd0da20c8400b87511ae20e6c0a387b90422038c358408f88ca118c0c9408d974a054c6378fe309863212045cb79139a08c454a4047888604541d784ad018900ce76484fa8053053c01987c30166011c40483510051011e0a780330f8603b2019c0930e0a053c04580470f2e00cc057880b0bae023410c821f1036045410780330f3a0b841c883cb10e102360a79045011a0bfc1748108811b00a4047808d01f204643fb85cf068e05bc0cb4047808e1ccc014814f011a0244106820f015e20bc4be880a815f0d3401440938052024c1a688608127037c3c7808f01263dac07580f3015e057c01440af80520d740a78675011610bc10c821f1bda12447858f81039a1afc3a38f57015e1aac10288e90aca09340b287390c0102be7c0842f015e024c0488f4b0e6215b42b883d91b821ce46a08ca51a7a047c67a40f38126023c3c78f6b0052057c045842f0d7e041c093826d01e6193c248811105fd03ce21785411e162b1423480f305fd041e325864d08d20bfa075c0df0f2e053a06fc78f011e024c023858102fe083c0758f6b01be05a441d40df841e1ccc014808d01220d1413d82c101bd03ae3998029011a024441b834504f60b0440b404780661ccc014808d008e410406fc029069a202a023c171005100ce014834d10d900a60148033029e011c06f8033029e21c43ee881e81bf053c01980df01d6033432d86790bc20bb41d5874081d703ac019814f01db1f7443840eb979e)) (q (ReplayFast.packedGroup 6 0x5c3cb89e0803f08341548f8a8037017c1a88982802f042400c84cc802b160403d8803218a253c2178589024e07f424880391f0202fc00d8945061900360068047002a3a42006c019001a007c0238513005a2c543508df9134a005c533401f808e2c4400f800d805601140068025002a17e401b4025802a00944c2802b011d0096012803f007a005401585dd008e299c81187c30f921ccc35e8797041a283c107806506822aaa023c01500dd00fe00a802b010d00f600a803f0079011600a803f8212009201ec015006e00ae012802b007a00fc022899313fa1a043078ad6808b003401585f915b200fe00c8025001a00ac01e803f1cce1f0c75d8581218a08342fc803b03f60034329894d021e012c19280450f4e0d544f48609152101161a08a35010a27a201fc2ed0756006201ec797004900ae16e800c804b2b6c01e8015974e00360068015003e0094006802b14ce269400b8b14805701bc012c025001a00ac01f842901620ca4174867109fa083c3e386850d42012c0228b6d05d2013c28889c8808b2c5c2888b14804b00340158025085201fa012c9c7151e005c5b8400d801a00945b7403d86aa2a4a012c00d004a2c643918014804b00341a68ada8043084c82c4015801a0094034802b007e008419a804509ce011c274803d002a2d7c5d48b68807b27045d489c4802b0cd400e80690bb2012401e8031002a08c4542404980d20e5419a80f500962db43038060808f008400e8046808b008400e8045008f26ec53f80171699011600c801d011a006400e8047008a24f2023c069008e0cd400c803f0a7601741a8805707d62c140248b1480bb006400e8ed680af1a7c15b8b16808f006400e802b006f39c4547402b80564064006804700ae00dc5bb405780ba00740238057019a2dd400b8a9080bb00ac1d88335008e00ac006822316ed011e0158221008e0eac41a40478056088480c83b705f2187419a8a728057003401f805d0056022451c89cb16ee011c1b78b510cae15643fd4089923a00ae00c800d01220224015832f00422c62015c00d01220224015848506dd00ae0488089003a024c01583511235024e1a88a648123006400e808c811f0d444d2408980ba0064006803f0112283c58b8b19004200a432b85591629022600e806f86a23a1a02ec00d00ae0134012c01d003231da006c00d00ba0074012820d0bca435c4a78928804b017405987c3004a00fc037807f0112023c620408993fa0d34507407f81322b52037c05d003a00340128325188e302411c8ecb0d4e094c24f822704020cac4f280d480bb01dc037800d009a003430e8088801b003400e8077012100360068025007e017456c807f06aa2a4203fcad9146e186c3058b73069a083410e8581162e07ec0808325188e420403f405d80ba0034012865b007e39ac303860914660834112821d0b020eac08080bb015a36e4518405d801a009401f80cd12ee182430d8474801b023c006820d043a089401283e5012243142c0805d0756012c011c10105aa36e2006c02512ce1e945b9800d0045023e0128077003a023c077800d013e24aa048c01d0032008c0434025812e009404a86070126151c0518bcf069a0242051c89715b1009604b803f0c360094453892a804b025c01f861b0a6a024c44b8097007e186c04a8093004a229c2704025804a3b6c1a68b14813f3b6c1a6832e812b1e5c56a8095012d02661a68b12812f1e5c04b40938f2e024c04bc07700dd02561a680111625024e0b1801d0f2e00444448661046a0154216839f0e7210fa048c60700222c5a047c4d109560036006815a8047196c034801d0032176c0118a8f14ce08343cb820f00fa27a2011c0690bb6006432d8073041a1e5c1078023134a01f44bb4023803201cc3cb8023041a083c2c080690bb6194c1a8893d141e0414242832e8113006400e8087179e0222046c9a506a22612044ca8d06a22c42043cb1706a22a42022c351123d00fe11680890686264c555803f15b610a4022858f14a900fe0448343007e2b541168aab010e004403b4089845a00fc348893d12be02244b280771812083c61a8960811323ec2148045123e08c44b0403f845a021c3cb822101120d0c49e803f12c90226555803f15b5021e043863d1215021e1a08349125902164bb8231013d004609d8c0904320c946238239035a0214008831900fe03a41678150810b256c2d74073860601dc266406f951e0d5456a406d8caa195c4ec89bf008e0072035c9dd16f901a600e80190c55019631787ce80a3177403e40058032001201bc03700a1018e2dc8faf0ec1014664f82210a2e167c2c185d0800b0014028405f979e058a02bc0570bc62d2202bc0b100a32f3c57740378bca178c01b8797003a263201bc01905a603c2019c1f50fe500c60188b0b069a2b3a018cedb16c500a657f80291602183c1878031160619c4014803715fa1604008803280630c3c05987c90d7a00a458082370062282c3e789a0806300c401bc02916020c3c0128b03006e19941054037861e19c41148033865233ca012c60f0b7615ec3038303016601446078087186a1f2431987a31caa16c4225802480631e5c57e4029979e002a013c029015500960148bd2803b0c9c17482f9003a001476880250be2401c2cb85fe803b08cc002802500c637ec00e8019004e) (ReplayFast.packedGroup 6 0x28aa022c0011481010e0008a18808300045c1403b80022a6a01cc001140d00d60008aea806300044f9402980022a8a013c001128d00960008934804700044d7401f8002262a00dc001137d00260008b5c800b0e940334001800a1e5c0048001174e008c2664005800a007c00480010036009452c8a9f069a3e545354025800a0024000835506a20b74557401b8036001400f80010a79006e00f80250002001465d8ae506aa2a72002c01f001219d4862858100363aec2fc820d054210842a7800507ca018c0538da51cce00343e1878f043a043c03a8369034e05ac7b5800a8037007c0048029004e011410682a10842160403180a71cce00343e1878f061e034c2a88eb3003500a600486750281008e16e8008803f2e9c0044017843a185c01a80d1124d002600f8bcf0011004e6048c470d4e228a004c01f0012006c0268823046e000433a801300060d3458d8d4900d6005a00fc01b001200e480d801b1046002405987c10fbe1f0c00086530052243c011804b0f4e00c400f84e2806300a4004890f0ca602cc3e1801b1046008c02587a72036076c2c0800d0036208c02580b30f861e3c106805b0916108401889db1b29008e00d8edb007616041068043043a0eac0114029a036006c00480291db600ec2c0820d09161c5a01dc2d9001208dc00086750bda0b140a14029a036002405987c10fbe00040148291003e10bc2a0864b0a5a15446078b7a8053002401280291976013c6074029800200a42c08b7a8053406c00d882300120004014842100b62dea014c00d01661f0c3c780010cea004c5bd80d3041a122c2a940098036002401483ab0076001c2fe402980121e5c023802913de0d4450a4029808200243cb8047139e0834107865b003601241a889430fa22c9473386090f86208c84f80288093009453680511541011e004802500920d54023805319760d44559405380121e5c00d820d004a012411885cb0fba083c3e4872904be011c3e0873d0f46196c1ed8351142e0d5c1ac860f181e19ac2db863f08ae0c2c25e86dc8093012401280090f2e006c026805319760b04537405393e20b1c4f14049804a1f743e68749001208341078797003625fc3b180410092014c4f889e3181e0d8c2a8857680a70024106820f004a25fc0208cbb130629ba024c02513d632ec54c4041808e002600084cd001204ec00d800106620104029803301150026000804901162a54004807280933b6c012800100e627b454e8bcf19762a7a002c8230009005e62383ff01f2005a023c04d003501162c085f70009009e4a68004804b000401380451312009c02280470f2e012401289708093196c00d8bcf019a18dc28a820d041e1e5c304804905da399c03e87c3005226ac60785511ee223cc1b840498756006a023c0271cc2011600d8007008a08343cb8225043a431426d884d019a0bb476d89790c121f2c02581170d75011600d80010e462732013c027188e03e43e580b30f861dec6a48edb1386012c04e402780360f6c00080451352203c4d38797179e25c44d580cd0c12009a022c0010dce2e9c00d87971a921c5c106820f0f2e08dc00d8045009a0332022c9790cb600044e6807d134d010e112820c801f0a3c040829280030004084800f130e08d40bb8660801f04246a4801b073e0eb40008043179e208c0848047008a1504217802b20221f4c007404791761982022c04302120e4405987c30ef600340fc8675179e006c41180128087006c00081090073406c11a81a90cc100ce2a3842d1021003e2a08a7d09223c2c135800f1eae19140678251064500ae136825a80431a9c476400180420004353847d0b1623b2000c0390056008423e80b30f861e7411b83030b1619d46048239064a083c765849f175e000401985ed1a7500e6015802108fa311c07c8237174e24443e58a290a7635246aa8a2e805703bc76d80218192015c022807701661f0c3ce8237009200ac010890711ee3e6c81840218056162c039804700be01dc05987c90e521f0c399879d046e182c01c82132062232c16080212082164413e825d008602842be82a30daa08ea01cc34d11e900ae024807701661f343a487c3005600e404d812b0a76134a01cc077009200ac01c853b091900e6015801b01661f1401c834d13f2281417a806113f500ae00d80b30f8619d4014853b00ba27d43ff8a1705ea00ac030c7e31bc5017611b8047018d0126024807701661f0c023805d050a310402fc34d120901761978c41120d01260068077008e162c02e8bcf00910176006853900ee02cc3e187c5025600e41a68bcf1409015e0778003069a2842027cd49009d012624380490051013e516800c809314dc30d404782122e9c18840459046006a01fcae716460cc45be8ae709fe2c8a01ec30300f21fea01cc6550cfd00de10c8e64805b1c6c20b806880572c3c00d89a3005628340168b090b0200b458485f7006232ec586402d824a00b45ef402b80562c345e78b0680571e5c584860702121c84015402d8f3a232c018402b986a00c200dc01d0009005e301800c800b005c00284850035001603485b90bc2176c00280cc8037399c3e087df0f861dec00b90c5003201a400f800d003600a427781f9072200ac5e78a5a8057005c2c08b330b3900961a8896e8037005c106865b041e006c03e834d06a2))) (q (q (ReplayFast.packedGroup 5 0x4d400440018042008c00e80130092002400c89f71812214c17c89d5007e0b8c0038667001e020400085c1009e018c018807b0b41004e00e80490042008c00e8013000200ea009c00913ee004c004801913ee019c00b4007801200640268009003214144fb810b10a6001c7c98e65097e0f3403881371e61001e00489f70216214c16e8075007e006428280070096003c1078927004a193c32481790e4a02042bd82d1083d0096004801913ee0b7417d810b10a601d42828f31029600941e78846804b00fc02580090032003c20e802d007a0202011c33100110086020801d9db6002600e805300d601740048027069a0092004c02100c2002410780288013017403c8009004602040158073011a00fa014c355046a0142011c6570046010c2ac80808043003c30a87af00fe0b1c3cd8080803b2f3c0b18bcf00bd003e007802913ee01cc010801c805300a4037803f0c160112014cbcf001f008400c800f00a50086017806f007e182c01c802906aa00c401c8021069a010a017c02913ee01cc01489f7208e08d408181110432016403b8eb502ba1102014c00f006a00a4017800f008100be037802f00fa00cc330403586aa00d2037c00f00de021401a8edb01050216007804100df01340444005811e0012007c085001e181c01f806f006e0012042c00f0c123b6c022400f801e1824042400f8c0e00fc2c0806f0c3a088400740058442092c00285d0811f16042c2821b04e50236110823480ef151c03b834d00bd01de2a3800280bb2e9c039405b8a6e3042029c05d069a00d2006c52f001900de17580368057195419f401b8b0e048200ac1130019002604680091f7a01cc453800980360234015803f179e0054004402b80ee023429a902d085e014c004805b005602a45f8402b805610bc248852d0aa21b8c040405b8b16014c03b842f011a14d406b811317e2064405d90170e7208d4039405380ee13ac0464009801214ec029401b80b614ec00d4015811e121403b861d0a6a17cc00a408f890a01dc1d58de2811b012c4118019003a017c1a8803a811700740394089803a0064039400f801e092c002826d0ba100f62dc839108650006000803c807f000401f406d800201b2043c0010355020e0008082810b0004454408180021fea03fc0010c6101f6000863480f7000434e40798002082203bc00106dd00be000802e80eb00040b0407380022632037c00111d501ae000897280d3000463440678002238a032c001117d018e0008a8a80c3000455a405f80022c7202ec0011651016e000890080af00044b54053800225b2028c00114e1013e0008a82809300044e940478002) (ReplayFast.packedGroup 3 0x18a415c836d026e3d1c7c881f30015004600480810002171c76d804880070204000860f000500360048005174e33fc0f188530529000e0018001000e001400685c706aa00c402783410cae156a006c0130005002e034800c8007002476d8002800f002476d804a800b001c32b873700ca0012003c009006e0064003842102762394008800b051201544cc400b80120064003842111ca00dc09d800b087d004e1aa801e8023002409d80010c3a12fc00c801b0c9e3992005c39f1331001e0048007002a004404383550005001e00380090032002c39180568017002476d800b00260d0c0014013801e016c0b68002800f)) (q (ReplayFast.packedGroup 2 0xba4338831d0636401c09484fd1da21e340888b6080072bbc415800180060004411808a80071f2c000c009000a000430e8003064a02043078011000e195c0368b9d1736011c7ac8f1f05862e62003c0110002000c00483250102183c33182e9188e00140068075000e003c3d38ccb021a1ebc2a886970d52) (ReplayFast.packedGroup 0 0x1066a00040a680010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28576 : (runProg 6 (evenMask 217) (s28576,get4 s28576 0) p28576).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h8 h28 h31 h40 h48 h63 h64 h76 h84 h90 h93 h94 h102 h104 h115 h117 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28576 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4090,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z847 65),(R Z5229 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1846,Z6799,Z1846,Z1846⟩,(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨⟨(R Z165 u12 12),Z4431,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1101,(R Z5466 u48 48),Z1101,Z1101⟩,⟨(R u121 Z2112 121),Z7100,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3117⟩,⟨⟨(R u76 Z467 76),(R Z4919 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5614,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2274,Z7472,Z2274,Z2274⟩,Z3446⟩,⟨⟨(R Z650 u93 93),(R (R Z5088 u84 84) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1689 65),(R (R Z5845 u48 48) u115 115),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7827,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z4168 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z908 90),Z5256,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1871,(R Z6840 u28 28),Z1871,Z1871⟩,Z2885⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4463,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u7 Z1141 7),(R Z5500 u115 115),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2164,(R Z7217 u28 28),Z2164,Z2164⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z514 u12 12),(R Z4959 u48 48),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1392 u95 95),Z5640,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2316 u61 61),(R Z7589 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3505⟩,⟨⟨Z689,(R Z5117 u84 84),Z689,Z689⟩,⟨Z1741,Z6714,Z1741,Z1741⟩,(R Z2610 u122 122),Z3780⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4231,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z966 u84 84) u115 115),(R Z5296 u48 48),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6872,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z325 71),Z4590,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1193,(R Z5529 u93 93),Z1193,Z1193⟩,⟨Z2209,Z7277,Z2209,Z2209⟩,Z3351⟩,⟨⟨(R u76 Z578 76),Z4985,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u62 Z1509 62),(R Z5699 u115 115),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z7674,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3606⟩,⟨⟨(R u7 Z723 7),(R Z5157 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1770,(R Z6738 u28 28),Z1770,Z1770⟩,Z2670,Z3858⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4383 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z996 u28 28),Z5431,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u71 Z2019 71),Z6898,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3022 57)⟩,⟨⟨Z387,(R Z4667 u48 48),Z387,Z387⟩,⟨(R Z1234 u84 84),(R (R Z5569 u48 48) u93 93),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2239,(R Z7355 u28 28),Z2239,Z2239⟩,Z3388⟩,⟨⟨(R u76 Z594 76),(R Z5031 u115 115),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1620,(R Z5796 u48 48),Z1620,Z1620⟩,⟨(R Z2450 u127 127),(R Z7744 u28 28),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3651⟩,⟨⟨(R u76 Z795 76),(R Z5208 u93 93),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1822,Z6762,Z1822,Z1822⟩,Z2686,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4131 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),Z5235,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1853,Z6810,Z1853,Z1853⟩,(R u62 Z2787 62)⟩,⟨⟨(R Z190 u84 84),Z4440,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1108,Z5478,Z1108,Z1108⟩,⟨(R u121 Z2121 121),Z7152,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z3121 u122 122)⟩,⟨⟨Z473,Z4927,Z473,Z473⟩,⟨(R u31 Z1358 31),Z5619,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2279,Z7494,Z2279,Z2279⟩,Z3470⟩,⟨⟨Z654,(R Z5096 u84 84),Z654,Z654⟩,⟨(R u65 Z1698 65),Z5860,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7831,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4180 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,Z5274,Z917,Z917⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z6845 u28 28),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,(R Z2900 u64 64)⟩,⟨⟨(R u102 Z292 102),Z4482,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1148 7),(R Z5512 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2183 u122 122),Z7237,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u76 Z522 76),(R Z4967 u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u90 Z1424 90),Z5650,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2325,(R Z7594 u28 28),Z2325,Z2325⟩,Z3512⟩,⟨⟨(R Z702 u94 94),(R Z5121 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u102 Z1749 102),Z6718,(R u102 Z1749 102),(R u102 Z1749 102)⟩,Z2619,Z3818⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4318,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z971,(R Z5305 u115 115),Z971,Z971⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6884,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z329 71),Z4611,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1203 u8 8),(R Z5545 u93 93),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨Z2220,Z7296,Z2220,Z2220⟩,Z3357⟩,⟨⟨(R u76 Z582 76),Z4992,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u62 Z1520 62),(R Z5761 u48 48),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2390 126),(R Z7696 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3619⟩,⟨⟨(R u71 Z740 71),(R (R Z5167 u84 84) u115 115),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1790,Z6744,Z1790,Z1790⟩,Z2674,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4395 u48 48) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1049 u53 53),(R Z5436 u48 48),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u40 Z2036 40),Z6939,(R u40 Z2036 40),(R u40 Z2036 40)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z415 65),Z4684,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5579 u93 93) u115 115),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2244,Z7379,Z2244,Z2244⟩,Z3415⟩,⟨⟨(R u76 Z598 76),(R (R Z5037 u48 48) u115 115),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1651,(R Z5817 u48 48),Z1651,Z1651⟩,⟨Z2481,(R Z7752 u28 28),Z2481,Z2481⟩,Z3665⟩,⟨⟨(R u76 Z802 76),Z5214,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1827,Z6777,Z1827,Z1827⟩,Z2709,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4138 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z868,(R Z5240 u48 48),Z868,Z868⟩,⟨Z1860,Z6815,Z1860,Z1860⟩,Z2832⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4447,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5485,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2128 121),Z7173,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4934,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1375,(R Z5625 u48 48),Z1375,Z1375⟩,⟨(R u76 Z2284 76),(R Z7529 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3488⟩,⟨⟨Z664,(R (R Z5105 u84 84) u93 93),Z664,Z664⟩,⟨Z1712,Z6005,Z1712,Z1712⟩,⟨Z2582,Z7851,Z2582,Z2582⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4202,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z926,(R Z5285 u48 48),Z926,Z926⟩,⟨(R u117 Z1909 117),Z6859,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R (R Z2925 u104 104) u118 118)⟩,⟨⟨(R u7 Z315 7),Z4506,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R (R Z5516 u93 93) u115 115),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2188 u122 122),Z7247,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3321⟩,⟨⟨(R u76 Z529 76),(R (R Z4974 u93 93) u115 115),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5666,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R Z2345 u125 125),Z7614,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3524⟩,⟨⟨(R u7 Z707 7),(R (R Z5131 u48 48) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1754,Z6727,Z1754,Z1754⟩,Z2634,Z3828⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4342 u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z977,(R Z5421 u93 93),Z977,Z977⟩,⟨(R u7 Z1990 7),Z6888,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z333 71),Z4639,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1217,(R Z5556 u93 93),Z1217,Z1217⟩,⟨Z2226,Z7325,Z2226,Z2226⟩,Z3375⟩,⟨⟨(R u76 Z586 76),Z4999,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5766,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2401,Z7714,Z2401,Z2401⟩,Z3635⟩,⟨⟨Z758,(R (R Z5175 u48 48) u84 84),Z758,Z758⟩,⟨Z1813,Z6749,Z1813,Z1813⟩,Z2678,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4403 u93 93) u115 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,Z5441,Z1076,Z1076⟩,⟨(R (R u40 (R Z2055 u8 8) 40) u48 48),Z7016,(R (R u40 (R Z2055 u8 8) 40) u48 48),(R (R u40 (R Z2055 u8 8) 40) u48 48)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u65 Z428 65),Z4724,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),(R Z5591 u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z7413 u28 28),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3424⟩,⟨⟨Z621,(R Z5060 u84 84),Z621,Z621⟩,⟨(R (R Z1655 u94 94) u95 95),(R Z5823 u115 115),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨Z2490,(R Z7764 u28 28),Z2490,Z2490⟩,Z3691⟩,⟨⟨(R u1 Z814 1),Z5219,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u40 Z1831 40),(R Z6783 u28 28),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R (R Z2716 u84 84) u115 115),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4154 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u90 Z895 90),Z5245,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1867 u104 104),Z6832,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u117 Z2855 117)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4458,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5491 u48 48),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2159,Z7195,Z2159,Z2159⟩,(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R u90 Z485 90),Z4954,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1388 u95 95),Z5630,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u76 Z2288 76),(R Z7578 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3498⟩,⟨⟨Z679,(R (R (R Z5110 u84 84) u93 93) u115 115),Z679,Z679⟩,⟨(R Z1734 u38 38),(R Z6493 u28 28),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2596,Z3763⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4219,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z942,Z5290,Z942,Z942⟩,⟨(R u102 Z1959 102),Z6865,(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R (R Z2930 u104 104) u118 118)⟩,⟨⟨(R u71 Z320 71),(R Z4563 u48 48),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,(R Z5523 u93 93),Z1182,Z1182⟩,⟨Z2198,(R Z7256 u28 28),Z2198,Z2198⟩,Z3327⟩,⟨⟨(R u76 Z574 76),Z4981,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u31 Z1448 31),(R Z5691 u48 48),(R u31 Z1448 31),(R u31 Z1448 31)⟩,⟨(R u62 Z2358 62),(R Z7649 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3547⟩,⟨⟨(R u7 Z716 7),(R Z5136 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1758,Z6731,Z1758,Z1758⟩,Z2666,Z3835⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4371 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z986,(R Z5425 u93 93),Z986,Z986⟩,⟨(R u7 Z1996 7),Z6893,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3018⟩,⟨⟨(R u71 Z365 71),(R (R Z4655 u48 48) u115 115),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1230 u84 84),(R Z5563 u93 93),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2235,Z7341,Z2235,Z2235⟩,Z3382⟩,⟨⟨(R u76 Z590 76),Z5019,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u63 (R u31 Z1572 31) 63),(R Z5772 u48 48),(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨Z2429,Z7727,Z2429,Z2429⟩,Z3644⟩,⟨⟨(R (R (R Z784 u8 8) u12 12) u48 48),(R Z5181 u84 84),(R (R (R Z784 u8 8) u12 12) u48 48),(R (R (R Z784 u8 8) u12 12) u48 48)⟩,⟨(R Z1817 u115 115),(R Z6754 u28 28),(R Z1817 u115 115),(R Z1817 u115 115)⟩,Z2682,Z3876⟩⟩,⟨⟨⟨Z141,Z4422,Z141,Z141⟩,⟨Z1088,Z5448,Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z7032,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨Z440,(R Z4911 u84 84),Z440,Z440⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5609,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2270,Z7441,Z2270,Z2270⟩,Z3430⟩,⟨⟨Z638,(R (R Z5066 u48 48) u84 84),Z638,Z638⟩,⟨(R u1 Z1666 1),(R (R Z5838 u48 48) u115 115),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2506 u104 104),Z7799,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3707⟩,⟨⟨(R u1 Z827 1),(R Z5225 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u40 Z1836 40),Z6789,(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R u117 Z2758 117),Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4094 u48 48),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R (R Z5230 u93 93) u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1847,Z6802,Z1847,Z1847⟩,(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨⟨(R (R Z166 u8 8) u12 12),Z4434,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1102,Z5471,Z1102,Z1102⟩,⟨(R u121 Z2115 121),(R Z7130 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z3118 u122 122)⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4922,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1341,Z5615,Z1341,Z1341⟩,⟨(R u76 Z2275 76),Z7484,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3447⟩,⟨⟨(R Z651 u93 93),(R Z5089 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1692 65),(R Z5850 u48 48),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),Z7828,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4172 u84 84) u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z909,Z5269,Z909,Z909⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z6841 u28 28),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R u40 Z2888 40)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4474,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5506,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2173,Z7220,Z2173,Z2173⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z515 u12 12),Z4960,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1393 u95 95),Z5641,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2318 u61 61),(R Z7590 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3506⟩,⟨⟨Z693,(R Z5118 u84 84),Z693,Z693⟩,⟨(R u102 Z1743 102),Z6715,(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R (R Z2611 u118 118) u122 122),Z3784⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4243,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z967 u84 84) u115 115),(R Z5298 u115 115),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6878,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u71 Z326 71),(R Z4594 u48 48),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1195,(R Z5530 u93 93),Z1195,Z1195⟩,⟨Z2210,Z7288,Z2210,Z2210⟩,Z3352⟩,⟨⟨(R u76 Z579 76),(R Z4986 u115 115),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u62 Z1510 62),(R Z5700 u115 115),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2384 126),(R Z7690 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3609⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R (R Z5158 u48 48) u84 84),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1773,Z6740,Z1773,Z1773⟩,Z2671,Z3859⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4391 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,Z5433,Z1023,Z1023⟩,⟨(R u71 Z2021 71),Z6899,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u1 Z389 1),(R Z4668 u48 48),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,(R (R Z5570 u48 48) u93 93),Z1235,Z1235⟩,⟨Z2240,(R Z7360 u28 28),Z2240,Z2240⟩,Z3390⟩,⟨⟨(R u76 Z595 76),Z5033,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5797 u48 48) u115 115),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2451 u127 127),(R Z7746 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3658⟩,⟨⟨(R u76 Z796 76),Z5209,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u40 Z1823 40),Z6764,(R u40 Z1823 40),(R u40 Z1823 40)⟩,Z2703,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4135 u84 84) u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z856 65),Z5237,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1854,Z6811,Z1854,Z1854⟩,(R u62 Z2790 62)⟩,⟨⟨Z194,(R Z4442 u48 48),Z194,Z194⟩,⟨Z1114,Z5479,Z1114,Z1114⟩,⟨(R u121 Z2123 121),Z7154,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3123 u122 122)⟩,⟨⟨(R u90 Z476 90),Z4929,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1365 u28 28),(R Z5620 u115 115),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2280,(R Z7512 u28 28),Z2280,Z2280⟩,Z3471⟩,⟨⟨Z657,(R Z5100 u84 84),Z657,Z657⟩,⟨(R u65 Z1700 65),(R Z5866 u115 115),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z7832,Z2560,Z2560⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4184 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z921,Z5275,Z921,Z921⟩,⟨(R u102 Z1902 102),(R Z6846 u28 28),(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z2909⟩,⟨⟨(R u102 Z293 102),(R Z4485 u48 48),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5513 u93 93),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R Z2185 u122 122),(R Z7238 u28 28),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u76 Z523 76),(R Z4969 u93 93),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u76 Z1426 76),Z5663,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2336,(R Z7595 u28 28),Z2336,Z2336⟩,Z3517⟩,⟨⟨(R Z703 u94 94),(R (R Z5122 u84 84) u115 115),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u102 Z1750 102),Z6720,(R u102 Z1750 102),(R u102 Z1750 102)⟩,Z2620,Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4319,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z973,Z5310,Z973,Z973⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6885,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z330 71),Z4614,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1205 u8 8),(R Z5549 u93 93),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨Z2222,Z7300,Z2222,Z2222⟩,Z3359⟩,⟨⟨(R u76 Z583 76),Z4994,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u31 Z1554 31),Z5762,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z7705,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3620⟩,⟨⟨(R u71 Z742 71),(R Z5170 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1792,Z6745,Z1792,Z1792⟩,Z2675,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4396 u48 48) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1053 117),Z5437,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R u40 (R (R Z2052 u8 8) u38 38) 40) u48 48),(R Z6961 u28 28),(R (R u40 (R (R Z2052 u8 8) u38 38) 40) u48 48),(R (R u40 (R (R Z2052 u8 8) u38 38) 40) u48 48)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z418 65),Z4688,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5584 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2245,Z7381,Z2245,Z2245⟩,Z3417⟩,⟨⟨Z599,(R Z5040 u48 48),Z599,Z599⟩,⟨Z1652,(R (R Z5818 u48 48) u115 115),Z1652,Z1652⟩,⟨Z2484,(R Z7753 u28 28),Z2484,Z2484⟩,Z3670⟩,⟨⟨(R u76 Z803 76),(R Z5215 u48 48),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1828,Z6779,Z1828,Z1828⟩,(R Z2713 u115 115),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4139 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z877,Z5241,Z877,Z877⟩,⟨Z1864,Z6816,Z1864,Z1864⟩,(R u63 Z2834 63)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4448,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5486,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2136,Z7181,Z2136,Z2136⟩,(R u62 Z3193 62)⟩,⟨⟨(R u76 Z481 76),Z4935,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1376,Z5626,Z1376,Z1376⟩,⟨Z2285,Z7548,Z2285,Z2285⟩,Z3489⟩,⟨⟨Z665,(R (R Z5107 u84 84) u93 93),Z665,Z665⟩,⟨Z1714,Z6021,Z1714,Z1714⟩,Z2584,Z3753⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4203,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,Z5286,Z935,Z935⟩,⟨(R u117 Z1914 117),Z6861,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R Z2926 u118 118)⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z4554,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u71 Z1167 71),(R Z5518 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2189,(R Z7249 u28 28),Z2189,Z2189⟩,Z3322⟩,⟨⟨Z535,(R Z4976 u93 93),Z535,Z535⟩,⟨(R u90 Z1433 90),(R Z5673 u48 48),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2346 u125 125),Z7616,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3528⟩,⟨⟨(R u7 Z710 7),(R Z5132 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u102 Z1755 102),Z6728,(R u102 Z1755 102),(R u102 Z1755 102)⟩,Z2635,Z3829⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4344 u48 48),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z980,(R Z5422 u93 93),Z980,Z980⟩,⟨(R u7 Z1992 7),Z6889,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z361 71),(R Z4650 u48 48),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1223,(R (R Z5559 u48 48) u93 93),Z1223,Z1223⟩,⟨Z2232,(R Z7333 u28 28),Z2232,Z2232⟩,Z3376⟩,⟨⟨(R u76 Z587 76),(R Z5014 u48 48),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u31 Z1564 31),(R Z5768 u48 48),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R u63 Z2413 63),Z7715,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3637⟩,⟨⟨(R (R Z779 u8 8) u12 12),(R (R Z5176 u48 48) u84 84),(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨(R Z1814 u115 115),Z6750,(R Z1814 u115 115),(R Z1814 u115 115)⟩,Z2679,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4411 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,Z5444,Z1077,Z1077⟩,⟨(R (R u40 (R (R Z2056 u8 8) u38 38) 40) u48 48),Z7018,(R (R u40 (R (R Z2056 u8 8) u38 38) 40) u48 48),(R (R u40 (R (R Z2056 u8 8) u38 38) 40) u48 48)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u65 Z430 65),(R Z4904 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1316 90),Z5592,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R (R Z2267 u12 12) u48 48),Z7416,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,Z3425⟩,⟨⟨Z625,(R Z5061 u84 84),Z625,Z625⟩,⟨(R Z1658 u94 94),Z5825,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2501 u104 104),(R Z7765 u28 28),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3692⟩,⟨⟨(R u1 Z817 1),Z5220,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,Z6785,Z1833,Z1833⟩,(R (R Z2717 u84 84) u115 115),(R Z3947 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4162 u48 48) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z897,Z5252,Z897,Z897⟩,⟨Z1868,Z6833,Z1868,Z1868⟩,(R (R Z2876 u115 115) u127 127)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4459,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5492 u48 48),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2160,Z7200,Z2160,Z2160⟩,(R u63 (R u31 Z3231 31) 63)⟩,⟨⟨(R u90 Z486 90),Z4956,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1389 u95 95),(R Z5632 u48 48),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2289,Z7581,Z2289,Z2289⟩,Z3500⟩,⟨⟨Z680,(R (R Z5112 u84 84) u93 93),Z680,Z680⟩,⟨(R Z1735 u38 38),(R Z6561 u28 28),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2602,Z3775⟩⟩,⟨⟨⟨Z35,Z4223,Z35,Z35⟩,⟨Z943,(R Z5292 u48 48),Z943,Z943⟩,⟨(R u102 Z1968 102),Z6866,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z321 71),(R Z4564 u48 48),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1183,(R Z5524 u93 93),Z1183,Z1183⟩,⟨Z2204,Z7265,Z2204,Z2204⟩,Z3328⟩,⟨⟨(R u76 Z575 76),Z4982,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u31 Z1461 31),(R Z5693 u115 115),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u62 Z2367 62),(R Z7650 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3550⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z5149 u84 84),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1762,Z6733,Z1762,Z1762⟩,Z2667,Z3839⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4372 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z989,(R (R Z5426 u93 93) u115 115),Z989,Z989⟩,⟨(R u7 Z1997 7),Z6894,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 Z366 71),(R Z4662 u48 48),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1231 u84 84),(R Z5564 u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2236,Z7342,Z2236,Z2236⟩,Z3384⟩,⟨⟨(R u76 Z591 76),(R Z5022 u48 48),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u31 Z1574 31),Z5777,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2438,Z7728,Z2438,Z2438⟩,Z3645⟩,⟨⟨(R u76 Z785 76),(R (R Z5184 u84 84) u115 115),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1818,Z6756,Z1818,Z1818⟩,Z2683,Z3877⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4423,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1097,Z5451,Z1097,Z1097⟩,⟨(R u57 Z2095 57),Z7046,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4913 u84 84),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5610 u48 48),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2271,(R Z7446 u28 28),Z2271,Z2271⟩,Z3441⟩,⟨⟨(R Z646 u93 93),(R Z5067 u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1668 1),(R Z5840 u48 48),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2509 57),Z7801,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3708⟩,⟨⟨(R u65 Z840 65),(R Z5226 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u40 Z1837 40),Z6790,(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u117 Z2761 117),Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4111,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R Z5232 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1848,Z6807,Z1848,Z1848⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R u76 Z178 76),Z4438,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1103,Z5473,Z1103,Z1103⟩,⟨(R u121 Z2117 121),(R Z7135 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3119 u122 122)⟩,⟨⟨(R u76 Z470 76),(R Z4923 u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u31 Z1353 31),Z5617,(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨(R u76 Z2277 76),Z7487,(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3452⟩,⟨⟨Z652,(R Z5094 u84 84),Z652,Z652⟩,⟨(R u65 Z1694 65),(R Z5854 u115 115),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),Z7829,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4177 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z910 90),(R Z5270 u48 48),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1897 u53 53),(R Z6842 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u40 Z2894 40)⟩,⟨⟨(R u102 Z289 102),Z4477,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u7 Z1145 7),(R Z5509 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2177,Z7232,Z2177,Z2177⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z518 u12 12),(R Z4961 u115 115),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u90 Z1421 90),(R Z5644 u115 115),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2320 u61 61),(R Z7591 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3508⟩,⟨⟨(R Z699 u94 94),(R Z5119 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u102 Z1744 102),Z6716,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R (R Z2612 u118 118) u122 122),Z3787⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4314 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z968 u84 84) u115 115),Z5300,(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z6879,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z327 71),(R Z4596 u48 48),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1197,(R Z5543 u93 93),Z1197,Z1197⟩,⟨Z2213,Z7289,Z2213,Z2213⟩,Z3353⟩,⟨⟨(R u76 Z580 76),Z4988,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u62 Z1515 62),Z5705,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2386 126),(R Z7694 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3611⟩,⟨⟨(R u71 Z733 71),(R (R Z5165 u48 48) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1787,Z6741,Z1787,Z1787⟩,Z2672,Z3860⟩⟩,⟨⟨⟨Z87,(R (R Z4393 u48 48) u93 93),Z87,Z87⟩,⟨Z1044,Z5434,Z1044,Z1044⟩,⟨(R u71 Z2022 71),Z6900,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u1 Z392 1),(R Z4676 u115 115),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R (R Z5572 u93 93) u115 115),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2241,Z7370,Z2241,Z2241⟩,Z3412⟩,⟨⟨(R u76 Z596 76),Z5034,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1649,(R Z5799 u48 48),Z1649,Z1649⟩,⟨(R Z2452 u127 127),(R Z7750 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3661⟩,⟨⟨(R u76 Z797 76),Z5210,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u40 Z1824 40),Z6772,(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z2704,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4136 u84 84) u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z859,Z5238,Z859,Z859⟩,⟨Z1858,Z6812,Z1858,Z1858⟩,Z2825⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4443 u48 48),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5481 u48 48),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2125 121),Z7156,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u62 Z3190 62)⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z4930 u48 48),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1369,Z5622,Z1369,Z1369⟩,⟨(R u76 Z2281 76),Z7515,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3472⟩,⟨⟨Z658,(R (R Z5102 u84 84) u93 93),Z658,Z658⟩,⟨(R u65 Z1701 65),Z5961,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2576,Z7849,Z2576,Z2576⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4195,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z922,(R Z5278 u48 48),Z922,Z922⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z6847 u28 28),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,Z2911⟩,⟨⟨Z294,(R Z4486 u48 48),Z294,Z294⟩,⟨(R u71 Z1158 71),(R (R Z5514 u48 48) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2186 u122 122),Z7241,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3318⟩,⟨⟨(R u76 Z525 76),(R Z4971 u93 93),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1427,Z5664,Z1427,Z1427⟩,⟨(R Z2342 u125 125),(R Z7596 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3519⟩,⟨⟨(R Z704 u94 94),(R Z5124 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u102 Z1751 102),(R Z6721 u28 28),(R u102 Z1751 102),(R u102 Z1751 102)⟩,Z2623,Z3825⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4322,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z974,(R Z5418 u93 93),Z974,Z974⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6886,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z331 71),(R Z4622 u48 48),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1207 u8 8),(R (R Z5552 u48 48) u93 93),(R Z1207 u8 8),(R Z1207 u8 8)⟩,⟨Z2223,Z7306,Z2223,Z2223⟩,Z3372⟩,⟨⟨(R u76 Z584 76),(R Z4995 u48 48),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z5763 u115 115),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R u126 Z2393 126),Z7708,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3632⟩,⟨⟨(R u71 Z746 71),(R (R Z5172 u48 48) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1793,Z6746,Z1793,Z1793⟩,Z2676,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4399 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1056 117),(R Z5438 u115 115),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u40 (R (R Z2053 u8 8) u38 38) 40),Z6965,(R u40 (R (R Z2053 u8 8) u38 38) 40),(R u40 (R (R Z2053 u8 8) u38 38) 40)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u65 Z424 65),(R Z4700 u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5589,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2250,Z7382,Z2250,Z2250⟩,Z3420⟩,⟨⟨Z609,Z5054,Z609,Z609⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z5820 u48 48),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨Z2486,(R Z7757 u28 28),Z2486,Z2486⟩,Z3689⟩,⟨⟨Z808,Z5216,Z808,Z808⟩,⟨(R u40 Z1829 40),Z6780,(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R (R Z2714 u84 84) u115 115),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4140 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z887,(R Z5242 u115 115),Z887,Z887⟩,⟨(R Z1865 u104 104),(R Z6829 u28 28),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R Z2848 u53 53)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4450 u115 115),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5488 u48 48),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2151,Z7186,Z2151,Z2151⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4952 u93 93),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1377,(R Z5627 u115 115),Z1377,Z1377⟩,⟨(R u76 Z2286 76),Z7550,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3491⟩,⟨⟨Z667,(R (R (R Z5108 u48 48) u84 84) u93 93),Z667,Z667⟩,⟨Z1726,(R Z6409 u28 28),Z1726,Z1726⟩,Z2586,Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4206,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z938,(R Z5287 u115 115),Z938,Z938⟩,⟨(R u102 Z1955 102),Z6862,(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R (R Z2927 u104 104) u118 118)⟩,⟨⟨(R u71 Z318 71),(R Z4561 u48 48),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R Z5519 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2194,(R Z7250 u28 28),Z2194,Z2194⟩,Z3324⟩,⟨⟨Z545,(R Z4977 u93 93),Z545,Z545⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5680 u48 48),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2348,Z7628,Z2348,Z2348⟩,Z3531⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R (R Z5133 u84 84) u115 115),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u102 Z1756 102),Z6729,(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z2637,Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4347,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z982,(R Z5423 u93 93),Z982,Z982⟩,⟨(R u7 Z1993 7),Z6890,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z362 71),(R Z4651 u48 48),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1228,(R Z5560 u93 93),Z1228,Z1228⟩,⟨Z2233,Z7336,Z2233,Z2233⟩,Z3378⟩,⟨⟨(R u76 Z588 76),Z5015,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R (R Z5769 u48 48) u115 115),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R Z2423 u48 48),Z7716,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3641⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u48 48),(R (R Z5178 u84 84) u115 115),(R (R (R Z780 u8 8) u12 12) u48 48),(R (R (R Z780 u8 8) u12 12) u48 48)⟩,⟨(R Z1815 u115 115),Z6751,(R Z1815 u115 115),(R Z1815 u115 115)⟩,Z2680,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4412 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,Z5446,Z1079,Z1079⟩,⟨Z2083,Z7020,Z2083,Z2083⟩,Z3071⟩,⟨⟨(R u65 Z431 65),(R (R Z4907 u84 84) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1322 90),Z5595,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R Z2268 u12 12) u48 48),Z7428,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,Z3427⟩,⟨⟨Z626,(R Z5063 u84 84),Z626,Z626⟩,⟨Z1659,(R Z5829 u115 115),Z1659,Z1659⟩,⟨(R Z2502 u104 104),(R Z7766 u28 28),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3694⟩,⟨⟨(R u1 Z823 1),(R Z5222 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1834,Z6786,Z1834,Z1834⟩,(R Z2718 u84 84),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4163 u48 48) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z899 90),(R Z5253 u115 115),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1869 u104 104),Z6835,(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2878⟩,⟨⟨Z247,Z4460,Z247,Z247⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5494 u115 115),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2161,(R Z7205 u28 28),Z2161,Z2161⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z493,Z4957,Z493,Z493⟩,⟨(R Z1390 u95 95),(R Z5636 u48 48),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2295,Z7586,Z2295,Z2295⟩,Z3501⟩,⟨⟨Z683,(R (R Z5113 u84 84) u93 93),Z683,Z683⟩,⟨(R Z1738 u38 38),(R Z6565 u28 28),(R Z1738 u38 38),(R Z1738 u38 38)⟩,(R (R Z2607 u118 118) u122 122),Z3776⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4226 u48 48),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z954,(R (R Z5293 u48 48) u115 115),Z954,Z954⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z6867,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z322 71),Z4579,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1187,(R (R Z5525 u48 48) u93 93),Z1187,Z1187⟩,⟨Z2207,Z7274,Z2207,Z2207⟩,Z3335⟩,⟨⟨(R u76 Z576 76),Z4983,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1472 u61 61),Z5695,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2377 126),Z7667,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3572⟩,⟨⟨(R u7 Z720 7),(R (R Z5150 u48 48) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,Z6734,Z1765,Z1765⟩,Z2668,Z3840⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4374 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z992 u28 28),(R Z5428 u93 93),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2016 71),Z6895,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z368 71),(R Z4663 u48 48),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1232,(R (R Z5566 u48 48) u93 93),Z1232,Z1232⟩,⟨Z2237,Z7346,Z2237,Z2237⟩,Z3385⟩,⟨⟨(R u76 Z592 76),(R Z5029 u48 48),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1606,Z5786,Z1606,Z1606⟩,⟨(R Z2448 u127 127),Z7732,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3647⟩,⟨⟨(R u76 Z790 76),(R (R Z5185 u84 84) u115 115),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u40 Z1819 40),Z6757,(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z2684,Z3878⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4424,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1098,Z5452,Z1098,Z1098⟩,⟨(R u57 Z2097 57),Z7088,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R Z462 u12 12),(R (R Z4914 u48 48) u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5611,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u76 Z2272 76),(R Z7451 u28 28),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3443⟩,⟨⟨Z647,(R (R Z5068 u84 84) u115 115),Z647,Z647⟩,⟨(R u1 Z1669 1),(R Z5841 u48 48),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u57 Z2516 57),Z7813,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3713⟩,⟨⟨(R u65 Z843 65),(R Z5227 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1838,Z6791,Z1838,Z1838⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4114,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R Z5233 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1852,(R Z6808 u28 28),Z1852,Z1852⟩,(R u62 Z2783 62)⟩,⟨⟨(R u76 Z185 76),Z4439,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1105,(R Z5476 u115 115),Z1105,Z1105⟩,⟨(R u121 Z2119 121),Z7145,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3120 u122 122)⟩,⟨⟨(R u90 Z472 90),Z4924,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1355,(R Z5618 u48 48),Z1355,Z1355⟩,⟨(R u76 Z2278 76),(R Z7491 u28 28),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3469⟩,⟨⟨Z653,(R (R Z5095 u48 48) u84 84),Z653,Z653⟩,⟨(R u65 Z1695 65),(R Z5855 u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7830,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4179 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z913 u84 84),(R Z5272 u115 115),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u102 Z1899 102),(R Z6844 u28 28),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u40 Z2897 40)⟩,⟨⟨(R u102 Z291 102),Z4478,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5511 u93 93),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2180,Z7236,Z2180,Z2180⟩,(R u126 Z3305 126)⟩,⟨⟨Z519,(R Z4966 u93 93),Z519,Z519⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5645 u115 115),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R Z2321 u61 61),(R Z7593 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3509⟩,⟨⟨(R Z701 u94 94),(R (R Z5120 u48 48) u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1746,Z6717,Z1746,Z1746⟩,Z2616,Z3789⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4316 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z969 u115 115),Z5301,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1977,Z6881,Z1977,Z1977⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z328 71),Z4599,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1200,(R (R Z5544 u48 48) u93 93),Z1200,Z1200⟩,⟨Z2217,Z7292,Z2217,Z2217⟩,Z3355⟩,⟨⟨(R u76 Z581 76),Z4989,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u62 Z1516 62),(R Z5754 u48 48),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z7695 u28 28),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3613⟩,⟨⟨(R u71 Z736 71),(R Z5166 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1788,Z6742,Z1788,Z1788⟩,Z2673,Z3861⟩⟩,⟨⟨⟨Z88,(R (R Z4394 u48 48) u93 93),Z88,Z88⟩,⟨(R Z1046 u53 53),Z5435,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2023 71),Z6925,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u1 Z398 1),Z4683,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1250 57),(R Z5575 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2242,Z7377,Z2242,Z2242⟩,Z3413⟩,⟨⟨(R u76 Z597 76),(R Z5036 u48 48),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1650,(R Z5800 u48 48),Z1650,Z1650⟩,⟨(R Z2453 u127 127),(R Z7751 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3663⟩,⟨⟨(R u76 Z801 76),Z5212,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u40 Z1825 40),Z6775,(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2706,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4137 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,Z5239,Z864,Z864⟩,⟨Z1859,Z6814,Z1859,Z1859⟩,(R u63 Z2830 63)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4446,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5482,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2126 121),Z7168,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u76 Z479 76),(R Z4932 u115 115),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1370,Z5623,Z1370,Z1370⟩,⟨(R u76 Z2283 76),(R Z7524 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3475⟩,⟨⟨Z663,(R (R Z5103 u84 84) u93 93),Z663,Z663⟩,⟨Z1706,Z6001,Z1706,Z1706⟩,⟨Z2581,Z7850,Z2581,Z2581⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4199 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z924,Z5282,Z924,Z924⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6856,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,Z2922⟩,⟨⟨(R u7 Z309 7),(R Z4487 u48 48),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1161 71),(R Z5515 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2187 u122 122),Z7246,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3319⟩,⟨⟨(R u76 Z526 76),(R (R Z4972 u48 48) u93 93),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u76 Z1430 76),(R Z5665 u48 48),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2344 u125 125),Z7605,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3521⟩,⟨⟨Z705,(R Z5125 u84 84),Z705,Z705⟩,⟨Z1752,Z6724,Z1752,Z1752⟩,Z2632,Z3827⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4334,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z976,(R Z5419 u93 93),Z976,Z976⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6887,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z332 71),Z4627,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1210,(R (R Z5554 u93 93) u115 115),Z1210,Z1210⟩,⟨Z2224,(R Z7322 u28 28),Z2224,Z2224⟩,Z3373⟩,⟨⟨(R u76 Z585 76),Z4996,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u31 Z1558 31),Z5765,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z7709,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3633⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5173 u48 48) u84 84) u115 115),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1796,Z6747,Z1796,Z1796⟩,Z2677,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4400 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1070 u93 93),Z5440,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R u40 (R (R Z2054 u8 8) u38 38) 40) u48 48),(R Z6999 u28 28),(R (R u40 (R (R Z2054 u8 8) u38 38) 40) u48 48),(R (R u40 (R (R Z2054 u8 8) u38 38) 40) u48 48)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u65 Z427 65),(R Z4704 u115 115),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),Z5590,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2256,Z7392,Z2256,Z2256⟩,Z3422⟩,⟨⟨Z620,(R Z5058 u84 84),Z620,Z620⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z5821 u48 48),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨Z2487,(R Z7763 u28 28),Z2487,Z2487⟩,Z3690⟩,⟨⟨Z811,(R Z5217 u115 115),Z811,Z811⟩,⟨(R u40 Z1830 40),Z6782,(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R (R Z2715 u84 84) u115 115),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4151 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z888 u26 26),Z5244,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1866 u104 104),Z6831,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u117 Z2854 117)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4451 u115 115),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,(R (R Z5489 u48 48) u115 115),Z1129,Z1129⟩,⟨Z2157,(R Z7192 u28 28),Z2157,Z2157⟩,(R u126 Z3202 126)⟩,⟨⟨(R u90 Z483 90),Z4953,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1387,Z5629,Z1387,Z1387⟩,⟨(R u76 Z2287 76),(R Z7568 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3495⟩,⟨⟨Z677,(R (R Z5109 u84 84) u93 93),Z677,Z677⟩,⟨Z1727,Z6441,Z1727,Z1727⟩,Z2590,Z3757⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4215,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z940,Z5289,Z940,Z940⟩,⟨(R u102 Z1957 102),Z6863,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R (R Z2928 u104 104) u118 118)⟩,⟨⟨(R u71 Z319 71),(R Z4562 u48 48),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R Z5522 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2196,(R Z7255 u28 28),Z2196,Z2196⟩,Z3326⟩,⟨⟨(R u76 Z573 76),Z4979,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u76 Z1439 76),Z5681,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2354 62),Z7629,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3545⟩,⟨⟨(R u7 Z714 7),(R Z5135 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u102 Z1757 102),Z6730,(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2638,Z3833⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4359,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z983,(R (R Z5424 u48 48) u93 93),Z983,Z983⟩,⟨(R u7 Z1995 7),(R Z6891 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z363 71),(R (R Z4654 u48 48) u115 115),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1229 u84 84),(R (R Z5561 u93 93) u115 115),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2234,Z7340,Z2234,Z2234⟩,Z3380⟩,⟨⟨(R u76 Z589 76),Z5018,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u63 (R u31 Z1571 31) 63),(R Z5771 u48 48),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨Z2428,Z7717,Z2428,Z2428⟩,Z3642⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u48 48),(R Z5180 u84 84),(R (R (R Z783 u8 8) u12 12) u48 48),(R (R (R Z783 u8 8) u12 12) u48 48)⟩,⟨(R Z1816 u115 115),Z6753,(R Z1816 u115 115),(R Z1816 u115 115)⟩,Z2681,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4415 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,(R Z5447 u48 48),Z1082,Z1082⟩,⟨(R u57 Z2086 57),Z7026,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3092 u64 64)⟩,⟨⟨Z436,(R Z4908 u84 84),Z436,Z436⟩,⟨(R u90 Z1328 90),Z5596,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2269,Z7437,Z2269,Z2269⟩,Z3428⟩,⟨⟨Z632,(R Z5065 u84 84),Z632,Z632⟩,⟨(R u1 Z1663 1),Z5835,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2505 u104 104),(R Z7768 u28 28),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3696⟩,⟨⟨(R u1 Z825 1),(R Z5223 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u40 Z1835 40),Z6787,(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R u117 Z2757 117),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4167 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z907 90),Z5255,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1870 u104 104),Z6838,(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u40 Z2884 40)⟩,⟨⟨(R Z268 u8 8),Z4462,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u7 Z1139 7),Z5496,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2162,Z7208,Z2162,Z2162⟩,(R u126 Z3301 126)⟩,⟨⟨Z512,Z4958,Z512,Z512⟩,⟨Z1391,(R Z5638 u115 115),Z1391,Z1391⟩,⟨Z2310,Z7587,Z2310,Z2310⟩,Z3503⟩,⟨⟨Z685,(R Z5115 u84 84),Z685,Z685⟩,⟨(R u102 Z1739 102),Z6713,(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R (R Z2608 u118 118) u122 122),Z3778⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4227 u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z964 u84 84),(R Z5295 u48 48),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6871,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z324 71),Z4584,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1191,(R Z5526 u93 93),Z1191,Z1191⟩,⟨Z2208,Z7276,Z2208,Z2208⟩,Z3337⟩,⟨⟨(R u76 Z577 76),(R Z4984 u48 48),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u62 Z1504 62),Z5696,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2380 126),Z7671,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3591⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z5155 u84 84),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1767,Z6735,Z1767,Z1767⟩,Z2669,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4376 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z994 u28 28),(R Z5429 u93 93),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u71 Z2018 71),Z6897,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z386 u104 104),(R Z4666 u48 48),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1233 u84 84),(R (R (R Z5567 u48 48) u93 93) u115 115),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2238,Z7349,Z2238,Z2238⟩,Z3386⟩,⟨⟨(R u76 Z593 76),Z5030,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u31 Z1614 31),Z5790,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2449,(R Z7741 u28 28),Z2449,Z2449⟩,Z3649⟩,⟨⟨(R u76 Z791 76),(R Z5190 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1820,Z6760,Z1820,Z1820⟩,Z2685,Z3880⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4430,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1099,Z5465,Z1099,Z1099⟩,⟨(R u57 Z2099 57),(R Z7097 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3107⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4918 u84 84),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5612 u115 115),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2273,Z7461,Z2273,Z2273⟩,Z3445⟩,⟨⟨(R Z649 u93 93),(R Z5071 u84 84),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u1 Z1672 1),(R (R Z5844 u48 48) u115 115),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2522 57),Z7822,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3716⟩,⟨⟨(R u65 Z845 65),(R (R Z5228 u48 48) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1842,(R Z6796 u28 28),Z1842,Z1842⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),Z4086⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28576 ok28576)
