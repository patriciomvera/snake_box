import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s25807 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 5771952135) (lf 90117) (lf 90117)) (node (lf 106113677893777) (lf 119852807929908) (lf 106113677893777) (lf 106113677893777)) (node (lf 14698537163) (lf 7305604284502109274124) (lf 14698537163) (lf 14698537163)) (lf 3162383)) (node (node (lf 106507) (lf 1026906483658752028) (lf 106507) (lf 106507)) (node (lf 3020251149) (lf 1026922976333447226) (lf 3020251149) (lf 3020251149)) (node (lf 52232909840411) (lf 828753600967917590) (lf 52232909840411) (lf 52232909840411)) (lf 3350935)) (node (node (lf 1812111379) (lf 100060390408232) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 126452293746774) (lf 105015777091735) (lf 105015777091735)) (node (lf 61029808136231) (lf 8191291205416773091360) (lf 61029808136231) (lf 61029808136231)) (lf 3449251)) (node (node (lf 120409073868947) (lf 864785691287486508) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911309487) (lf 828747002958528520) (lf 105015911309487) (lf 105015911309487)) (node (lf 2023651) (lf 1044957172494745668) (lf 2023651) (lf 2023651)) (lf 837764092583575563))) (node (node (node (lf 1597573) (lf 126450683002891) (lf 1597573) (lf 1597573)) (node (lf 29139809902627) (lf 126451891093556) (lf 29139809902627) (lf 29139809902627)) (node (lf 5436465227) (lf 127555697999884) (lf 5436465227) (lf 5436465227)) (lf 3162395)) (node (node (lf 11611021453) (lf 837755301054070812) (lf 11611021453) (lf 11611021453)) (node (lf 385063) (lf 105559559307328) (lf 385063) (lf 385063)) (node (lf 53332690034775) (lf 7674737329858134196246) (lf 53332690034775) (lf 53332690034775)) (lf 3490121)) (node (node (lf 1243008891726479364) (lf 105561169854504) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12953526455) (lf 1035953266674679908) (lf 12953526455) (lf 12953526455)) (node (lf 131407143297191) (lf 909828290939273254) (lf 131407143297191) (lf 131407143297191)) (lf 3441023)) (node (node (lf 10478164982626875817996) (lf 1026915279752052780) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 869299194305118368) (lf 7305658325498614562824) (lf 869299194305118368) (lf 869299194305118368)) (lf 8523800663) (lf 9060401204))) (node (node (node (lf 1409392645) (lf 1035953265466703883) (lf 1409392645) (lf 1409392645)) (node (lf 30239321546787) (lf 1026920777310076982) (lf 30239321546787) (lf 30239321546787)) (node (lf 16040714443) (lf 7305631310497920057364) (lf 16040714443) (lf 16040714443)) (lf 3260711)) (node (node (lf 1433745) (lf 981870487116922908) (lf 1433745) (lf 1433745)) (node (lf 4362461225) (lf 8486529200181396406336) (lf 4362461225) (lf 4362461225)) (node (lf 53332555735073) (lf 882806692369694746) (lf 53332555735073) (lf 53332555735073)) (lf 3490139)) (node (node (lf 12282224791) (lf 125351037239336) (lf 12282224791) (lf 12282224791)) (node (lf 855787295844221098) (lf 5460866824533992112136) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15235375275) (lf 882806693443436586) (lf 15235375275) (lf 15235375275)) (lf 774704900767711243)) (node (node (lf 6375612447) (lf 94566456688684) (lf 6375612447) (lf 6375612447)) (node (lf 11953940559313576148996) (lf 8191210127429340741640) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 893021) (lf 100064618414134))) (node (node (node (lf 73735) (lf 85769960357916) (lf 73735) (lf 73735)) (node (lf 22542605918217) (lf 1026920779055136822) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728707) (lf 7674728321559367811092) (lf 1728707) (lf 1728707)) (lf 3375413)) (node (node (lf 5435957261) (lf 94562832187432) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 126450683084872) (lf 12282388643) (lf 12282388643)) (node (lf 1876069) (lf 891813892027105312) (lf 1876069) (lf 1876069)) (lf 3457383)) (node (node (lf 1515657) (lf 94566053478444) (lf 1515657) (lf 1515657)) (node (lf 35738356211743) (lf 8191020976244990836744) (lf 35738356211743) (lf 35738356211743)) (node (lf 131407076245678) (lf 936857586492899398) (lf 131407076245678) (lf 131407076245678)) (lf 3489988619)) (node (node (lf 14966841503) (lf 102263037575220) (lf 14966841503) (lf 14966841503)) (node (lf 98531217785703672605851654) (lf 6124985642184786214924) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3350935) (lf 1035930177937129530)))) (node (node (node (node (lf 548871) (lf 119855827861576) (lf 548871) (lf 548871)) (node (lf 2885984291) (lf 8456421428) (lf 2885984291) (lf 2885984291)) (node (lf 1794251) (lf 8781370831999322030092) (lf 1794251) (lf 1794251)) (lf 3293455)) (node (node (lf 1155211) (lf 6863008536317934354460) (lf 1155211) (lf 1155211)) (node (lf 11068532857727317475340) (lf 981886981401952314) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 104576584816600607743361050) (lf 7305676347593705472022) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3522881)) (node (node (lf 5570224147) (lf 100064014286888) (lf 5570224147) (lf 5570224147)) (node (lf 135802102669463) (lf 119854821277786) (lf 135802102669463) (lf 135802102669463)) (node (lf 128108608643271) (lf 7305658340891777351716) (lf 128108608643271) (lf 128108608643271)) (lf 3187075)) (node (node (lf 8043618171440365453450) (lf 8412580083304722071596) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 864796144299327646) (lf 6125039683181291503624) (lf 864796144299327646) (lf 864796144299327646)) (lf 1859763) (lf 94567060471852))) (node (node (node (lf 1204363) (lf 119855827910746) (lf 1204363) (lf 1204363)) (node (lf 55528894308389) (lf 8043618185729653817398) (lf 55528894308389) (lf 55528894308389)) (node (lf 5302214727) (lf 7674737324360576057356) (lf 5302214727) (lf 5302214727)) (lf 3293467)) (node (node (lf 11611119757) (lf 864776896805077020) (lf 11611119757) (lf 11611119757)) (node (lf 4228243499) (lf 105561572573248) (lf 4228243499) (lf 4228243499)) (node (lf 53332690001951) (lf 8191291199919214952470) (lf 53332690001951) (lf 53332690001951)) (lf 3342667)) (node (node (lf 10537312389) (lf 6443040808) (lf 10537312389) (lf 10537312389)) (node (lf 11585104751532957909034) (lf 675614718748180488) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8781695141208057757862) (lf 1071957877524906022) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 85770966892555)) (node (node (lf 86322065875085) (lf 8412697176895033917484) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 828755799051681800) (lf 5033730115) (lf 5033730115)) (lf 7986667575) (lf 119856096297012))) (node (node (node (lf 4630683653) (lf 126453166309478) (lf 4630683653) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 1026920777310191670) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1712209) (lf 7674584206371291693076) (lf 1712209) (lf 1712209)) (lf 3195179)) (node (node (lf 1695883) (lf 981870489130188828) (lf 1695883) (lf 1695883)) (node (lf 368681) (lf 105561572966464) (lf 368681) (lf 368681)) (node (lf 1585320401323032608) (lf 999900282681540634) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3408225)) (node (node (lf 10805764233) (lf 125352782102568) (lf 10805764233) (lf 10805764233)) (node (lf 855786745484361882) (lf 6124949611188743929864) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15168258218) (lf 7453376411968333201450) (lf 15168258218) (lf 15168258218)) (lf 837755301658050588)) (node (node (lf 4228112407) (lf 981884780365135924) (lf 4228112407) (lf 4228112407)) (node (lf 15369543875) (lf 7674737322161552801800) (lf 15369543875) (lf 15369543875)) (lf 69826438225983) (lf 1026920777309929483))) (node (node (node (lf 1122439) (lf 7084324429206577840156) (lf 1122439) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 8043645209526441345082) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728709) (lf 8191246162823429537812) (lf 1728709) (lf 1728709)) (lf 3522869)) (node (node (lf 270353) (lf 1026915279751708712) (lf 270353) (lf 270353)) (node (lf 29140480991253) (lf 125352379449416) (lf 29140480991253) (lf 29140480991253)) (node (lf 13134604257418382426148) (lf 7305766425083811184672) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3408241)) (node (node (lf 50031738724379) (lf 819749695013699628) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576148527) (lf 6051207670890045292552) (lf 34638576148527) (lf 34638576148527)) (node (lf 893009) (lf 936859785516154954) (lf 893009) (lf 893009)) (lf 9328721960)) (node (node (lf 53330676293649) (lf 105559559241780) (lf 53330676293649) (lf 53330676293649)) (node (lf 126457193447558) (lf 7231790286609372577804) (lf 126457193447558) (lf 126457193447558)) (lf 3383707) (lf 105562176553024)))) (node (node (node (node (lf 286739) (lf 126452897726536) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 119854821228596) (lf 12013838499) (lf 12013838499)) (node (lf 14027415693) (lf 828753600296828940) (lf 14027415693) (lf 14027415693)) (lf 3227925)) (node (node (lf 1155085) (lf 8412535038512355262492) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 102262635233338) (lf 103915460010125) (lf 103915460010125)) (node (lf 122060489244874) (lf 999900282413105174) (lf 122060489244874) (lf 122060489244874)) (lf 3227973)) (node (node (lf 12013723795) (lf 102261024309288) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 1026940570264436826) (lf 105015642742935) (lf 105015642742935)) (node (lf 131407277777063) (lf 936849888569327652) (lf 131407277777063) (lf 131407277777063)) (lf 3416479)) (node (node (lf 18143888236557) (lf 94563771940908) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 7674566185375712411656) (lf 1581121) (lf 1581121)) (lf 958565) (lf 94567060717612))) (node (node (node (lf 1597587) (lf 119856096542810) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 864791188845625398) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449731143) (lf 8781587004781436207116) (lf 7449731143) (lf 7449731143)) (lf 3178785)) (node (node (lf 253963) (lf 864776898818342940) (lf 253963) (lf 253963)) (node (lf 7449600047) (lf 105561572687936) (lf 7449600047) (lf 7449600047)) (node (lf 122610177917086) (lf 7231844337501482516506) (lf 122610177917086) (lf 122610177917086)) (lf 3260753)) (node (node (lf 1237015) (lf 6443155496) (lf 1237015) (lf 1237015)) (node (lf 94905178124557991190806554) (lf 936823497538797576) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15638249700) (lf 7674728331454972461094) (lf 15638249700) (lf 15638249700)) (lf 102263641554955)) (node (node (lf 846764701413228692) (lf 1026915279752134700) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 14161584323) (lf 891813890416492552) (lf 14161584323) (lf 14161584323)) (lf 206716307161204) (lf 125351036878859))) (node (node (node (lf 10000375941) (lf 85765396955164) (lf 10000375941) (lf 10000375941)) (node (lf 127005875298467) (lf 8412697182392592056374) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027440272) (lf 7674593213570546450452) (lf 14027440272) (lf 14027440272)) (lf 3391789)) (node (node (lf 1433759) (lf 8486529180390187106332) (lf 1433759) (lf 1433759)) (node (lf 532497) (lf 126450683002952) (lf 532497) (lf 532497)) (node (lf 15504023779) (lf 7305649331493499338784) (lf 15504023779) (lf 15504023779)) (lf 3375461)) (node (node (lf 1237129) (lf 837764092583641132) (lf 1237129) (lf 1237129)) (node (lf 12953559213) (lf 7674476113383164837896) (lf 12953559213) (lf 12953559213)) (node (lf 1957999) (lf 909831590682116158) (lf 1957999) (lf 1957999)) (lf 85770967367708)) (node (node (lf 10805829783) (lf 100063611633716) (lf 10805829783) (lf 10805829783)) (node (lf 15369543813) (lf 8191291192222633558024) (lf 15369543813) (lf 15369543813)) (lf 2105536) (lf 102263641669690))) (node (node (node (lf 1122313) (lf 774704906270769180) (lf 1122313) (lf 1122313)) (node (lf 102815948431523) (lf 864793391492759610) (lf 102815948431523) (lf 102815948431523)) (node (lf 52232641372183) (lf 1044949472692011028) (lf 52232641372183) (lf 52232641372183)) (lf 3359035)) (node (node (lf 10805715085) (lf 105557411659816) (lf 10805715085) (lf 10805715085)) (node (lf 1387172460461588500) (lf 1026940568519524438) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 125909316706469) (lf 7674728328156437577760) (lf 125909316706469) (lf 125909316706469)) (lf 3359091)) (node (node (lf 85232590957989897410068490) (lf 8486322023603420708908) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216672815) (lf 7231799291609604079624) (lf 69823216672815) (lf 69823216672815)) (node (lf 974931) (lf 7674728344649111994430) (lf 974931) (lf 974931)) (lf 9060483112)) (node (node (lf 87046201075363972919820304) (lf 105561572507700) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 40136939708425) (lf 8191020978444014092300) (lf 40136939708425) (lf 40136939708425)) (lf 3260681) (lf 105562445103168)))) (node (node (node (node (lf 1106053) (lf 9060728904) (lf 1106053) (lf 1106053)) (node (lf 12013887651) (lf 8053850164) (lf 12013887651) (lf 12013887651)) (node (lf 13960298636) (lf 1044928581433901068) (lf 13960298636) (lf 13960298636)) (lf 3227927)) (node (node (lf 9887652997286160605194) (lf 8043618171436002656284) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 846771849111306380) (lf 1035930176930496570) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510321755) (lf 7305793441184017317910) (lf 6510321755) (lf 6510321755)) (lf 3227975)) (node (node (lf 7748434236364146507923) (lf 105558888153128) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 125352379449440) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 131407143526567) (lf 828755801064947750) (lf 131407143526567) (lf 131407143526567)) (lf 3539325)) (node (node (lf 18143888187405) (lf 94566053642284) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691421857) (lf 6272640657369000624136) (lf 106115691421857) (lf 106115691421857)) (lf 8121147495) (lf 105557411659787))) (node (node (node (lf 872488965) (lf 126450683084811) (lf 872488965) (lf 872488965)) (node (lf 125355399856260) (lf 864791192469504054) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966989007) (lf 7231817312605183361044) (lf 14966989007) (lf 14966989007)) (lf 3326241)) (node (node (lf 81605370723245044590002182) (lf 85770363273244) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 981890280339488832) (lf 12819226791) (lf 12819226791)) (node (lf 122610177917086) (lf 828753601236353050) (lf 122610177917086) (lf 122610177917086)) (lf 3490135)) (node (node (lf 10256777031044682629126) (lf 119853210615848) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015911276715) (lf 101166210785318) (lf 105015911276715) (lf 105015911276715)) (node (lf 1908966) (lf 1044943976341749798) (lf 1908966) (lf 1908966)) (lf 9060679691)) (node (node (lf 1302559) (lf 8486529189186280128556) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 1071957875511640072) (lf 15235342531) (lf 15235342531)) (lf 1007707) (lf 9329115188))) (node (node (node (lf 13221666949) (lf 85767678656540) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981061849222) (lf 100063611977782) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5839151123) (lf 891813891221798932) (lf 5839151123) (lf 5839151123)) (lf 3178801)) (node (node (lf 1187857) (lf 85770363666460) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 1026940568519524424) (lf 3959857203) (lf 3959857203)) (node (lf 1892579) (lf 7674593220167616217120) (lf 1892579) (lf 1892579)) (lf 3539301)) (node (node (lf 1515669) (lf 981879282806980652) (lf 1515669) (lf 1515669)) (node (lf 35738356244535) (lf 828743704423596040) (lf 35738356244535) (lf 35738356244535)) (node (lf 8523735087) (lf 936856486981271620) (lf 8523735087) (lf 8523735087)) (lf 1026906483658555403)) (node (node (lf 12819095707) (lf 981886979388424244) (lf 12819095707) (lf 12819095707)) (node (lf 47834058006599) (lf 5534689831825006821388) (lf 47834058006599) (lf 47834058006599)) (lf 3227907) (lf 981886982408585274))) (node (node (node (lf 79791760605864921497911300) (lf 85766739230748) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12550758563) (lf 102262635036730) (lf 12550758563) (lf 12550758563)) (node (lf 12618104422856248672278) (lf 7674539171474529533974) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3522875)) (node (node (lf 14027071633) (lf 6442876968) (lf 14027071633) (lf 14027071633)) (node (lf 11437512784544503578646) (lf 1035953265466703958) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 125909249589412) (lf 8191246169420499304480) (lf 125909249589412) (lf 125909249589412)) (lf 3252619)) (node (node (lf 120407060603027) (lf 8043618180232095678508) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691405495) (lf 1044917586049024008) (lf 106115691405495) (lf 106115691405495)) (node (lf 811091) (lf 8191246189211708604484) (lf 811091) (lf 811091)) (lf 8053391371)) (node (node (lf 106113677910173) (lf 125351037042740) (lf 106113677910173) (lf 106113677910173)) (node (lf 1663051) (lf 7674521151578461880332) (lf 1663051) (lf 1663051)) (lf 3195149) (lf 105561169854471))))) (node (node (node (node (node (lf 155653) (lf 9060401224) (lf 155653) (lf 155653)) (node (lf 864779649745649808) (lf 6443155508) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1695947) (lf 7231844329804901122060) (lf 1695947) (lf 1695947)) (lf 3211535)) (node (node (lf 221195) (lf 1035913683047710748) (lf 221195) (lf 221195)) (node (lf 59926403964965) (lf 102262635151418) (lf 59926403964965) (lf 59926403964965)) (node (lf 104576584825608357357961290) (lf 7305658333195195957270) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3375425)) (node (node (lf 3422724115) (lf 981884780365135912) (lf 3422724115) (lf 3422724115)) (node (lf 135802505339063) (lf 8456699990) (lf 135802505339063) (lf 135802505339063)) (node (lf 13208400242012121219142) (lf 1044949473497317408) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3473785)) (node (node (lf 6862900449933387776138) (lf 864785692227010604) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911309471) (lf 7231817306008113594376) (lf 105015911309471) (lf 105015911309471)) (node (lf 2023635) (lf 8191291226307494019142) (lf 2023635) (lf 2023635)) (lf 864785690750451723))) (node (node (node (lf 1138823) (lf 9060728918) (lf 1138823) (lf 1138823)) (node (lf 55528894275619) (lf 126452293746740) (lf 55528894275619) (lf 55528894275619)) (node (lf 5436465223) (lf 7305766414088694906892) (lf 5436465223) (lf 5436465223)) (lf 3195163)) (node (node (lf 95118293049477) (lf 864776895194464284) (lf 95118293049477) (lf 95118293049477)) (node (lf 516143) (lf 1026926274868215872) (lf 516143) (lf 516143)) (node (lf 69825498701915) (lf 8191246163922941165590) (lf 69825498701915) (lf 69825498701915)) (lf 3162443)) (node (node (lf 1243022085866012676) (lf 105561572507688) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12886417590) (lf 1035953267077333092) (lf 12886417590) (lf 12886417590)) (node (lf 135805189808295) (lf 936849888703545382) (lf 135805189808295) (lf 135805189808295)) (lf 3473791)) (node (node (lf 10478164980977407000588) (lf 94566053756972) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1153027620231119008) (lf 7453232278088559411208) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 8523800631) (lf 5771788299))) (node (node (node (lf 2483134469) (lf 125352379449355) (lf 2483134469) (lf 2483134469)) (node (lf 30239724216359) (lf 100063611781174) (lf 30239724216359) (lf 30239724216359)) (node (lf 14966972615) (lf 7674566191972782178324) (lf 14966972615) (lf 14966972615)) (lf 3309863)) (node (node (lf 1695889) (lf 8412697168098940895260) (lf 1695889) (lf 1695889)) (node (lf 385065) (lf 1026926276210622528) (lf 385065) (lf 385065)) (node (lf 1585320401457348688) (lf 891813891624452122) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3539291)) (node (node (lf 100615985488019) (lf 8053850152) (lf 100615985488019) (lf 100615985488019)) (node (lf 855787295844221082) (lf 5534653800828964536328) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15973761226) (lf 891813892698193962) (lf 15973761226) (lf 15973761226)) (lf 85770967089180)) (node (node (lf 2080595991) (lf 837769590141796404) (lf 2080595991) (lf 2080595991)) (node (lf 1459221259480481796) (lf 7674728314962298044424) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1711434936395595868) (lf 100064886849590))) (node (node (node (lf 188423) (lf 85770363011100) (lf 188423) (lf 188423)) (node (lf 2751782921) (lf 1035927977907241014) (lf 2751782921) (lf 2751782921)) (node (lf 1728659) (lf 8781532965983954173972) (lf 1728659) (lf 1728659)) (lf 3391797)) (node (node (lf 2214731785) (lf 94563771711528) (lf 2214731785) (lf 2214731785)) (node (lf 12282388627) (lf 8053850184) (lf 12282388627) (lf 12282388627)) (node (lf 59930162520133) (lf 909828290536620064) (lf 59930162520133) (lf 59930162520133)) (lf 3285391)) (node (node (lf 828750302433935496) (lf 94566456131628) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 69823350956087) (lf 1044916486537379848) (lf 69823350956087) (lf 69823350956087)) (node (lf 7449976913) (lf 999907981276201030) (lf 7449976913) (lf 7449976913)) (lf 100059182333963)) (node (node (lf 1318945) (lf 105557948629044) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768226848774) (lf 6272559594774731063308) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 3449251) (lf 102262634921995)))) (node (node (node (node (lf 155659) (lf 119852807815179) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 119853210615860) (lf 2886000675) (lf 2886000675)) (node (lf 14698537163) (lf 6272631652368769122316) (lf 14698537163) (lf 14698537163)) (lf 3326223)) (node (node (lf 1269899) (lf 7084369465202851627036) (lf 1269899) (lf 1269899)) (node (lf 103915460059301) (lf 981886981804605498) (lf 103915460059301) (lf 103915460059301)) (node (lf 104576584825607806998102042) (lf 882806692101259286) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3547567)) (node (node (lf 10403094675) (lf 864793387331960872) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841255) (lf 119855223930970) (lf 105015642841255) (lf 105015642841255)) (node (lf 128108608643239) (lf 7674593222366639472676) (lf 128108608643239) (lf 128108608643239)) (lf 3219847)) (node (node (lf 8043618172539877081226) (lf 8486367059599694495788) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 864796144299262110) (lf 828750301493461000) (lf 864796144299262110) (lf 864796144299262110)) (lf 1728691) (lf 1026915279751708683))) (node (node (node (lf 1335435) (lf 1026940568519524363) (lf 1335435) (lf 1335435)) (node (lf 55528894341157) (lf 837769592691966006) (lf 55528894341157) (lf 55528894341157)) (node (lf 6375989323) (lf 8781541968785162420236) (lf 6375989323) (lf 6375989323)) (lf 3391773)) (node (node (lf 6346382602072256233604) (lf 8412580074508629049372) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468971) (lf 981890277923536960) (lf 7449468971) (lf 7449468971)) (node (lf 69825364451415) (lf 1044949472826228758) (lf 69825364451415) (lf 69825364451415)) (lf 3178833)) (node (node (lf 1286293) (lf 125351037042728) (lf 1286293) (lf 1286293)) (node (lf 11585104751532957909018) (lf 675614719150833672) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9076843046387410583718) (lf 7305766428382346068006) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 9060024331)) (node (node (lf 103914386186381) (lf 8486484153190006341676) (lf 103914386186381) (lf 103914386186381)) (node (lf 5033746499) (lf 7231889363602151653384) (lf 5033746499) (lf 5033746499)) (lf 16577781943) (lf 6442876935))) (node (node (node (lf 9463472261) (lf 126452293746699) (lf 9463472261) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 100063611895862) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465225) (lf 828753600833699860) (lf 5436465225) (lf 5436465225)) (lf 3244331)) (node (node (lf 1302663) (lf 1026906483659112476) (lf 1302663) (lf 1302663)) (node (lf 532525) (lf 119852807929928) (lf 532525) (lf 532525)) (node (lf 1859683) (lf 7305793443383040573466) (lf 1859683) (lf 1859683)) (lf 3440993)) (node (node (lf 12416458903) (lf 126451891093544) (lf 12416458903) (lf 12416458903)) (node (lf 12953559227) (lf 828739306377019400) (lf 12953559227) (lf 12953559227)) (node (lf 893029) (lf 7674737340853250474026) (lf 893029) (lf 893029)) (lf 837755296490422283)) (node (node (lf 6375596055) (lf 100062001020980) (lf 6375596055) (lf 6375596055)) (node (lf 1876165) (lf 8191246156226359771144) (lf 1876165) (lf 1876165)) (lf 14093884496544902529118) (lf 1035927978913873974))) (node (node (node (lf 1237127) (lf 774704902646890524) (lf 1237127) (lf 1237127)) (node (lf 10994466657705893576714) (lf 864793389479493690) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1613973) (lf 1044943975133790228) (lf 1613973) (lf 1613973)) (lf 3359031)) (node (node (lf 5436088337) (lf 1035922479140667432) (lf 5436088337) (lf 5436088337)) (node (lf 1387172460461703204) (lf 125352782102600) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 13134604253569890156580) (lf 7674701306558673305632) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3441009)) (node (node (lf 50031738740763) (lf 8043600165833586163756) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823216705591) (lf 6124994647185017716744) (lf 69823216705591) (lf 69823216705591)) (node (lf 202317522370640) (lf 127557308973136) (lf 202317522370640) (lf 202317522370640)) (lf 9060401192)) (node (node (lf 10625612834976808796176) (lf 1026926274868150324) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 126457663250566) (lf 7305577262904345001996) (lf 126457663250566) (lf 126457663250566)) (lf 3178761) (lf 105557948629003)))) (node (node (node (node (lf 548883) (lf 126450682888203) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 119855223881780) (lf 15235063971) (lf 15235063971)) (node (lf 13624713357) (lf 7305658327697637818380) (lf 13624713357) (lf 13624713357)) (lf 3277077)) (node (node (lf 80999653353768227677749252) (lf 819740902544556060) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103365704237220) (lf 102263037886522) (lf 103365704237220) (lf 103365704237220)) (node (lf 122060489244826) (lf 127555698081814) (lf 122060489244826) (lf 122060489244826)) (lf 3342661)) (node (node (lf 14161207443) (lf 1026922976333217832) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322663) (lf 1035947769116541018) (lf 135802505322663) (lf 135802505322663)) (node (lf 135805324288199) (lf 127555698196516) (lf 135805324288199) (lf 135805324288199)) (lf 3441021)) (node (node (lf 51129505521691) (lf 981879282807144492) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362592289) (lf 8191075019440519381000) (lf 4362592289) (lf 4362592289)) (lf 958517) (lf 100059182432267))) (node (node (node (lf 1597603) (lf 119855828156506) (lf 1597603) (lf 1597603)) (node (lf 94569074278532) (lf 8043645207327418089526) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449862223) (lf 7231799298206673846292) (lf 7449862223) (lf 7449862223)) (lf 3211553)) (node (node (lf 385055) (lf 1026906483658915868) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 981890278326222912) (lf 11745452199) (lf 11745452199)) (node (lf 14967062686) (lf 7305631313796454940698) (lf 14967062686) (lf 14967062686)) (lf 3342673)) (node (node (lf 47832446984211) (lf 125351037157416) (lf 47832446984211) (lf 47832446984211)) (node (lf 105016045559979) (lf 666609718516678668) (lf 105016045559979) (lf 105016045559979)) (node (lf 15638249700) (lf 7453376409769309945894) (lf 15638249700) (lf 15638249700)) (lf 105562176487435)) (node (node (lf 846764701413228684) (lf 1035922479141093420) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15235326147) (lf 936849886690279432) (lf 15235326147) (lf 15235326147)) (lf 206716307161204) (lf 125353654517812))) (node (node (node (lf 11074117765) (lf 837755296490520604) (lf 11074117765) (lf 11074117765)) (node (lf 127005875364007) (lf 981884782378696758) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728595) (lf 8191102047635353419796) (lf 1728595) (lf 1728595)) (lf 3440941)) (node (node (lf 1695903) (lf 1026906485001322524) (lf 1695903) (lf 1695903)) (node (lf 11215908652483279650832) (lf 8053768264) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 1876195) (lf 7674584212968361459744) (lf 1876195) (lf 1876195)) (lf 3391845)) (node (node (lf 1515671) (lf 864785690750517292) (lf 1515671) (lf 1515671)) (node (lf 12953559197) (lf 8190984947447971807240) (lf 12953559197) (lf 12953559197)) (node (lf 8523735143) (lf 936853188446388286) (lf 8523735143) (lf 8523735143)) (lf 981870490002604060)) (node (node (lf 12819112095) (lf 100064014286900) (lf 12819112095) (lf 12819112095)) (node (lf 1630279) (lf 1044949471886704648) (lf 1630279) (lf 1630279)) (lf 3162371) (lf 102259413696523))) (node (node (node (lf 40134926016521) (lf 819740897712701468) (lf 40134926016521) (lf 40134926016521)) (node (lf 11611234467) (lf 102260353335354) (lf 11611234467) (lf 11611234467)) (node (lf 65427317907479) (lf 8781587009179482718228) (lf 65427317907479) (lf 65427317907479)) (lf 3391803)) (node (node (lf 14026940557) (lf 4832264232) (lf 14026940557) (lf 14026940557)) (node (lf 1499191) (lf 119854821228630) (lf 1499191) (lf 1499191)) (node (lf 128108474179749) (lf 8191237162221244547104) (lf 128108474179749) (lf 128108474179749)) (lf 3391859)) (node (node (lf 102815008792731) (lf 819749698637578284) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823216672799) (lf 7305586267904576503816) (lf 69823216672799) (lf 69823216672799)) (node (lf 974899) (lf 7453376422963449479230) (lf 974899) (lf 974899)) (lf 125351036780555)) (node (node (lf 10625756967207516225552) (lf 5771952180) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 44535120453641) (lf 1044916486805815308) (lf 44535120453641) (lf 44535120453641)) (lf 3293449) (lf 981890281211904064)))) (node (node (node (node (lf 1138821) (lf 119855827861590) (lf 1138821) (lf 1138821)) (node (lf 15235113123) (lf 8456503348) (lf 15235113123) (lf 15235113123)) (node (lf 13557596300) (lf 882806691430170636) (lf 13557596300) (lf 13557596300)) (lf 3277079)) (node (node (lf 9887652997285959254020) (lf 837755299040804892) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103365704188044) (lf 102263038083130) (lf 103365704188044) (lf 103365704188044)) (node (lf 6241869853) (lf 7674728322658879438870) (lf 6241869853) (lf 6241869853)) (lf 3260743)) (node (node (lf 1220629) (lf 981890277923356712) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 125352782102624) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 127008828350631) (lf 855785095410728998) (lf 127008828350631) (lf 127008828350631)) (lf 3359103)) (node (node (lf 51129505521685) (lf 94566456295468) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115691389089) (lf 828753600028393480) (lf 106115691389089) (lf 106115691389089)) (lf 8121147479) (lf 105562444922932))) (node (node (node (lf 1409359877) (lf 9060679776) (lf 1409359877) (lf 1409359877)) (node (lf 1026915284114751620) (lf 100061330079798) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040730831) (lf 7305604288900155785236) (lf 16040730831) (lf 16040730831)) (lf 3162407)) (node (node (lf 1187979) (lf 981870486714236956) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 1026926274868412480) (lf 16040452263) (lf 16040452263)) (node (lf 53332690051153) (lf 7305658335394219212826) (lf 53332690051153) (lf 53332690051153)) (lf 3359067)) (node (node (lf 10256777044239291965446) (lf 1026940568519524392) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015911276699) (lf 101166210834470) (lf 105015911276699) (lf 105015911276699)) (node (lf 1908964) (lf 7674755353052736733222) (lf 1908964) (lf 1908964)) (lf 85764591550471)) (node (node (lf 2214846491) (lf 1026915281094344748) (lf 2214846491) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 7231979435594699227144) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1007675) (lf 9060728884))) (node (node (node (lf 13221798021) (lf 981870486713860124) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981531652230) (lf 100064014630966) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6107586627) (lf 936849887495585812) (lf 6107586627) (lf 6107586627)) (lf 3244337)) (node (node (lf 1140957193) (lf 94561490010152) (lf 1140957193) (lf 1140957193)) (node (lf 3557187603) (lf 119854821228616) (lf 3557187603) (lf 3557187603)) (node (lf 15504007331) (lf 8191102054232423186464) (lf 15504007331) (lf 15504007331)) (lf 3359079)) (node (node (lf 12416458889) (lf 94564442865708) (lf 12416458889) (lf 12416458889)) (node (lf 35738356244527) (lf 7231790284410349322248) (lf 35738356244527) (lf 35738356244527)) (node (lf 13503584176538181550126) (lf 999906881764573252) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1035913683047514123)) (node (node (lf 14966579355) (lf 102261024309300) (lf 14966579355) (lf 14966579355)) (node (lf 56630151028807) (lf 5682263784414951669772) (lf 56630151028807) (lf 56630151028807)) (lf 3285391) (lf 981886979388424203))) (node (node (node (lf 9740205152083120300038) (lf 85767678754844) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 6862972516324592599178) (lf 102263037689914) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1794139) (lf 7305631311597431685142) (lf 1794139) (lf 1794139)) (lf 3162431)) (node (node (lf 936836693155217544) (lf 125351036878888) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 105015777091763) (lf 125352379449430) (lf 105015777091763) (lf 105015777091763)) (node (lf 127558718357668) (lf 1044943975939096608) (lf 127558718357668) (lf 127558718357668)) (lf 3375481)) (node (node (lf 120409073885339) (lf 837764095133827116) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405487) (lf 5903651732698609958920) (lf 106115691405487) (lf 106115691405487)) (node (lf 811059) (lf 1044943978355015748) (lf 811059) (lf 811059)) (lf 9060728872)) (node (node (lf 12953329823) (lf 126450682888244) (lf 12953329823) (lf 12953329823)) (node (lf 1486230763019452426) (lf 8781325796003048243212) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 3244301) (lf 105561169854475))))) (node (node (node (node (node (lf 286725) (lf 5771952139) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 125351037157428) (lf 1335331) (lf 1335331)) (node (lf 14698504387) (lf 7305631306099873546252) (lf 14698504387) (lf 14698504387)) (lf 3244303)) (node (node (lf 352267) (lf 85769960456220) (lf 352267) (lf 352267)) (node (lf 3020201997) (lf 981886979791339578) (lf 3020201997) (lf 3020201997)) (node (lf 104576584825608357357961242) (lf 7674593214670058078230) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3408193)) (node (node (lf 5570207763) (lf 100062001020968) (lf 5570207763) (lf 5570207763)) (node (lf 101717107859607) (lf 1026940568519573594) (lf 101717107859607) (lf 101717107859607)) (node (lf 13208400242012121219110) (lf 8781587015776552484896) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3506553)) (node (node (lf 8043492070650799079562) (lf 8043645201829859950636) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7084410014100092207262) (lf 7674539163777948139528) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 2023603) (lf 1044949476047454278) (lf 2023603) (lf 2023603)) (lf 981879285827190828))) (node (node (node (lf 1204359) (lf 8456421387) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 8456699956) (lf 29140078370853) (lf 29140078370853)) (node (lf 6376005711) (lf 7674728317161321299980) (lf 6376005711) (lf 6376005711)) (lf 3244315)) (node (node (lf 10537246853) (lf 864776896133988380) (lf 10537246853) (lf 10537246853)) (node (lf 909359) (lf 1035933474257174592) (lf 909359) (lf 909359)) (node (lf 53332690001999) (lf 8781541974282720559126) (lf 53332690001999) (lf 53332690001999)) (lf 3195211)) (node (node (lf 1220755) (lf 5771952168) (lf 1220755) (lf 1220755)) (node (lf 1531963) (lf 125352782266468) (lf 1531963) (lf 1531963)) (node (lf 9076870068535266394310) (lf 999900283486847014) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506559)) (node (node (lf 10478164982626875768844) (lf 94566456410156) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1597507) (lf 7674593206973476683784) (lf 1597507) (lf 1597507)) (lf 7986798679) (lf 119855827861556))) (node (node (node (lf 4630618117) (lf 125352782102539) (lf 4630618117) (lf 4630618117)) (node (lf 56628540153895) (lf 100064014434358) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040714439) (lf 8781370836397368541204) (lf 16040714439) (lf 16040714439)) (lf 3326247)) (node (node (lf 1302667) (lf 8486484144393913319452) (lf 1302667) (lf 1302667)) (node (lf 532527) (lf 1026926276613275712) (lf 532527) (lf 532527)) (node (lf 1585320401457348640) (lf 909828290133966874) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3318163)) (node (node (lf 819742003734659206) (lf 8456503336) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 855787295844155546) (lf 5682227753418909384712) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15973761194) (lf 936849888971980842) (lf 15973761194) (lf 15973761194)) (lf 85765396856843)) (node (node (lf 4228112411) (lf 864791188308672564) (lf 4228112411) (lf 4228112411)) (node (lf 1614019) (lf 8191237149027105013768) (lf 1614019) (lf 1614019)) (lf 2105533) (lf 100064618528822))) (node (node (node (lf 319495) (lf 774704901304713244) (lf 319495) (lf 319495)) (node (lf 2751766537) (lf 100064014827574) (lf 2751766537) (lf 2751766537)) (node (lf 14698569923) (lf 7453376399873705295892) (lf 14698569923) (lf 14698569923)) (lf 3424565)) (node (node (lf 139273) (lf 981879282806915112) (lf 139273) (lf 139273)) (node (lf 12550824099) (lf 8456503368) (lf 12550824099) (lf 12550824099)) (node (lf 59930162520101) (lf 999900283084193824) (lf 59930162520101) (lf 59930162520101)) (lf 3309935)) (node (node (lf 1269787) (lf 6863008545114027376684) (lf 1269787) (lf 1269787)) (node (lf 69823350956079) (lf 5682272789415183171592) (lf 69823350956079) (lf 69823350956079)) (node (lf 909421) (lf 127556637884486) (lf 909421) (lf 909421)) (lf 102258474024971)) (node (node (lf 35736342749213) (lf 105558888153140) (lf 35736342749213) (lf 35736342749213)) (node (lf 98531217821735768159698950) (lf 828743704692031500) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3482023) (lf 102263642112058)))) (node (node (node (node (lf 286731) (lf 9060483144) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 1026940568519524404) (lf 11208532131) (lf 11208532131)) (node (lf 14698504387) (lf 7674584201973245181964) (lf 14698504387) (lf 14698504387)) (lf 3178773)) (node (node (lf 1400971) (lf 819740898920677404) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 1026922976333529146) (lf 95119232770189) (lf 95119232770189)) (node (lf 122610245066907) (lf 891813891356016662) (lf 122610245066907) (lf 122610245066907)) (lf 3178821)) (node (node (lf 12013707411) (lf 102259413696552) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841239) (lf 8486529214475047567450) (lf 105015642841239) (lf 105015642841239)) (node (lf 135805726957799) (lf 7453250307880231714852) (lf 135805726957799) (lf 135805726957799)) (lf 3375485)) (node (node (lf 1286173) (lf 864785694508711980) (lf 1286173) (lf 1286173)) (node (lf 864796144030826654) (lf 7231844327605877866504) (lf 864796144030826654) (lf 864796144030826654)) (lf 135255098540210) (lf 94566053412875))) (node (node (node (lf 1597579) (lf 1035947767908483083) (lf 1597579) (lf 1597579)) (node (lf 55528894275589) (lf 8412553067204515938358) (lf 55528894275589) (lf 55528894275589)) (node (lf 7449731147) (lf 8191291194421656813580) (lf 7449731147) (lf 7449731147)) (lf 3440925)) (node (node (lf 253969) (lf 8486367050803601473564) (lf 253969) (lf 253969)) (node (lf 4228243495) (lf 105559559422016) (lf 4228243495) (lf 4228243495)) (node (lf 69825364451359) (lf 8781587010278994346006) (lf 69825364451359) (lf 69825364451359)) (lf 3211601)) (node (node (lf 1220741) (lf 8053653544) (lf 1220741) (lf 1220741)) (node (lf 11585104751532957843482) (lf 720650715424620552) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9076870068535266164902) (lf 8191210143922015158310) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 9060122635)) (node (node (lf 103914654638221) (lf 981879284820557868) (lf 103914654638221) (lf 103914654638221)) (node (lf 13356277955) (lf 7674611221371986198536) (lf 13356277955) (lf 13356277955)) (lf 16577773750) (lf 6442876939))) (node (node (node (lf 11074084997) (lf 8456699915) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952419553286) (lf 100064014549046) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6510223433) (lf 7231871355800711905300) (lf 6510223433) (lf 6510223433)) (lf 3260715)) (node (node (lf 1433735) (lf 85769960816668) (lf 1433735) (lf 1433735)) (node (lf 368657) (lf 6443155528) (lf 368657) (lf 368657)) (node (lf 6913040483) (lf 7453376403172240179226) (lf 6913040483) (lf 6913040483)) (lf 3490145)) (node (node (lf 1319063) (lf 8456699944) (lf 1319063) (lf 1319063)) (node (lf 12685107373) (lf 7231754255613330292744) (lf 12685107373) (lf 12685107373)) (node (lf 892973) (lf 882809992917844030) (lf 892973) (lf 892973)) (lf 85770967253020)) (node (node (lf 6375858207) (lf 1026920777309929524) (lf 6375858207) (lf 6375858207)) (node (lf 1613957) (lf 1044943974328483848) (lf 1613957) (lf 1613957)) (lf 14093884496544902529086) (lf 100063611633675))) (node (node (node (lf 1368199) (lf 8043555121041219354652) (lf 1368199) (lf 1368199)) (node (lf 10994520702000933650442) (lf 8412580091001303466042) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14094467220) (lf 8781541973183208931348) (lf 14094467220) (lf 14094467220)) (lf 3424567)) (node (node (lf 663569) (lf 94566053412904) (lf 663569) (lf 663569)) (node (lf 1387172460461703188) (lf 126451891093576) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 13134604257418382180388) (lf 1044939577892519968) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3457393)) (node (node (lf 85231410240267290920763402) (lf 819749696624312364) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216705583) (lf 6272568599774962565128) (lf 69823216705583) (lf 69823216705583)) (node (lf 1007735) (lf 127558248497246) (lf 1007735) (lf 1007735)) (lf 119855827861544)) (node (node (lf 10625756950164884652048) (lf 1035933474257109044) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1035941177349128326) (lf 7453151215494289850380) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3211529) (lf 105562176667712)))) (node (node (node (node (lf 548899) (lf 9060679752) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 125351037239348) (lf 11476983971) (lf 11476983971)) (node (lf 14027366541) (lf 7674593209172499939340) (lf 14027366541) (lf 14027366541)) (lf 3162391)) (node (node (lf 9887580933094851559428) (lf 7084387479601361141788) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 95119165653132) (lf 1026922977675739194) (lf 95119165653132) (lf 95119165653132)) (node (lf 122060489179290) (lf 1071957876451164182) (lf 122060489179290) (lf 122060489179290)) (lf 3162439)) (node (node (lf 12013756563) (lf 102262634922024) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322647) (lf 119855224127578) (lf 135802505322647) (lf 135802505322647)) (node (lf 135805324288167) (lf 7674737337554715590692) (lf 135805324288167) (lf 135805324288167)) (lf 3473789)) (node (node (lf 15944730714125) (lf 94564443029548) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028256) (lf 1044923083607244808) (lf 175926223028256) (lf 175926223028256)) (lf 2023543) (lf 102263641554996))) (node (node (node (lf 7158066364012550996100) (lf 125353386082400) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355869642914) (lf 864791190456238134) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027448523) (lf 7305586274501646270484) (lf 14027448523) (lf 14027448523)) (lf 3244321)) (node (node (lf 647199) (lf 1035913683047874588) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 8412697187890150195264) (lf 12819226795) (lf 12819226795)) (node (lf 122610177917086) (lf 7453223280784909303834) (lf 122610177917086) (lf 122610177917086)) (lf 3359063)) (node (node (lf 47832447049751) (lf 8053768232) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916399648923) (lf 666609718919331852) (lf 103916399648923) (lf 103916399648923)) (node (lf 15638249700) (lf 7674737338654227218470) (lf 15638249700) (lf 15638249700)) (lf 9060401163)) (node (node (lf 846763051944411276) (lf 94566053838892) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13624729795) (lf 999900281473581064) (lf 13624729795) (lf 13624729795)) (lf 25233924212) (lf 8053489671))) (node (node (node (lf 13221601413) (lf 864776894657396764) (lf 13221601413) (lf 13221601413)) (node (lf 819750800901554310) (lf 981884782781349942) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6107619411) (lf 7453250299084138692628) (lf 6107619411) (lf 6107619411)) (lf 3457325)) (node (node (lf 1695919) (lf 1026906485403975708) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 8456421448) (lf 1466419) (lf 1466419)) (node (lf 15369789635) (lf 828753601639006240) (lf 15369789635) (lf 15369789635)) (lf 3424613)) (node (node (lf 1319061) (lf 94562832252972) (lf 1319061) (lf 1319061)) (node (lf 12684992669) (lf 5682263782215928414216) (lf 12684992669) (lf 12684992669)) (node (lf 7449927727) (lf 127556101013566) (lf 7449927727) (lf 7449927727)) (lf 85770967449628)) (node (node (lf 14966595743) (lf 864793387331960884) (lf 14966595743) (lf 14966595743)) (node (lf 47833655337027) (lf 1044957168468213768) (lf 47833655337027) (lf 47833655337027)) (lf 3187075) (lf 102263641784378))) (node (node (node (lf 9740061023700435124228) (lf 837755296490618908) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12550774955) (lf 102261024423994) (lf 12550774955) (lf 12550774955)) (node (lf 65426780905495) (lf 6272586621870053474326) (lf 65426780905495) (lf 65426780905495)) (lf 3440955)) (node (node (lf 10805715081) (lf 5771788328) (lf 10805715081) (lf 10805715081)) (node (lf 34638307581975) (lf 125351037239382) (lf 34638307581975) (lf 34638307581975)) (node (lf 127558718603460) (lf 8781532972581023940640) (lf 127558718603460) (lf 127558718603460)) (lf 3424627)) (node (node (lf 120407194837147) (lf 7084387488397454164012) (lf 120407194837147) (lf 120407194837147)) (node (lf 96111964126363120197550110) (lf 7453160220494521352200) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1007715) (lf 7674737351848366751806) (lf 1007715) (lf 1007715)) (lf 125353654517800)) (node (node (lf 10625756967207516209168) (lf 119852807815220) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 44535120437257) (lf 8781316788803793485836) (lf 44535120437257) (lf 44535120437257)) (lf 3326217) (lf 1026926274868150283)))) (node (node (node (node (lf 1204357) (lf 9060483158) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 125352379449396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13960249484) (lf 891813890684928012) (lf 13960249484) (lf 13960249484)) (lf 3293463)) (node (node (lf 95118293082253) (lf 8412553052910864777244) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 105558888218688) (lf 1433647) (lf 1433647)) (node (lf 6510321693) (lf 8781532967083465801750) (lf 6510321693) (lf 6510321693)) (lf 3293511)) (node (node (lf 29139004465171) (lf 105559559241768) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651826838) (lf 126451891093600) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135805726941383) (lf 882806693175001126) (lf 135805726941383) (lf 135805726941383)) (lf 3383707)) (node (node (lf 51129237020685) (lf 981879282807259180) (lf 51129237020685) (lf 51129237020685)) (node (lf 141300197744825) (lf 7010510420318724866056) (lf 141300197744825) (lf 141300197744825)) (lf 8121147447) (lf 9060286516))) (node (node (node (lf 2483101701) (lf 8053850123) (lf 2483101701) (lf 2483101701)) (node (lf 125355869642884) (lf 981884780365283382) (lf 125355869642884) (lf 125355869642884)) (node (lf 13893198023) (lf 7453178241490100633620) (lf 13893198023) (lf 13893198023)) (lf 3211559)) (node (node (lf 1187975) (lf 1026906483659030556) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 105561170116672) (lf 16040583343) (lf 16040583343)) (node (lf 53332690051105) (lf 828755800259641370) (lf 53332690051105) (lf 53332690051105)) (lf 3391835)) (node (node (lf 84023517546408279781031942) (lf 119854821228584) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015911211163) (lf 108864000188486) (lf 105015911211163) (lf 105015911211163)) (node (lf 16040878251) (lf 8191291208715307974694) (lf 16040878251) (lf 16040878251)) (lf 85770966990876)) (node (node (lf 2214846487) (lf 1026915281496997932) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 7305766411889671651336) (lf 1613893) (lf 1613893)) (lf 1007725) (lf 8456142859))) (node (node (node (lf 7231862348606289805445) (lf 85768349745180) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8486322024707295297670) (lf 8486529194683838267446) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107586579) (lf 127555698065428) (lf 6107586579) (lf 6107586579)) (lf 3260721)) (node (node (lf 2214731789) (lf 837764092583575592) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 119855223881800) (lf 3959873587) (lf 3959873587)) (node (lf 1859779) (lf 7305676353091263610912) (lf 1859779) (lf 1859779)) (lf 3408231)) (node (node (lf 1319049) (lf 1026915279751774252) (lf 1319049) (lf 1319049)) (node (lf 35738356244511) (lf 7305577260705321746440) (lf 35738356244511) (lf 35738356244511)) (node (lf 16040911055) (lf 127556503666756) (lf 16040911055) (lf 16040911055)) (lf 85769960259595)) (node (node (lf 12819095703) (lf 1035930175722176564) (lf 12819095703) (lf 12819095703)) (node (lf 56630687899719) (lf 5903624713299868942348) (lf 56630687899719) (lf 56630687899719)) (lf 3293443) (lf 102263910301754))) (node (node (node (lf 79174032212100) (lf 981870486713958428) (lf 79174032212100) (lf 79174032212100)) (node (lf 1417261) (lf 981886979388653626) (lf 1417261) (lf 1417261)) (node (lf 52233044189211) (lf 7674566193072293806102) (lf 52233044189211) (lf 52233044189211)) (lf 3277119)) (node (node (lf 1204243) (lf 8053489704) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 125352782102614) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892455) (lf 8781541979780278698016) (lf 1892455) (lf 1892455)) (lf 3408249)) (node (node (lf 120407194820755) (lf 8412553061706957799468) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691405471) (lf 6125012661583527231496) (lf 106115691405471) (lf 106115691405471)) (node (lf 679987) (lf 8191291225207982391364) (lf 679987) (lf 679987)) (lf 94561490010123)) (node (node (lf 10805813393) (lf 8053653556) (lf 10805813393) (lf 10805813393)) (node (lf 1486237360290619402) (lf 6272586616372495335436) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 3260685) (lf 105562176995392))))) (node (node (node (node (node (lf 548869) (lf 9328836680) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 8053768244) (lf 2617548835) (lf 2617548835)) (node (lf 1663171) (lf 7674566187574735667212) (lf 1663171) (lf 1663171)) (lf 3260687)) (node (node (lf 614411) (lf 85770363109404) (lf 614411) (lf 614411)) (node (lf 7315234829) (lf 8412697184591615311930) (lf 7315234829) (lf 7315234829)) (node (lf 104576584825608357357895706) (lf 8191102048734865047574) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3440961)) (node (node (lf 1812127763) (lf 1026920777309929512) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669479) (lf 1035947767908532314) (lf 135802102669479) (lf 135802102669479)) (node (lf 131407277777123) (lf 828753601907441700) (lf 131407277777123) (lf 131407277777123)) (lf 3539321)) (node (node (lf 8043618172539944263818) (lf 864785692898099244) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 864796144299327662) (lf 6051252706886319079432) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1859795) (lf 1044957172628963398) (lf 1859795) (lf 1859795)) (lf 981879282806915083))) (node (node (node (lf 1335431) (lf 119853210615815) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 837769591081353270) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449747535) (lf 8781532961585907662860) (lf 7449747535) (lf 7449747535)) (lf 3277083)) (node (node (lf 11610988677) (lf 8043645193033766928412) (lf 11610988677) (lf 11610988677)) (node (lf 3154468903) (lf 105561169920064) (lf 3154468903) (lf 3154468903)) (node (lf 69825498701911) (lf 7674755344256643710998) (lf 69825498701911) (lf 69825498701911)) (lf 3244363)) (node (node (lf 10537312403) (lf 119852807815208) (lf 10537312403) (lf 10537312403)) (node (lf 34638576050203) (lf 126452293894246) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076870068535266394278) (lf 127555698212902) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539327)) (node (node (lf 88521223397517) (lf 981879283209945132) (lf 88521223397517) (lf 88521223397517)) (node (lf 4765294659) (lf 8191102041038283653128) (lf 4765294659) (lf 4765294659)) (lf 7986798647) (lf 119852807651339))) (node (node (node (lf 2483200005) (lf 126451891093515) (lf 2483200005) (lf 2483200005)) (node (lf 30239724199971) (lf 100062001283126) (lf 30239724199971) (lf 30239724199971)) (node (lf 16040845519) (lf 7305649324896429572116) (lf 16040845519) (lf 16040845519)) (lf 3162411)) (node (node (lf 1433739) (lf 981870488727535644) (lf 1433739) (lf 1433739)) (node (lf 4362444841) (lf 1035933475465379904) (lf 4362444841) (lf 4362444841)) (node (lf 1585320401457250336) (lf 936849887898239002) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3375457)) (node (node (lf 1237141) (lf 125352379449384) (lf 1237141) (lf 1237141)) (node (lf 846779546229620890) (lf 5903588682303826657288) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15973564586) (lf 127555698245674) (lf 15973564586) (lf 15973564586)) (lf 819740897712504839)) (node (node (lf 6375596059) (lf 100060390408244) (lf 6375596059) (lf 6375596059)) (node (lf 15369543875) (lf 1044942874816839688) (lf 15369543875) (lf 15369543875)) (lf 2097340) (lf 100064618610742))) (node (node (node (lf 581639) (lf 6715389547731715719196) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 864793387868880954) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 7674737328758622568468) (lf 14698569875) (lf 14698569875)) (lf 3473717)) (node (node (lf 5435957257) (lf 94564442800168) (lf 5435957257) (lf 5435957257)) (node (lf 12550824083) (lf 1035953265466703944) (lf 12550824083) (lf 12550824083)) (node (lf 13134604257418382426180) (lf 7231979448788838760480) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3375473)) (node (node (lf 32437673631771) (lf 7084369473998944649260) (lf 32437673631771) (lf 32437673631771)) (node (lf 69823350956063) (lf 5903633718300100444168) (lf 69823350956063) (lf 69823350956063)) (node (lf 909393) (lf 1071965575314260038) (lf 909393) (lf 909393)) (lf 105557411561483)) (node (node (lf 53330676293661) (lf 981890277923356724) (lf 53330676293661) (lf 53330676293661)) (node (lf 113263053914246) (lf 7010429357724455305228) (lf 113263053914246) (lf 113263053914246)) (lf 3547567) (lf 102263037575179)))) (node (node (node (node (lf 548875) (lf 125351037042699) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 1035947767908483124) (lf 11476967587) (lf 11476967587)) (node (lf 14027415749) (lf 1044925282898968588) (lf 14027415749) (lf 14027415749)) (lf 3195157)) (node (node (lf 1663115) (lf 8043600157037493141532) (lf 1663115) (lf 1663115)) (node (lf 103915460059277) (lf 1035930175722487866) (lf 103915460059277) (lf 103915460059277)) (node (lf 122610245001371) (lf 936849887629803542) (lf 122610245001371) (lf 122610245001371)) (lf 3195205)) (node (node (lf 10403111059) (lf 981886979388424232) (lf 10403111059) (lf 10403111059)) (node (lf 100617327796375) (lf 1026940569861783642) (lf 100617327796375) (lf 100617327796375)) (node (lf 131407277777095) (lf 1044928583044513828) (lf 131407277777095) (lf 131407277777095)) (lf 3391869)) (node (node (lf 18143888236565) (lf 864785694911365164) (lf 18143888236565) (lf 18143888236565)) (node (lf 860289795624386718) (lf 7305631303900850290696) (lf 860289795624386718) (lf 860289795624386718)) (lf 991349) (lf 94567329103916))) (node (node (node (lf 1335443) (lf 119854821228555) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 837769594705231926) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989319) (lf 1044949472155140108) (lf 6375989319) (lf 6375989319)) (lf 3522845)) (node (node (lf 385041) (lf 864776898415689756) (lf 385041) (lf 385041)) (node (lf 7449468967) (lf 1026926274868330560) (lf 7449468967) (lf 7449468967)) (node (lf 14967062734) (lf 6272613645666841002010) (lf 14967062734) (lf 14967062734)) (lf 3244369)) (node (node (lf 10537312389) (lf 8456306728) (lf 10537312389) (lf 10537312389)) (node (lf 11585104749883086422042) (lf 101164197568520) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9076870067985174806694) (lf 7305793449980110340134) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 100064618266635)) (node (node (lf 720662262378037388) (lf 981879285223211052) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624713411) (lf 882806691161735176) (lf 13624713411) (lf 13624713411)) (lf 206716307161204) (lf 9328918580))) (node (node (node (lf 13221568645) (lf 774704900767809564) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 981884780768084022) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12396644407632502259728) (lf 7305658332095684329492) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3309867)) (node (node (lf 1695879) (lf 85770363469852) (lf 1695879) (lf 1695879)) (node (lf 532521) (lf 125351037157448) (lf 532521) (lf 532521)) (node (lf 6778806339) (lf 7674737332057157451802) (lf 6778806339) (lf 6778806339)) (lf 3514795)) (node (node (lf 12416376969) (lf 819749693805723692) (lf 12416376969) (lf 12416376969)) (node (lf 12685107357) (lf 7453115184498247565320) (lf 12685107357) (lf 12685107357)) (node (lf 7315693613) (lf 891817192172601406) (lf 7315693613) (lf 7315693613)) (lf 85766739034123)) (node (node (lf 10805829787) (lf 1035927976698888244) (lf 10805829787) (lf 10805829787)) (node (lf 15369543813) (lf 7674755336560062316552) (lf 15369543813) (lf 15369543813)) (lf 14093884496544902398014) (lf 864793387331960843))) (node (node (node (lf 1630343) (lf 774704904257503260) (lf 1630343) (lf 1630343)) (node (lf 11745468587) (lf 864793391090106426) (lf 11745468587) (lf 11745468587)) (node (lf 47834326425623) (lf 7674755343157132083220) (lf 47834326425623) (lf 47834326425623)) (lf 3522871)) (node (node (lf 9731940489) (lf 94566456066088) (lf 9731940489) (lf 9731940489)) (node (lf 11363716796102272647188) (lf 8456699976) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 128108474425509) (lf 7305793446681575456800) (lf 128108474425509) (lf 128108474425509)) (lf 3482023)) (node (node (lf 85232590831888008332066826) (lf 8412535047308448284716) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823216705567) (lf 828744803935240200) (lf 69823216705567) (lf 69823216705567)) (node (lf 974947) (lf 7305793463174249873470) (lf 974947) (lf 974947)) (lf 119852807553035)) (node (node (lf 10625756967207516225564) (lf 105561169854516) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 44535120453701) (lf 7674512144379207122956) (lf 44535120453701) (lf 44535120453701)) (lf 3227913) (lf 105558888153099)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9329115208) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 126450683084852) (lf 12013854883) (lf 12013854883)) (node (lf 13960298692) (lf 7305676342096147333132) (lf 13960298692) (lf 13960298692)) (lf 3211543)) (node (node (lf 9887652990688889487364) (lf 837755297430192156) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103365704237196) (lf 1026922978078392378) (lf 103365704237196) (lf 103365704237196)) (node (lf 120410617757850) (lf 8191210135125922136086) (lf 120410617757850) (lf 120410617757850)) (lf 3211591)) (node (node (lf 14161240211) (lf 102263037575208) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 1035953265466703968) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 128108608413863) (lf 1044957170347261988) (lf 128108608413863) (lf 128108608413863)) (lf 3506557)) (node (node (lf 51129237069845) (lf 1026915279751938092) (lf 51129237069845) (lf 51129237069845)) (node (lf 106115691421881) (lf 828752500516749320) (lf 106115691421881) (lf 106115691421881)) (lf 8523817079) (lf 102258474123275))) (node (node (node (lf 1089541) (lf 125351037239307) (lf 1089541) (lf 1089541)) (node (lf 1026915284114751620) (lf 8412580088802280210486) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027448519) (lf 7674521155976508391444) (lf 14027448519) (lf 14027448519)) (lf 3277089)) (node (node (lf 647215) (lf 85769960620060) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 8486484164185122619456) (lf 16040452267) (lf 16040452267)) (node (lf 14966964382) (lf 6272640667264605274138) (lf 14966964382) (lf 14966964382)) (lf 3424599)) (node (node (lf 10256632915856606773254) (lf 8456421416) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 103916399583387) (lf 127554355683364) (lf 103916399583387) (lf 103916399583387)) (node (lf 15638249700) (lf 8191246172719034187814) (lf 15638249700) (lf 15638249700)) (lf 9060483083)) (node (node (lf 846764701413179532) (lf 94566456492076) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 14161600707) (lf 127555697967112) (lf 14161600707) (lf 14161600707)) (lf 1040507) (lf 8053489675))) (node (node (node (lf 11074183301) (lf 85766739132444) (lf 11074183301) (lf 11074183301)) (node (lf 1035923583015338118) (lf 1026920777310273590) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5839151171) (lf 882806691967041556) (lf 5839151171) (lf 5839151171)) (lf 3522861)) (node (node (lf 7600842271574581133446) (lf 1035913684256079900) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3691421747) (lf 119853210615880) (lf 3691421747) (lf 3691421747)) (node (lf 15369789603) (lf 7305658338692754096160) (lf 15369789603) (lf 15369789603)) (lf 3457381)) (node (node (lf 1220745) (lf 94563771777068) (lf 1220745) (lf 1220745)) (node (lf 1564735) (lf 5903624711100845686792) (lf 1564735) (lf 1564735)) (node (lf 8523735119) (lf 891820490707484740) (lf 8523735119) (lf 8523735119)) (lf 1026906483658555399)) (node (node (lf 10671579287) (lf 102259413696564) (lf 10671579287) (lf 10671579287)) (node (lf 56629748359235) (lf 8781650052977196253192) (lf 56629748359235) (lf 56629748359235)) (lf 3195139) (lf 102260353220619))) (node (node (node (lf 9740205138888510980100) (lf 864776894657495068) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12550791339) (lf 1026922976333332538) (lf 12550791339) (lf 12550791339)) (node (lf 12618104422856248672326) (lf 7305604289999667413014) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3473723)) (node (node (lf 14026940553) (lf 119852807651368) (lf 14026940553) (lf 14026940553)) (node (lf 11437512784544503578662) (lf 8053850198) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 127558718603428) (lf 7674737335355692335136) (lf 127558718603428) (lf 127558718603428)) (lf 3506547)) (node (node (lf 102814874558611) (lf 837764094462738476) (lf 102814874558611) (lf 102814874558611)) (node (lf 96114251522628260181950494) (lf 7674521149379438624776) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1007667) (lf 1044943977952362558) (lf 1007667) (lf 1007667)) (lf 8053391367)) (node (node (lf 10805829789) (lf 6443040820) (lf 10805829789) (lf 10805829789)) (node (lf 1477220814650114056) (lf 7305586270103599759372) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 3178765) (lf 1035933476472012864)))) (node (node (node (node (lf 1335429) (lf 126452897726550) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 125352782102580) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 936849886958714892) (lf 1695823) (lf 1695823)) (lf 3326231)) (node (node (lf 10537279629) (lf 837755300651417628) (lf 10537279629) (lf 10537279629)) (node (lf 385067) (lf 981890277923422272) (lf 385067) (lf 385067)) (node (lf 1826911) (lf 7453376400973216923670) (lf 1826911) (lf 1826911)) (lf 3342663)) (node (node (lf 10182836931262867980292) (lf 1026926274868150312) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653868811560468630) (lf 8456700000) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135805726941351) (lf 891813892429758502) (lf 135805726941351) (lf 135805726941351)) (lf 3408255)) (node (node (lf 10478164982626875818004) (lf 94564443144236) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 141300197744801) (lf 7231871349203642138632) (lf 141300197744801) (lf 141300197744801)) (lf 8523800679) (lf 9328721972))) (node (node (node (lf 4630585349) (lf 9060728928) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 100062001168438) (lf 1368103) (lf 1368103)) (node (lf 14966972619) (lf 7231844334202947633172) (lf 14966972619) (lf 14966972619)) (lf 3227943)) (node (node (lf 1302673) (lf 85769960734748) (lf 1302673) (lf 1302673)) (node (lf 3154485289) (lf 105561572769856) (lf 3154485289) (lf 3154485289)) (node (lf 53332689952801) (lf 7453250302382673575962) (lf 53332689952801) (lf 53332689952801)) (lf 3440987)) (node (node (lf 12282159251) (lf 119855223881768) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 15570763899) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040681643) (lf 1044949473899970598) (lf 16040681643) (lf 16040681643)) (lf 774704906874748956)) (node (node (lf 4228128799) (lf 1035922480349102124) (lf 4228128799) (lf 4228128799)) (node (lf 1459205866317692932) (lf 7674701293364533772296) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 1007709) (lf 864791188308672523))) (node (node (node (lf 1105927) (lf 1026906483658653724) (lf 1105927) (lf 1105927)) (node (lf 2751782949) (lf 1026920778652483638) (lf 2751782949) (lf 2751782949)) (node (lf 1794259) (lf 7305793440084505690132) (lf 1794259) (lf 1794259)) (lf 3309873)) (node (node (lf 139277) (lf 864785690750451752) (lf 139277) (lf 139277)) (node (lf 12550856883) (lf 125351037239368) (lf 12550856883) (lf 12550856883)) (node (lf 1859747) (lf 882806692772347936) (lf 1859747) (lf 1859747)) (lf 3424615)) (node (node (lf 1515681) (lf 1035922479140732972) (lf 1515681) (lf 1515681)) (node (lf 69823350956091) (lf 7674512142180183867400) (lf 69823350956091) (lf 69823350956091)) (node (lf 16040911023) (lf 1071964475802632260) (lf 16040911023) (lf 16040911023)) (lf 85770967695388)) (node (node (lf 14966579351) (lf 102262634922036) (lf 14966579351) (lf 14966579351)) (node (lf 98530627489893313900199942) (lf 6051198665889813790732) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3318163) (lf 1026922976333217803))) (node (node (node (lf 1138699) (lf 85768349843484) (lf 1138699) (lf 1138699)) (node (lf 3020251173) (lf 102261024538682) (lf 3020251173) (lf 3020251173)) (node (lf 51133398278171) (lf 7674584207470803320854) (lf 51133398278171) (lf 51133398278171)) (lf 3309887)) (node (node (lf 1543675923) (lf 8456142888) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 126451891093590) (lf 105015777091751) (lf 105015777091751)) (node (lf 61029808365639) (lf 7674755349754201849888) (lf 61029808365639) (lf 61029808365639)) (lf 3424633)) (node (node (lf 120409073901723) (lf 837764097147093036) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691372703) (lf 6272586614173472079880) (lf 106115691372703) (lf 106115691372703)) (node (lf 111830139851395718072385586) (lf 1044949475913236548) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 819749693805658123)) (node (node (lf 12953329821) (lf 8456306740) (lf 12953329821) (lf 12953329821)) (node (lf 12175256455500754599946) (lf 7231817308207136849932) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3326221) (lf 105561572507659))))))
set_option maxRecDepth 524288 in
private def p25807 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x97212cc06d04b1095e036825684b701b412d427b811a09ea6d1c08d1b4505160358144815702240554d938116364a0c2c08b0309060e04581828313022c0c443e980de0fa21f5c06f07d536e61da8db89d6f03dc71c4d8b80da362a72cc2bd1cb1183e2f6870b0c1e048273fce7f00e93ad613e82329d67020c080818f02d93ac626e80348cab1bbc32a4e4b81ca392a757c2a301d20e4c1694ead818215821f6c06f07d919fe0ea84b68c9b0d341a246278c9a189a1d1c6c50cfd0e861d185c507413aae253899c8d531a0435446218e121882321c43b0831177600b85dd0c853aa607f81368c0f083411b40b98c0e02e2747c43901ad17862f080968c3322241b188948c271b8c309460580c202e403086050df2186474781369d4f02147294ea58d2a17aa2efc061010e177c74a4ea387560ffa716ce2d017138361538e0c8d4b1c2c3524ea180c23a82717c0b91c5e04e2750c077000e0f7a74fc3f5089d3a6e0e280831d353a7617a8e169d37041c17a8e529d3300e404b4e95884201841d58e949d2f018474ac3f307c13a4e05c86050bde01e2305c60b01713a4603081389d1f0bcc12a4e8d8bde1aba745c3c709f1180630080b8847b08f412546f38e221bcc2bf4e8980c2098401e80748cb717bc32d4e879c1601ea71dc0e304c60a8470bc0611c761b1432182490022001470b4e3b80c217cc30e8e3a9c5b38b4126467d8dc619f270cc0b91c3207ca70ec017017238742eb464f8d8a193a348c6f90d213a1611c820f052d1a7e340869e8bc3178405c4e8380a60a34740c20f0465180e30180b8896702e422784b30c0139fe72a81ea9c4708347114e7d80ae395a73dc06101b6024c03b8e798bde17ea134c32704d139de24c84550942121273ac4a1163539ce04282689ccb163c73246738e2219ca30ac6150e1218340904e7180c2038c0de81eb026e38c431a464d8dc61932737c6b30d0217fa1f3c06f086e0eb41f34e6d8b2e128c3374e6b8dfe1a1a2eec6c50bb916c62d88e698b861bf4388870e9ccf0f2c27c4e658b2e16c2731c71f0d7b1c4435e46ff8e021bfa304c609017139862c982d905d9173e2d084a70b9d397e16c82ea9cbb07641c74e5b85ba0dac195471b8e3a1c6c6fe46718b1e0b6419586710e3a1bec2d84e598876035a72bc20d0465382605f80c51c1139462c982d91ca1192613580b91c3a1922323c7090c8d18fe37c863e9cab18d42f7c6f90bdd392e03282631c95394e03180b91c5e04f2728c2eb1bce0caa727c71d0ce139362c982eb1bf616c2725c03b00e917e638585f89b4b15fc2e18da50de139262f485ce9c830214032820b1c8209ac723c63d1c8b1c2c3244e2d9c5a18fa715c0651c8118ee0dd8191017202542f0c6010e1217da2efc69f0172178430545d58c76190c2ea85df0bd61a747154e438c0a02e2715ce2b00f11a6637c86989c83082c1254e3f875611c41f24e3d820e176a71dc075000604da71cc04d00f938de0478e35886a035a719ce2f0171176e2ed80b89c631be430c4e2f8c3238b637c86048bb7176c303465f8bbe197a715c00707c138a638486149c4f018c01e80e31c4b01d4705c0b91c1617aa711c2b900da0bfc12a461b8dc6189a2edc5db0c3604da709ce130c7538860e181369c3f1c2431d46238e16188a34ac7090d29387638586029c3718c40f64e199c1618c20c3c08b030d190630d86e30c81385e09b80751c2b1854709c7090bd53846385860e9c1f177c321423d8c8602e42ef8608846b08d400f823c8317022c0c54e0d841609220c5c10f0315196616980b90cb2382e38486009c13014405546ed80da0ae410682548bcb17943764e078b362692702c5970b9a365e6cb85ae9c0701bc1d683e89c03008401982329b5f013c6d74dff8b9a17a638d85e90e1b1c342e14d998116062a1c4c5971b310e1e1c480d1070d19be2268dd28bcf179c3374de79bce19c26eec3531bb937f62cb86649bc337843384dfb8dfa198e38886629bf316941ee84769bef07846f7838a9beb084c01a4df38b46173a6f8c39505f21a0c335c71d0cd537be06a84b69bdb079c1ca4deb825606c2332c5b70b9d178e33283950bc61a1a6f4c71b1bcf1c743304de585da36ee2e18dbb0cc91bd637a857e8d771c7435d4de38d76378638e86fa8d6b1c7435a4ddf8e0219926eec201013e06ca6edc2b504f537661e584169baf102420b4dd58b6e172c2b5871b0e3a1b9a6e9c5af1ba3130c37f87010d95373e2d1836305ed0846108820f068d0a2e107828b04f537361a683469b9702fc06184b08cf71c2433d4dc980de0f9a6e3c69b1b8b1b8c30d45098a12144c2c64dc38192033c01a4dc18a9636fe2c884ed1b7b170c36a8dbb8e021c4a109c211042616326dcc06f087a0f9a6dbc44701ad36d60ea84b09b6702f406582029b6310e4228407d80d201f2259c7090d5512be25980d3095d36be03480f700f936b60ea8dab887212d26d4c43707cd369e1aa85c69b4b1c743864da3842a09ea6d0c58f0b6213a46cfc6fd0da71c443694d9d893212126cdc58f0b2e16dc29785511b3316c42e68d978df6365638e871a9b27045c0c245b58b1e16d22d9c58f0b3a16ca6c8c46108c600d26c7c58f0b6615cc1754d8d8b760b741ac83289b170854159825c9b1312642dc84a108aa120a2d7c58f0b5d) (q (ReplayFast.packedGroup 6 0x128c409c499098918b631686fd1ed118b67b688410a961af4369862d1096165c0408839104211b41de84e70b5e132c38185e5102614c4226856b0aa2150c209840f185d20864258083010e114c22f88211059122e255848a9edb3db441c4f8788be11b2196c35f06593db67b486fd0d7a18b47b64f818b2e134c20484911f02150a7b6cf871eda3e127c3c499105a117c7c2c3cb08d93e0e25384c49f03154424f85ca8eb70b5c1b182f88c5b04ac3ad862d093a20e2410c48b095620827bfc2751b993df624f84929ef7165c2c785b70b613de626985429eef102424b4f75881212427b9c6c9098518b608d8083010204ac3ad81a30c5a1bfc7b44f7182f6124a7b7c4a3090d3db6041808708a6117c244882c9ed71c142d74f699cca212a7b3c3bd09cd3d96097846c9ec7135c26a80349e9312747a44f6188123d7e22f84909ebb05ec7adc45f09253d6673583949eaf0d342e34f5584ea15127a9c5c30ada16ba7a8c70d05b2393c1974f4f8696171a7a6c27506813d2e16c832e9e93020c04081a183ce06827a3ce770d7e3d1637f85ae86630b741b583309cbb0ad419e8e5c8d3b019434e86991c1e3d0e721800d04953d06043842d0c013cfe04480f101ad3cf600e82329e77070c0e381c5192d3ce62fc86969d4b0f847528078891b110c0e7848d09613cde0ea80f91d1d3cd603184710e32371c09e4f338082018c06e8f2f0e2a3cc671485f69e5f06640494f2d85460e4c1ba4f2b89b2150a794c2a3072618241d183749e3b037c78e4f2781be01142f04f25807e0fc41f08f239d4a01da790c1d7021e060a778c0931de207b2027c04f00f938fe0e482f5026d048e1318e3f054e082c01d8e4b01fe17ac2f68e1f0c8e3844706826d05ea1be40914f1f81c23c760228096830f060c0c3811709213ac626f8eb09e3711ec2584f19887212da78bc45f092d0ee61dc83b70b193c56709824a9e2710dc1f64f118dbe1afc2414f0f85e60e32786c2071d12384c1244f0b832207aa784c4250c013c1e03581dd01ad3c1601c83f500ee3c0e73c80949e03134c27a4efb87160e341a78efa9dff12643784efd871a3bee16f834686fb0df406b4db783c236da77cc5611def13642a44ef5874e0f7a72cc1dd00d63962779c1ed012a3bc62fc86329ddf111c7664db7857a36da776c44307d53bae26985489dd313642954e8d9d1a113a72ace5503d93b9e1d684431b913b9616c83289dc70bcc1c24ee1807201d276fc1390c82093a76ec4f30a753b6e24b84b885230a442e34ed989fa14e276bc39d0b8d3b561d68dc89da7180430585eb0d3e01e400383de9da3048409c8e290c193b3e238813c9c37180470d4ecd857a1582748ce911c853a8e75181ec9d970eb41f64ec9804e08ca763c21304753b162f780789d87392c307c03b0c1d3b061d383e09d7f152c3514ebd857a0e2a754c6ab089d3a8e74886348aff1ae42bf4e9f864a0e441c24e3b812638ec2fd4e9b8bde01ea74cc60f00e93a5e2fd8e918c22048273dc5c31cb71a241ca43b387660ec42c64e51838e1802724c0751c2a3882720c2bd071938fe072829f007a09fc104826b0c9638ee2f78074863b1c4c36684c2862f0c5c2c2831c8c0b01b430245e18102178211ec065047938b60328e2c9c4f16dc72446718b3a19c231dc0dd0c75177e21485de8bab019c2ea4e05837a389a134c08504d137ce0738e9e9b3b021c751471d855a3a6a38cc42b1c7d1c5e0408e7a871316dc1c44715837a3aa2388c1bd1d211c3e0de8e3a8e17108c74b470981023a62380c2a71c811be62dd8e508deb16ec72d46ef80ae08ca372c5b71c091b8e2db8df280f3018403c407580c201d203bc06100ed01ee030807a891716e424544878b72121a241c5b9090513ae2c884ea82db020c0b6424980ca092204bc081012d026e040809a84d70214135416f810605ba0b8c08302e10f8603383e08127020404943fb810e0fea1efc06707bd0f9603383e487c7019c1f1424f80ca093a125c06504950936032824c827b018c09e413980c604e209dc063027504de031813687fb021c1fe40958102025204cc08101310bbe2c982ee85db164c17642f18b260bc2175c59305d509b6042826c87ff021c1ff45cb8b6e172a194c5bb065112262dc8488890b16e424246e18b723672198c5bb06610cbe2dd832e865b16ec196432b8b760caa2e6c5b70b9913b62c884ec89cf164427344e98b2213a236fc7010de91b5638086de8d6f1c0435b466d8e0219b2367c7010da91a8e388870e8ca31c44328462b8e2218aa00bc6f9002d184637c86108c031c2430045d38e12174a345c7090d451a2634586888cf31a2c33c46698d1619a232bc68b0cad18be345862e8d9b1b3c36646c18d9e1b0235cc6cf0d711a8636786a08db71bbc37046d78dde1b5a2ecc71d0bb11ace38e86da8d031a0435946938d021a4a362c6c50dc918de37186368baf1c2c2eb468f8e161a3a2e1c7190b851c4e38b85c28e1f1c3c2e146f78e2a170a378c7130b8515fe37b857e8bb31bc42bf40178bb2005a2ebc5d7002d174e2e980169cff038c0308e7e9d770c9c0e282a906e938360328e0c9c43041c0318e209d6706ec7594e5f8b26397a73bc5b91ced173e2db85ce9bb702346ed428b811a0a2a6d4c06f1b513ae607c8db084ab01b412a425d80da) (ReplayFast.packedGroup 6 0xf6c5f7841318de021c02f908c87b7410c06d803900da314402f8019004e098c15083db0bc2312413e84f3046d311e06780bd18e130d603480cf017a424a5b1c3cb16ba0fcc034853b16c52d762bc806f208611ac633806f00d22d74635909d00d630d40e5842501ce01b4627805f18ca390c2f7853b09e63a24623509f840e092284ec06d00de0a846274c6580de02040438beb08263192281c5530a05426e2a983631f95426606580251b320d3c0c250958b3616ba846c0e504c60a843008e2f0bd6000c03a505588e24152843c20b0479199e33384eca10b0a9c715505f84c6417a38dc71b1cc9420e1a6818287b70a8410382850bc2025c1ed85fb0c7e092a7f2c25f1be12e66036806905420a7c5cc4cf19fca3982677ccef07e633c22bcc57908d615e48429083019e02f40349087175e0fbc846508782b215e2841c46b07e6033c05e806f08a205648415085a12a15e484380cf017a01bc0ac90612109425e1aa8788a12b15e4037806902b22ec2843c46b0af1414e2b982ec96c31bf433190068af3421c5b0806f00d22d748218c6710761cdc1fa80e720ca01b4627805f0796207441a859b0b5e1bf437d86d30d6a15e423b84eb08ae116401e82071f563a225b0c0cf017a2d841f98c7116c2421c8219052a11f098c3b8505387e20fcc6309053208a3122829c06d18a209843b84b6180d2414c5b05087819e02f4034844d210e423c849c45116bd424634d86991b8a390c0058138a11f113484380cf017a01a40ac908d88a22eca350c6a10e09422629d853909a213e231dc0830c75421e8448159210d422e1568e9ca113113406780bd211231c62288c708a5b198c17845298a5a16042945089889a033c05e806f211211446335089889a0fc48218c61079614ea843c44d019e02f4843845118b5421e226806f08d6410c841508588a2420e6b0908187e23562824c2632091350e1408d42a08b13cc8224cb3833241ba600cc01196606546024c018332063c600507f8b2e172a83ec4090a8541ee054841ca0f3081c6f8507786be37f27eac1c31fa941d637e90738cc60baa5abc2291cbd2d565a28b57168206445aa4b45968a2d1c0ca8b7a968b06640c78b44a0e308ac2a784eca0df3a5c04a47358e6a38ba836d06117613a9600a80051d4941ae25b8b9296f301ac0348b78972b01a45ca504d869e4132834c03f00ee0f0434785eca0cb01bc832906787e60fd462f506580de01a45adcb5d07de2d6a831c4991c4d41861f983f51aad3c961d38f24a0bf01bc0368069174209946844d0b80da01a45d282651a15417633382eaa0b70e9c1df505986ae0c7a82bc5ed0d1e0efa82ac2630ed5414e06780cb096d41462a985caa09f1a243934f9186aa3e42826c17b0361412e07f8e2ea09301b40348b9b04ca341a823c4d10a55411600c80270471410e06780bd08a13a862f8869b07e63a82796c1bf1e5937c6150823c8bab175412541c5838607146f85041855e092a762c44f1d8a1aba81fcdc307d940f622283eca077145c7ed5039854a037c7215037869e171a81ac48102e140ce0428083175a0cf45c2503181e2069c055413d839204f2817c0ef00f940b61e8805709f13e4e1a58f92a05701b412b802b01ad40a637e86d309cd409e2cc85ae85df15ec17750258812106a811c127036d408624c84a309053bde1aa80a9052d359e1b183949abf023c0468ef69773357c5dc83f11acd400e2c99002a03f2e6c68e83f11a3d407608d82ee9e2b3c5403c501b811e022c24a50199f66131280bcd950b9940562a885cca027126c7fe50118b3a3ff2807c6fd0b5d40367f282eca017022400d808d005608e414c500989d2199e36b8666a00f0b5c17650058112022c0da43898b1e0dac1c448419082170a801cdbb1cbd4006047808d0192031c77c85469fff1bf43318e5e9ffb163c2d84ffb811e022c78b4ff9803600ac11945078a0e16327fbc6f70bca15aa7fac6f70dae139a7f9c01b005608e27f8c5bb0d45179e2ce85e69fcb19a47f245e785f216bc2f387069fdf00e403b8e790e113fb636f87209fd716e43514fe98b1e16bc37e8fe78da61a8c2ba84e89fcb1c1c2d74fe38566085412b4fe19c2a04da2bcc56f0af211da7efc219043616327eec085053e18227edc20d04ad3f6603282070ba53f5e21683ab0a020f927eac1071c5d3f4e043842b0c013f4615681cd1c853f3e0ec8fcd867a060a7e5c59f0b993f260ea80d69f8f11141f54fc5841e09ea7e1cc21008231727e0c3950d0a1a1c3318d8f8dfe363a7c7c54b1f1d1c6e38d86fa9b3f13b46cf85ae9f7f17943814f239e460f7a731ce6309093ef607c80f117dd3eee24083fe9f73186c2fe80949f6f070c083816c9f6b0a047258e7901253ece36687129f63023415a80d69f5f03fc0838bda9f5b04546cc4fab8bae17b2717c0631c5d3ea61408fa7841639ca7d2c05b1f4713cc11c4fa180b600d27cfc35101420a5a7cec29f041209fc1354f9b81aa030c7ccc257003e01f2425c1d7021e051221ec43d109538ce0de8e3302753e5e0ec833d056a0e127cac33d1bb53e4e1bc82df06813e4605481b69f1f13342744f8d898a3e2e3668724908f042c0c1462d8c5a211a7c4c54b0e193db615a838c9ed3111c2b0484b876a0fb2420c62f034520e6054829a905b0b5c33482ea9043))) (q (ReplayFast.packedGroup 6 0x66404080e30076017c00c8027035e01d412086170bf23ad40494241837a038c01d80ff0e2a1c44121824107aa0f6470e47c781fe1f1c07183f3019e032c0368c15181a3a242f58e29105212dc61647c781c60fcc01d80ff03321f1c6858e988f8f392c0d7c199035d1cd61f883f3007603fc037806d00be33bc66c8d030f8e301c04080db208a334c10387351d120f547d547c78f8e411466947c780da336401d805f040e104c67f808707563eac7254735840e098404080db1d1217ac7148e1f1fb204e41eb80b304950fde09183db00d601a41fb8b6f01fe410c5d984230f8e072c238806900d62dbc0368b9b054203b439a47c787ee01a48218bb300da01ac226883b17ee1f1c18b835717912fde41d806900d62dbc0368b9b05ea2f2638d883e848f010404080ff037a31bc06e85fb0bee38c400b8601048e04da1fbc0e507b60fdc09183f100da2f247258d1c97930f6c01d83f700ea2f24822904897930fdc1ed806d1c96349a35cc3ab07f50fde2f58e290bda048c1f983db00da01ac35c8e792086323c69180ff1c7e354c5e483db02460fcc2fc803b019600942098c1f012a06340ca8db3198e0e7c1fb4bc987b6048c1f9806b191e03fc0368d230bda38442f5803b00be35a404383ab1fb2175c6888d450242063465984189053072c23881388d73048c1f883f3208635621fbcf4f0305048e1fb806f0246410c6b0844d00da423c68f412382be048a307c2850125112e6bd83f51b09048e1ed806f00d6048c63d80ff00da335c1fb80cb004a392c15085eb0c8e38a471f8ce9089606343078c0518023f3c0c18cdd064a3ea2307c3db07ee048c037844b031a01ac63d80ff00da335c72585eb1c5238fc67485f30cbe387c150826301ca02f400c80ab04fa0b4c1c88cfb00da01bc66b860f19a20a3466e8ed91c55183e06680cb1e1e3c32225c06f00d631ec07f806d1d86335a091c3db07ee00ec037806d00d6410c091844b016606f40df8c831942113472582630bd617b470f8e110242004408182490bce20ea225c3f707b601bc036806b089634d465081af1c95112e1fb83db01c600ec037806d00d611340f686350bde18447258c8303cb03fc09041af81fe183a091d04307ee0f6c07180bd00de01ac00c818d0332063c0918ca11852333c0de80ab04fa00940658183064a01ac0378ca100da34d41508e4b04c63a742f58d750c8e3f3c7d38d4a82470f6c0cc818d07ee038c03780bd00da01ac02f801907ea048c6418bf7193202ac209827d193e0a8404384211c96098c2f585f30c02197c0f282d2824700940c680cb07b60fdc1fa86b9030606640d7806f017a01b400c8123182634bc69c80ab082634cc0438421089632cc19e905f1a1234ac1518e0488973b741494123837a0f6c0c6802507ee0fd435c818f0332038c037844b0542098c74e8c231f9e048c60b444b87ee0f6c22582a1019600940c283f500de104c2478d79097e109439b882888970a840658025037a060c071806f1792112c4144bc9810a021c6a4833d04c63a746b94829837a038c02f86010bd6392a35cc18f01c601bc036806b00be300465d8c77199606f42098ccd010e108472582a11c150e162cd84770d723daa0d7d04307ee0f6c01d811b186e0e140488199191206bc5e4844d00da01bc69a82630e790e168218c3707b6046c0378385035e300461485c5889a1d521c2cc370b8a0fdc1ed8829070a113482f8770870b038c01d80cd019601bc036806b1a6a32846678d15037a063c1308e7f0e7a39241c8834f05e60bd41c28d74986f0fdc037806d035630dc6148c13089a423a73cc3db023601ac0348162986f0f6c0cc81ab19120fdc01d80cb00de00945e4844d186e060c1a683370e7e0a046a54c3780da01bc69a80cd004e0d3c1aa827b1a960664071803b1f692f260de80e31de230dc13e8bc920bd32261ed806f00d632845fb844d191106ae06580bd004a00640d5908301553226066806f00d6009c0cc8755069e0d5413d87890502322272ace791c952f2600c8ec887ef01a403783db17620fdc0af8b8f20862f24075806900de01ac5b981bd01fe04e46e2806d1742017c226844b0e6e0a8405c4c6f833231ba659c0bd00320a3405545d7810a082c2eb4c71808231be06e809498d7048430886249867066477948298032009c14882328d43037465943f7819e02f422883f68af313d4239c58708d90fde034806f17920f6c5d8806b16e6057c5c78579097e11cc08d883b07ee0ef4236845f105212ac41f457980de01a41ed811b019e032c5e5844d096220ec22f859b08da0ef41fbc5af0d420fda1edc0cf017a11442bc83db00de01a46198bb1175e0fbc5d94c3387b615e46194c6580de01a45c6cb8d17220fbc5c74c5180de01a45e68bc707de2f4a619c1591865313e1f78ba4969b2d441f78b4c989b01ac0348b7118930fbc5bb4c3380d241945af4579a08630cc1fa857900de35840ac8c66988f0bd43874c379caa01d261ac285012d30ce03783db0af2355c0ac8c5e8af30fc42bc83db186630d403690551a3930d62bc83db07e230cc036815920aa3132619c06b1916056461943db88d60f6a5b1c06d00d22e940758b8896bb1a941fd43db96c62d742bc806b07b611c48218c3687b72d8c2bc8b5d085e01b40358c35188e410c61b8c510396) (q (ReplayFast.packedGroup 6 0x1c52384c0db0e11012e025902e969f0acc6d14b4d8a0217525a4c083010a3d2a5a3c447056e035a5a2c11b08d92cc611582889657083412a4b2985be0c62423c22909d120ee017801d047120d62a584e6903b134c27b47c781ca17523c4ce1500ed1dc60268e568eab09fc75745d59d4a175239cc5a50b361684593444b87e6112a39bc5ab09a214922e2c0390b891cd610382ad049108de10782368e67076c423472f8b1a0ecc26d80348483165c12046a187520ffa307c38f071a0d2c1a345d78a1e40f22e2c0db1c750fde21f83db891e12d21ebc4dd080e150a147c275052506b602a80aa8247166426690290b5d02de2809040803301ac03480b707ee048c00c81ad02be2d9a0d6c0cf017a11441f9806b02be31f200cc06b016e048c1ed806d003200ec1f981ad208632145fc8e5518dd06b606780bd08a2038c1f9806b019e032c036805f0bae32142098ca7010e10a41d582a11c9617ac345860107fe070423d84b5195100661ed80b700d601a40d68b430332078c00c811b019e02f40db85c508a22dda0d6c069016e01ac5948b2b07b6410c5bb844d107606b43aa819b0b6a1bf42b486a2835b01a405b806b20862ddc22680a90f120b243b84019816e048c06780bd00320ef41f88451189900661fb815f00d601a405b812307b606b45b38b7100322ddc20a840f16862dd40208429075631bc2fb81ab8d160fea00cc069016e01ac0368b6b02460f6c2118b79089a03ac8228b69008e081c150828f168606ac00c8b6506aa063c3aa428f889a0f6c0cc8285212e17120d6c15f00d601b401d83f32086175c6558c85208a31fc1308c7d01c63a242f585ed0bf2387c035806d190a081c150824b07ae06b45fc81ab18f2020c0808fd8835b066430740cd8bd601d200cc0cd017a01ac034805f003206ac0558b65082606b40808b7516ce0eac0dd8e1c819b03340358069004e0214040808316da2d0c5b2828f066e09ea2ebc06b189a0fc41f98c9a88eb0fbc5e842918a9615aa120cd970b9506be1038fe4816f048c1ed83f7035e09042eb80b7084611240af806d00d20a445b18ba3089a021c034806d02be2e240de80ff004a11d409c8e2f1c620a8c5cc8635173a07b40c6818f1f9e2df223ac06900da033c0658471096e2e9a148c12307b60fdc0d782410bae02dc148844d07ee057c0d7812300d2033c065881d08e241aa148c3db02460fdc0d782410bae02dc226881d07ba11c423a812307b60fdc0d782410bae02dc226883b0e6e03ac0de842308920ef407f805f1bb220d414887c70ad207cc6cf82cf20f10a4641d82ad179102de0af8069016e1a843998bcf172203a407f81bd075610a404380cf019601a402f82a1073a0a4423886a50e5e2f42399c15f016e1a8407f80cf019601a402f8415169e2d1c0438429075606f407482a1073a0a4423886a516a61cbe78d83fe8d4301b40348ba5082a2d2205bc0ff00da01a402080b70d422e2205bc0cf017a01a402f80b708a22e42123cfb3099102de020808101fe06f406e8c6f0bf617e47188291027202dc1ea82468baf0904209840f035e01a42eb808116a2113439b45d78482104c20781af07ee057c09183db0236032c03480250bae2e445a38423172a03b439781cb03862e4c5bd848f213206dc0c2472f808201a40368b890542017c2f08285208a2e1a2ebc2410826103c0d783f702be0f6c07f8123019601b4034805f004a06f42eb8b511692108c075844d05420e743e3847103da2d4c0c68b450e5b123c0c245d7837a06bc1ed80ff024601b4034805f0082066406e8c71186617e4226829105422e921cec1bd01d238ba120d04304810a4630b87350c05090609181af048201a415083f702be31940748c51037a0f6c07f805f17ee2d345c1829107de11340f987c7010a2eac741908885230904150815f18ca03a40de80ff019601a401282911c7e0bd430e8e31074618d479681eb064a06340c7818317090a460348bc300920e9c628815f18ca06f412080ff00be2efc2eb8321073a14ec29c84d1052207ac3e38069177e2cc4041873920661cbc39686710e610a4605e8019031a02ac14884f88baf06f407f806900be1ccc3e381eb181a2dbc5d685d70c052e0e0d781231706108c5b74b8380d206bc09183f702be31941c9839117ee2d3412082a101d206f41ed80cb017a017c0128019180a0fbc2268bbb182607b40c6818f01562e0c13e81831f9e0c945d5820b1ce6193c7ee4c13837a03fc034805f0c6a1f1c718808501061c545d58b83180f0bcc7cb4c0582be31941c98241054203a40de80ff00d2017c5e18bbf074e012460386030bae2eb46028c0d80d200940c6818f1f9e2e12603c2cf0e55301607f8e9097ef048c0d7824105420fdc0af8c6501d206f41ed80ff00be020402081990f8e07b42268e9116df01a406780cb085e12dc5e847c78c6a18c471886010e6b0f6409c42439b8e0f92120c06d00d2313c5cf41afa086048c1f983f107b600ec1fb815f00da1cd407181af048234fc698824300ea4114685424387e60fc40368d3101fe033c06585eb1c521a2c41487111a7a0f541ec8413096234ec23d83fe8483017c0de80e301fe392c13182a10bd617bc7148e1f0e220f741ec8f42835f0fc41f987c7035e30948228c2e835f0fcc1f8806d035e34fc8228d30835f) (ReplayFast.packedGroup 6 0x16e42dd8a8aa18315cc33250bf84ce3b9285ec08b011a0d1a1d7c08f075d42ee0f08342a1730d8c1af8964a16f0d7c195506582f24192852c4d309ee429485ac05b09e92de60228b789e7b00bc79e43af875e00d2859c0ff0271415671d8af3094e2c222f1c5e305d51ce639c9054a1630ae412b475b8b461d6a7eac4711fa942be1af8394a15b16ac851858ca1570d7c51350a99522129c541509d807601da5cbd09d172e098c68350a7844a397a852c4d30a923a0427b50a385c2428a4d2c9b7135e12844d250a385c600d2850c2bb04ad4236032908c99cb34945da8c910e1e339284ec26504be2e6a41fc83f106612844115099976e425e1318d269bf311542558df883ef06dc0da81f71b31424e24f8240a11f02a420c50898b160c625ccc5931731420e16788f8a0a705d424b4c718b2e414a0fec1fd18e141e672f835f18dd41d616c82d7145541ae7ff8e64a0cb119c2494b018b5e39945804f658b5e39947b2505f86be1b9264dc2751ded0df61bd837c99330d8c37246678cce0baa5b8cc9b16e20fcc64c505d82f6125a82cc2850b8937ae1a78deaa0ab167c57f41318b4204c27e5cfcb0e19414e2d085a31495414611589fe9cc7168425584551cc6172a2f4c3630bd22f2263fc58f18fd41261e28e569afb35f427441318d6a365422a84ab08f219940989058a08b05ec1a15043878a11b2820d0291ced40e60b28f46a02f39bc22746e7a02e1b9a81ac5a108aa12ac7318664a06702940db46cf8d9e3e3a69ec22b1a7937a61148de89ab308ac6ac502f85ae16a436f502982ca06c27c6cf8d0cc934f669e89629d57128c7554f1782f63c5a495cd15044a24aa7f2c985044e246a7a3c59b1e8d3f6616789809fa30b2c164891a9f971aec2424fbf894e30b27dac2cf11c93ece17f83409edb0d1c7b683429f5707046cb4fa98d461c7c2e54fa79d6a3efc8134f738892127c2614f05857609522d8cf050cd20bac2bb85730b613dbe2d185cc9ed70b5c2ce82f69ecb166451140238116008c78d4f539e1a0d027a8cdc90a513d3e2e8903698fb126473b84a118f92fe621f84b68d972fe43654f439e6a284c2508a089e6b129c2518a009e5f074c0d84b958b1e2e5278dc343068a02347864f0f811602341a24f0d85ca0b9c01a4de58b263792782c7071ea53bf607984509de7128463e8d889c7b018c71e4ef183c60e826a4c12b1a913b262a98dd498f3114c2be8c7896530de45944ec5844a0baa761c4ab20fd3ad62a9856a9d5f14ac2938ea5888a3722750c4a7048131e663c846c9d33084c1194e91844a3452744c59d1a1139e611585971cf139fe35b86be986b30d42b68577201939e67328d839b421bf42bd90729afb15cc82e4bd19afa360c1f88bd0982b046c60a85b4833f12740cf4e698a9e048a653c4a3194d239e115822911cd396e6ef82ee9caf04ac2364e55961e126458c4e4b845608a44764e3b8956128c57b4e339c662c2424d88cc9c67126424e88c69ba3161c2c18dd09c57029470ac3cd0839382e705887f0936282a705c499093a21f261ac58f186937ee11488ea9bd308ac4724de78932216a580c5990b362c026f0c11b198d22a6453849911513746128852e9b8f16241a04dbd844a25026d9c3bd1689368e50c849d1109367616f83810681365e07481ae8e5f16ac3974d7b83ce359a6b9c45f1ad3016c02b846c905b164c4164d599bbe3452594c3211651354e6e88e649a97153c35148df845608a446f4ccd999a16ba6a4c1ff036d34fe3348d3e9a8b12ac57a4d3f8ae60baa67fc18519fe0d1269ec22911dd34ee25385ca8d671acc37d4d39899a16646d045a785ae169c2ec4d338456334666885b29a5708ac68ac2d705d520b641685c29a230d2c16f8379068506862c18492812318bc1a68dcd02ca068404882969a17119c0c084929a13164c2d84d039cb61c9a67fc1851df9337616f83830681335e1a081d90309334e6de84e899a30b5c83a4ccf814e0a5a666c6fd0d7a3622665c43508a122ce0b488b2998f30542d74cbb9bf616d2659c5a10956389a655cf8b098532a6250866e994f129c5784c9f879a3d92644c58f0b222872642c0191031205600c88148fd300643f444fba11213ea63fc59b0b6131f635e8f7298f705947a54c7982360bb263bc5a306c61732638c1f701ad31be6f38ee498cb0d7c7328de11dc931467308dfb1cc9313e6f485cc989b0c6c61bc1d7021e061261ac6a30de21bf46ef90530b5d30ce266854b1fe930be226856a985b167c8284c259f1e308e12f8504982f0e0c18d4c158a5a1bf2363c6bb0d8d304e0108238981b3d2c6f38e5e980b0d7c54a4bf98d6e11da5fbc05b08392d865b085b2979f0f3c11884f89793154c7e54bc380c638ca5d6c55304812eae19083169747152c2e1479d80321e725cec5971ff9067e0f3819e973316ec7a84b959cd216d25c9c5970b3a274a5c8c0e71d8919c62dd86708a07167c2814b8781ce3a825c2c08120712e0e0328fd096fb072c79a45df81ce177a423c54b108d112e224844a8087010c61a4b7b838e40d25bcc0e101292dde0208f2e891711542454b7589323dba5b7c0e11e0909a6154826896db10a46ce471980ce1c6238bc0390e2d1a8621086a096d3076c1fb4b6583b61cb25b1c04118dd2d4e1b186e296a30784720471580c6)))) (q (q (ReplayFast.packedGroup 6 0x20c5fe46938d2617fa3a6c04d09ea08e222bc2150566095200ac00f002a08f200bce31002e115c85947498576096a3a1c7430ade35f23a1cd830b5d1cfe25088128477016c11d473d8a961cd62c88fe90ade15b466947319fda19921bfc54d1cf107ee0fd837f07411c8e36d87228e531034248467d8cd2397a309c32103fe0e822ecc49b0d4516c607684250cb10ebe02d83ae8ad30a843e344c9839e022c07c8e348927018474944798a2e3b2a237c0f700d20784747439f88520eac1ef4399820206ec0b7421b84f6086c2a14377873e0e642e3430383963b3a101cb631e621c520f4c4d30a8906868788684819f166c678405f82363e1a00cc79d00be20543a6880d0032033c40c8019094e09042a881e8819f080c02f88150e9a068406780cb096e20340ac815f190a129c874801900da01ac03484a704820ddc6438cdb174e0c0c629437780de01ac280873119f2328c634830381c61c5401d87888407017c40a874d101a425437d8d950032166c2c780cf019612dc037806b05ae32142db84a70b9e09042a881e904060bd42808ca2840701bc036806b1a6e321c27f846f0bb107a6037806d03d220420d0c80d212a1bec6ca8019019e032c25b820303422062101c80d0032033c06584b71032425437d8d9500de01b403584a70b9e09046b18d2506ae154487383170f9607a626c852e834301b425381a10b9d079624e866e834f13647aa41a19922349209ec5510fa1026682790ae80bf20540d0805f03d220343f684a70ff9017e0f4881b101a07a41818583093e124c0b2805f03ce203424f85950b5e1bf433986630132129c09e875e8133160c0d390eb0131017e2c181e9093e124c40683030b2a16bc37e862b0ce611e40d0805f0991069e2c1882306be026209ec73f0ef502663a88f710fa9017e4068595059e017c252876a80bf20342d787070d120b4416782cb097612742e083950546073437e8663003201bc036806b00be02e430586030c12371433e869f0bf2383c04c81a71cc2403466382d705b60ddc39a84a71f4e04f41f18c82834f017c0e686010bd6182470780b91b8a184c036806b00d2069c0018005008e00ec68a85db04922daa0d3c1cd00de01b4035806900f2069c5b38b8f17120bd407f8ece834f203424e80cb017a01ac0348203034e07945a144c98b2a20342d787070d120e5415181cd0b06127c37e862b0ce611e438286cd0032163c034805f0992109407686010bd615a416785b11a1230d40238079165a057c59744799e921ca2181c1e9101a35fc3d041e9901a06842ca80cf019616bc37d8d950f8a1f042d584b703d21fdc61687fc83d30bcc2ca85af0e0e1a24036806b00d21d0c39e81e9072a078c67283031a5a2f043878c9683d316542d787050d9a13143af81e905e61bec35a86fd0ce6198c3bd873f106611547a38479038638843ca861706b63eda39fc5831ee21f942498e5f214e059410f87911e960d5413382928e7b16542d781e90e0a1b3426285ab05e61bec6ca85810e3609041b3835f06ca15443ca876d0f0a1d2439e8f55058e1cfa3c2c5831ee21f823b6c76d058e1e123cac5af0e0a1b3437d86b50dfa1af424c84551e8e362426184790106108471e47438b2a16bc38286cd098a16142c187bb0e861c6c1af83570f2a0d3c7b8834320721e923e0c0190f821fa42ca85af0df6365400c8b53103107a638286cd03d203b4263445981fe116423c47e983421fa23e2c1a1101216542d786fb1b2a1fb43e28b53104520262d58823175a207a401c54504ce3d2a3e8c3f90a8506860d090e5102a1d3406780cb096e20342ca806d00d601a464280190b5e090438d88090dfa1bec38282b106ae126422a8f470d7a1ad436690ed1e76362423c8477098616b43e084fd05ea177c5d3474d8032200a0d0cc850342033c06584b721ca1e7440a880d21de16dc0b28595003216bc12086fd0e0a19cc366874d0fa21f023a6c5831ee21f043a6849d0986158c74450efa1de06823f0cc2d0fc143c633990eaa1df032c0358069004a0c848768379030607fc09581628343033c06584b7034143b6036806b17552f5e0b48e768e6301bc0348bcb0a022f5a394c72916923dc439850eb85b20caa872c80d00324392874c5510481439e2808240992301ac17a8c909aff129c3dd483f87e235fa40dc80d107e129c251881aa1cb200c25388188fb319cc19447d190321bd43e847858fb23d543c250e38b760b642ec50e18cc616ec16c8c790bb13d3616e835905ed30961a68f4c8e43133438f87210da61b54612480d80322032239c47309f1437e7aa82751b8d177610385dd0e694376054841a851f0d34147404381be010a5bbc0dd16ed430e2db90c29913164c64445db80c6176a0e2c1bb03893ca60df8f28a123018c8484f23837a42ca5c3c3f5007e01da388cb8707e63714388801300063c8a6a5c5911a95436e2618f8b0cc93f9e2c88fe6a047366404f90229f6f188c7db4f599eb216ba262c1e7093a131286cc4a30dc5435e2a28b4f0a5d3bee044808f0835008e1a7808b011a03140638efb0045435626a83c909e9434e31185ec8e73165c39c451f8a3e1632868c5ab0a55118e22f84631b31433e26b822f09ed433601a81771e35432e253831ca1930c242c650c785b242da862c3cb08393bce24c8ef2a187) (q (ReplayFast.packedGroup 6 0x3e945ef4073803e096c07181b900e601d40058fe080e7018400f81b901c6096c7248e2517b60ac40ec8be6803f007c5ec814f00e5007e00f813b00e5007e0688255003e02fc03e8072827704ec27e8bf30a22145c5fa8beb086202fc0278be905e6056c5ee830517de090c5f380e917850c1621883a701d60fbc5e183e117ce1a6c0ec81e11b8a3ebc1818bf0827702fc0688f9880e703445a080731fb6449a039cbf3168201840dc80d109fa144428b851517ea2fac218807317b207740eb81d117ce2f6c5ee82b10106038c792860317d2391409d825508ae08145f182c904d104ee06580c504a20c1418781431f422f7a039cbf30a222fd428b8beb08622d04702807317e2075409d4e059682034412a820d224d04ee8948bdc80e72fac2388bf509fa06e4179813b0c3e1a7c70283e500e6003c00985db05620aac7ee8be6a263034488e8256a25f0edc236512d886210b45f5912b9b722fb2702c47107c5096e179845717c60aac04280d104aa08345ef801f04b602fc03e8b411c0a2fcc218851717d544a65a08fa5224f09945ef4bc383720ac42188bc308e22fc40ed8bdb1f5e424604185da978742445e18085001e2f8c1f284fd1fc53e965f98b4101c60344106903b1fb62fac27e851117ea10c47928fa517d1449622b808517c5448e083808303720344302512185e6095288dd0ed1681009e88e80330056009c81e8beb08e22fc42238db703c219fc88880faa1eb07740a24fdda1ea2f8a7d1c137037a057c5ee4edf841a3e8a362cd910b1911be21083a907f5090e15c80f702b62f740de911b1b5e01f42378be9003e2fc41d3825708e213f4121813a8ab713f41598be305762fd4031829d1fba1b142ad80d501a2172425b8bf0849f0e4c0f940118392018c17a8edf1c86394c31f8011049d3b7e005800d1dbd447e7778bf49d3f0a7c13f865b1d3e39ca881c471220505260e581c117b22f740a491071681362e8798d8b223b14445f94edb83c214fc76d4e2397ca388c5ef511b803602ec03e511989fa158288bc325031a060a88ac1bf05461802889c0850552390a0a5c14b17c9444621d84b69c270924709807aa21f0ed46d4430584c22f941828be09f430ecc7d0510d97ca0c145ec510b8182030c2b0510982a22f62883d0fb01da099401e80790bd61a542b38bf5088e11045f88bed073e11c40a68bd8a20b03d47de8b4121f6099401e90fca20705145ec50e7885e439c5f851018ace2fd287fc56717dd43f6073807882b7056c5f250fb87e643e60ae8b40a1ef0c145f250f588ae43ce17f8be4a10f021484350f18372070478c8bf0819b09347168e1f00020332877c25f04c62f7c5a08eb78ace3adc5f750ed82c22f923fec0ed055e098c1f987fca1cf10a42118bed17de023c2374f158002003478a50e58a1e2fca74ece9d17b142e685c8be4a177054c5f250b982962f740dd884b17b5053e0a78be49bb714041d3843107c90cce19983551bb5141e2868506a1570d5404e81b6980b301456150a794c22b141ac8a96a113422451b836b14d942261b1835f145941ce839896712ea0dac4c75073a17225cc1ac897ea09f16cc530503981c607aa7f4c34d1fd13fbe06d8fee9fdb004c1ef4fe99b9a07641a04fdf843e0a3a7dbc36b21b512d625a8ffb01ad3e9e08a81829e770d8c8554f3191e2237c48f4ee98b6e16ec53d4bc787e60fbc5e34ecf811e023404583490b16125a3ddc08901161eea766c4a106393a8e1a590bc9d270b7c85e4d43811a022c16f8dcc9803350c60e47e198021f82747c19103d91936046808b0c9939e61a5834488e70f2c2394e358062119470cc4970ebe1242456c8b1179222b26eac5c1174d226e44d8a85093a226244dc49b0932226a585c8c9093a2c2a454c8a9093a126c5594dbd83fe04ac7c84db5869a367c1388f529b3f00d40c08f1a9b0702340478eea85b7135c1178e66823b0b6c08e82ec9aff12743514d7d857a151269bc4411d9934b624f8f749a131b4c839857b09d533962478db499b723541148862997723e450a822712b5239e4738dbd136132c62a58d9e994715ec1754c978a9e2ffa648c2751f25321e34a868c990b039c5c34c838b3a3d62634c5a30b6e0dac6ff4c5389b2151261dc22920d5300e08d8cbb1cc11cce24b873309212ffe115874297fb15447fb4bc18aa215aa5d3c2290e852e3e10f8da09713134427ac3cb09e92dae2dc86f096cf087c7334b65888e10fc7954b4d83b642ea397d0a30e5d262e4c78bc9131507c625f81f096870184072829f0171196e3c882650cb52cb622f8f769067128c83f48238b3612846e9481f81fe06f4751481b92fa254411488dc90330dac16e8328902b09d41a283410b1204545b285489027154c2cf8dd490230ab412648098b0642223fec43116991fde06d80788fdb10dc1f547e98fd206540c78c028fd32ffc0cc8cb08fc31f845f547e59dd21582010cda9004201f23f0cc41032230ea3eac94711fa08ac47647cb844a089c50e4791807a1e4232ec6370cb91f1e08381388f8b041c0b747c19b96035a3ddc35303651e967ef827a8f43076419e81868f3b11ec0c2423b89e608ea32dc65b05a51e561518e188f23099403a476d8eda3ff23c2c03900ed1dee2a6854b132d1db62ce859b14751dae16e832a8ebf076c0c14751810a) (ReplayFast.packedGroup 6 0x103c5f44171804a00a400f80d90196035c21c8bee801f00bc0b88be104d20ae4890817117c209a415c90bb17b2072c38e8beb08e202dc5ed8117022a098407e802f0606187c34f82e31ca60214043800f17c62fb41f284fd04ba1504189858c85c700bc1714269827209a2171c435055f13f412b426997ce1c745f580fd21762f6413481cb08e20984729813b17ea1724412426982e22f8409c82f321762f640e5802f04b2156c12a4171a1762f640e5871d17d611c413080fd027205c45fa813b1c5d05c609c90bb17b2072c38e8beb08e209840a7c50121de005209dc085010e04ec5f140158d3a00541f240b78e3a2fac85d8bd904c2020c09c80b717e210bc7ea40b7829e2f9c0148269004a007c09c851f01ae02dc5fa82e317c242ec0b2871d17d62f64018801d02e210a421190e717da3ef45a08bdd0e1e0bcc5be4171829e2f9c0148269004a007c09c851f01ae42ec5ec81c30106018c13080fd0c06188c15782f3071e0c941828170855f020c1718be121762f640e18139055e13f41308be51c5a183e13181611681053e1718be121762f6417a814e8a3f02dc5fa90bb17b2070c041871d17d6018c130841f0882111c21d860b17da2fc45f7869f0a3d0abe05b8bf521762f640e180830e3a2fac031826102722f0c305869f055e1104223843b17da2fc45f7851f875611c428a83de855f42ec5ec82e317c21d5417a8be705e609a40b28031003a0094014801f0c1e42ec5ec801f02ca02dc5fa82690eaa0bcc1718be105ea2f9c5f282af17e204e40e182610106018c5e186030c4603f400f838f0a7e0c9428f42af80520094018801d16a20e3c1cb8f0d055e0d1a5e1d0bb17b20b8c5f0875505ea2f9c1798269016e2fd40b2871d17d600c400e80250052007c2148bed16fb14fc307c38f1e1a183a3aac26905c62f8438e8beb21762f640128029003e053c5f38755083e108c87380d71f7a2d043878bdc8eab053c5f38139016e2fd485d8bd90386020c38e8beb04c203f47298471064f3bbc5f8414f84d204e41718be1029e3812182c47b1b95053e38e8beb21762f640128029003e107c21180d717de03dc7de814f168109a609c80b717ea0b8c5f090bb17b2070c38e8beb04c203f400f80d5057a0adc5f38be305ea0c9c1348e0502e210bc23d8304816f04e438e8beb08620b8c5f090bb17b2070c041806304c2182470790ef0eaa02dc5a08629800a389221ac71d17d642ec5ec80fd004a00a400f80d90196035c5f78439086a2fc45be8bec85c704e40b28bc305c600bc3148e0485c71c745f590bb004a00a4017801f083e10c42178bf517e20aec12e80d705c604642338dca9c7f43cc12a4bc382722fcc2888bf50a162f0c38e8beb0862381685d8bd90106070c623c0fd04c2176a5e1c2f308ae151238ec0311d4a2fd401885670e392dee8728bf491bb107c6e447958ace447a3c4c33d17c511e623c8bf280f301e400282488c530bcc12c42698c520e8c32786250c7e082c17a826904920b1c75d4755827214040d78eb717bd1c766d48bee8e232fb427e843c8a47007c25b451b8a36148c2c642618e222fd4130911d04c20a7401782568e23098414e802f04aa0ac45f390f304c1147e5bd8bec8a2b0fcc88d430f8a32147a182c4b917e10abe76d8467097109861508be08297072c0e08bd902962f7212dc03307d107761c9879483a30b8c08990c8839f038c03b401fa236007c0d28bef03ba2fac06983f50285007e0d28bef003e10845f681dd037336e45f5401fa23606945f780cb003e2f840dc80830002002c5ed81d703b22f645f387891c7d06e65f981cf17ba06945f780cb03ba2fac00f8be101a607445fa850f1d962fa40dc82ad17ce07845f88b87097e3a320dcc0d303ba2fac0e88bf50a1e3b2c5f481a517de032c00f8be100ca06e472185ef170d07460d28bef019607745f5801f17c201940dc80d3055e390c2f78b870285073e0d28bef0196007c5f081b903a2073c0e9830517b1032e07380eb0195077600f8be104b62f640ee8be7055a06e40eb8bdb010606945f781d117ba03ac032830f16820fcc2118e430d320984280851517e909862ea83e104c20e9c5ef8bf31dba2fa228ac0d301a24462187c25b22110a0e1f78ef484b706945f78423003e2f840dc825b17ba03ac141847117e207840ed830597ce2f6c7d782ad05ea4242141c1a517de096c5ee842301d61c4488d425b834a2fbc211801f17c2056c0e781d503a62d045ed8bf117ce039c238871c848710bc5f5843308562fd45f68217876a175a0d2c0d3017e11420a7cc4717b9050e76a8be8827714fc5f6413981d20394065d0f917b9009e0728790803f446c065802703a22f7407181dd17ce007c06880750be6197c09c825508ae08345f1875517bd04e687b80268197009c06880cb018a00f401f8bdf17d2083412b82550b560c3c0a18fa0804f43b401340738a2e095a013cbd91682009c5ee81d317ce07545f881cf17b601cc8988bf508660ac4072912280e72f740e98be7039e2f6c00f80d301a2032c0628b33166a085c106821517be2f8c1a4832703fa2444429849d034a18bc2e18283052a2372013cb41003e038c0398bf52262083410a8bdf17c600f403a85eb0be638a432f80270eaa2f9a013c1b903b2009c7d7813880e72d048968073007a))) (q (q (ReplayFast.packedGroup 6 0x96c5f440cd80562fbc0088beb21da2d040398be104c601e40a140b580562fbc00a801117d601cc5f082a121da2d041318139016a2fa401f83f509263c540438710816b00445f583ad00222fac6e4802b17de00445f58445220101e601f83f521f900ae0088beb019a00aa035c1bd17b900ae0358bed00222fac21b801f00de01e405a8fb117c601cc5f0820b002a0a848768b4104c6003c842863d1c8a1a94136832507fa11ec0b5802a80f301ac5f6808700f200445f580cd89fa1fb203cc01500e62f8415090ed1682098c09c806100f102d65f381cd037e2fc475c8bdc80d700440dc401580222fac00a8bf5085a44aa00ac06b17e201cc5f082a1027243b45a082632176045c5f3801117d601bc00a8db680d701cc5f082a1027243b45a082632176045c5f3801117d601bc00f8425086610ac5f78bf517da0af471b4011802202d485d813a802301ac5f7801121e22f740a68bd903963ae45f8401180e62f840358bef00220a848768b4104c604e4007801f0276051417980cc80231404008413b80d62fbc09d801180222fd209dc07317c22f640358bef054204e4218814f08e2095a03cc629047901ae1e9807317c20a848768b4104c604e400f87fd00f20fcc2118bf50baa13f409d8be3011a0adc06b806b17b2090c39582608487072415a8be6827701cc5f090ed1682098c150842302720fcc2ea84fd0ffa2fd41e980790416090c5f382bd04d20ad45ec8f070116023c5ed8bed075604ec32586a704da05ac1ff42b583960c9a134c07317c2021421190ed16820fcc1508263027209860308e86848701cc5f0820b010a108c8768b4107e60a84131813900c23a1c8768b4107e601cc5f082a104c604e470981c904c101ce03982bb17ea43fc03980d508a101ce036801f00e62fbc71b8bed04d2090c5f5426980e62fbc036801f086e035c0168bf30a2e3c4a121c07317de090c12bcdb117e1090e0398bef00222fd40a582a5075610a4043813921da2d04030800f003e390c34c82570e32090c1f24257854a04e48768b4100c23d042f584fd1fb61e445ef407397e601cc0a4c511220101ce0398beb003e159c12b8149205501ce28b807284c30bcc85c8bd884bb0fcc87e425b87ea0ea487e81ab835617aa121d10d2205056e0ad8182840f145c7cd83ea8197108c1f78ec080f32fac5f0807917be081c88040798542019c065841f0186003c00f856717ea11042238bed17e2021c1d58515029618243008e431c1e17ac34c83df22060bcc03c8e391681081e150844117da111c5f88515010e032c20f90ed168200f4883849303822f720a4cbf508822fb42238bf1010e019c065841f041a08545ef8be3053e0524304864f1f3901ce5f9825b00e505c622183ed00664284880415b864a3cb209dc26302723a6a08bcbd903923a72008c11701ee2d045f9843b02762f8413182a10272056c27e850f17d614ec00885d507e22fa42798bdf040e092c70f85eb0f210046121801117e1056e08b843b1d5904ee06085110ac1045e21d845081fb0eb42eb40b79f9e3e54199829a805736645ed402983823f4a012c01117e210bc5f5842b17da0ed446e4015801e00ac00d802d011e2fb45f9842917d6143c81f4011883e148a007c71d17d602dc5ed800f085e10a45f88b6917d9003e85d8bd904c203f40128029003e003c5f8825d002200545fa813b088e035c08b8fbd073a2f7208bc11704d22f7208bc71d17d6045c5f090fb002a2fd40078bf1056a056c5a0856909fa42ec5ec826100c60974008817102763b4c0e48eef17cd0ad608b8be104d22f740ad82b384c62d02134c011002a2fd409d800f17e205c412e90bb17b2098407e81bd1c5d005638e8beb022e2f84280800f17e200440b8825d21762f641308025005243bc00a81bd17ba056c79b8b410ffa2fba008c25d022e2f8438e8beb21762f64130813905662fd4280801117ce0ad45f190ef0ace42145f786450d3e3f5c6ed82688567097408b8be121762f6413080fd057a0adc5f38be303920bd4753425d82721c745f590bb17b2045c5f0800f17e202dc5ed80fd004a00a412e81bd026a2f740ad83f716820c145fa8bed0a020eac1598f3717de1c2c34d8dc51f462f92159c0d50cfd097608b8be10e3a2fac15c8be704ba0ad415e8be317ea0214105850121de37c212ec2b3022e2f8412e8be505e60ae45f3871d17d6003c5f882e30c1e045c5f080b717b642ec5ec806304c200bc8438be31f2a3e5c13e83910cb10b8e27e8501223d0ae685d8bd9022e2f8417a825d84ba42ec5ec826101fa176c159c00f17e202dc5ed80250052007c0438bed087e123c3e0425d801e2fc405b8bdb003e035412e808707b62fb212ed0bb188e2f6208bc00f17e2045c1598be3010a098409c90bb17b2018c15c8be70392182c354825d01aa007c25c425d816e2f6c38e8beb08f6123c5b68bec822f0b8c0078bf102e202dc5ed8117022a42ec5ec826101fa00bc1818b4102b62f740de856717ea0c3c09d825d05e6176a181d0bb17b2003c5f8817104c203f401783030c0a07245f3802f1c7d0fde223867e860b10fc6724303801e2fc405b8bdb003e021c1fb8bec85c7003c5f88171016e2f6c85d8bd904c203f40128029005e007c5f78f3708722f7406b81bd01ee2d04258848f17da021c302426997da) (ReplayFast.packedGroup 6 0x132c2b790150a890a66058826d8b0e3dda134c35f1ef6399438d8707097a1a248574265974e2432131c35f0b9d09860de81ec84b70b64333425789323b32126c45f08121ccc236407989a602c427d902500a60a3403c424b8a221d22124c3b91b91090e1ac836b155108f62158fba842b06cc02881b083731bc42ba84e682eb042c0c24171a1d214ba0b7c54908260a620a4c03304f60adc1eb414189be02c209dc04501ba06447dc816e827309d41a6829882671b4c33182ef09d103ee0a082df182d033e1e6846c819b0d540d8406d811e10fc7e4400f801e303c13f8c18805701b40154073819a160c2c285950276033c0998073027203ec0a48b051a66282a0a4c5830796395a0a2c55103d104e61a784550956399438d82410dfa1bec1ab837306e21af435a834308ee059403384310916021c1d583fb0d520b3430540738266160c2c280cf01f604ec066814505ae04e44d384ab069e161485e880d0b06399438d86fd06ae198c1a1834105da05dc13c811b193e01ca0a2c95b027303342c280cf069e0512099ca030b0a033c1a7813b0b2a16bc37e86fb0cc604cc1ab834104ea267c7488930826704ec16b80cd0b2a04e40998cd082730b5c80641338b2a19ac17c8d951bfa072c0c68132819f04ec0668595019e29fc09c8e650dfa198c72f8a0282730634501836b05ba1c6c2f38cf1039604ce02380ff1da1033e066813b019e04ac09c8e650df6365437e86bd0b022a14255824116a61544535835303fe06c40b287d10915033e09d80cd031a0b741b581491cca179c38d86fd026a04cc25586630ce6282c06790eb1cbe05bc0238c6a8293160c066813b1cca1bf4339814882d736ec748415b85a237c207dc34f01f5053e40c86f504d6052e313816e82931bd41b581651efa1c6a0a2c1a704ea15441a083570dc904ee09d81439b4e36f42e8413b8b5625b416489048273160c7bb8f7502ea045a07dcf7101f6417208bcb65096d03ee5a68bf8819b160c72b80cd14361bf436983bd07962c6c2a584ed04522512066c5ab0b66296a05ec2750a9102de81283c5016b00d426f8279016310242a44079815603cc6eb4073806a3644821406b81e602aa012c0a5079a106a00fc5890b020c6200ac425039a1802008c2f50e2a1904408400f850a0a04687400d81d63c22005c56108821522002c4031e55000e00182a317ce0a7c5f182a517ea0a846c58be080070094006800517c2000c87990ed16821bb48934003a1762f64001806b000602d42f586950c8e42ec5ec81c317b600340028be1001e002c1858313002a2fac0088bdf1f3a2f8c10a80b6802300447de80c1017a02ec007820d00562fa415780ca802b00447de90bb17b2072c5f881c317b605c4246851a8017004400180b50bd6191c85d8bd903862f6c006800517c2036406090ed1682003c00f801517c6002c71140159f9e08047cb400b84123a7a001c00d000a2f8400590bb17b2004406c90ed168201847128003007a176c5ef82f300e5002e85d8bd90022036406090ed1682003c00f8085010602c4000800b17c62f6c03a8215067a3f3c2f58f951c5204dc85583771dc5001600a800d21762f6400880d921da2d040308b33166a01e41c880050bd617c42f980cd0c6e197c5ee82d3037a40e40f9854d0c0212740418840800b005400880d921da2d0403a80b500020012066c39b17c901e600a800d21762f6400880c121da2d0400f8079000a070c0e581bd17b62fc45ee8fbd016a17ac70f80cd17d61ff45fa8b5105e60e2c7068788819b004485d8bd9037a2f747de81cb17e200342b38b7b0f2902d600890bb17b206f45ee8fbd03962fc406c90ed16822e1c03d8be921f63b9c5f54005802a42ec5ec801101b2030c8768b4100c218047218e25211a17ac31f800500f6092c1ee84fd07d62faa03cd0bb17b2004406c90ed1682021404180b117c62f6c6038e16802b43b4159400d802a43b45a0800d04ca098c03c8bdf041a2f82006c01101b243b45a090bb17b22f9c0e4800d21162f82006c01521da2d04006803d17be01ce106801100df030412a400da1762f645f381c921da2d04030801101b2389400a8be721762f6400880c1010a00040068be300de2f7c107807900e617ac70f80b516562f8205ac2f5049101e600880c121da2d04131825517c101ce00880d921da01d45a0406f802a42ec5ec8be721da2d04132806f17c20bd43b1406fa24a00565f3801517c201bc0418bdb010a2f8c00582f321762f640e4801121da2d04007801f00e63ef45ee8393026e39c430e818d0746056a039cbf302923f8a037c2f321762f640e4801101b203048768b4100c2180472185eb0c621a64718807300de2fa403c826517e62f7c81d8fdb17d613f40654073a1762f640e4801101b243b45a08061001e007c7de8bdd1c420e4c7948bdb222e40e2037d0bb17b207248768b4100c2004406c86010bd6030c05e80bb001e112407d8be505fa0c1c0158bdf220a11e45f5402b841a3e8200ad0bb17b22f9c0e4801101b243b45a08263211500460088beb016a0054221814b17e1005605a802b17de00445f5806f002a2f640e481c303962f9c5ed8bf1011636dc880401580562fbc00a801117d601cc5f082a121da2d04131800f003e051417980cd0bd6387c124824d000a13f421e8ecb17da)) (q (ReplayFast.packedGroup 6 0x1e867ba8f5d0b0e102405887a109291ca600c8a4d0e5200d205ac0191eee060405a47718b1a1d3600c8eb0828b099c0a2473787e234c20fac11b201907be2dc8ffc815b07d405681ee8e2b0fc467b43df88460f7a37bc3bd106909fe13f8d8c8d8b0d5414946078da6198c65188468bb70d5441c4579815a01da295c49b1fe1146683e85871ee913562c58a4d089709e41a3439b84ea3dfc1a2858905be07847208f548617164461942b788be364a106c58d067e1e920e4c1c917a620fc6c242078a7614aa101c5430a920adc3d241c988962f1c5e640b3879615e203ec4d51c023a2a037c4d7041a13da034c8e7197501367a187c714150116026820d00fa03040618fdb008a081c76a874c808b01a4026820d00de01f405d80c11fb616ac02285190a2208e436290d5214501160ab8607009601140b08c1c808b1c54303839b0166013403e80c11fb601a405d820d00de1cdc28585ab05e6036437b8081008a310467e80ff084e176c0e481cb19d20c2c67c40458e2a181c1cd8063009a0834037807d01823f6c39b8edf01660bcc06c81bd040631b462f8427008a24c42f047158c0e0e6c026807d041a01bc17980f70dee012c6148cf702ae319c4988f328c0f0584026807d01823f6c106806f0e6e012c07b8edf0c0e307c026807d01823f6c03480bb041a01bc39b86f701b203dc17985ab0a1602cc76f839b0c0e055c04087151886341407f84310bb6072c598830b1a011c5604086f7041a013403782f300fa03dc06c804b0e2a10c44988b348e2b06f42ed80ff18b5181e1cd804d00fa03047ed820d00de13f437b804b0c0e1dc4065869b1b8a055c17980030e2a159c60447718c0e012c0b08c1a8c0f0834026806f0dee01f406c80c11fb613f4059839b084601a405d87370a1616ac17980810c0e055c0b08771187e03fc2ed81c90396339c679830b861629fc6e54771884606f42ed80ff18ad181e065880d0d2e13842fc860704fa3c7a1cdc04d00fa03047ed820d00de1cdc1cd815109fa03dc025823909c213cc3b88cad17f63274406c04507de0e9c0658c8707811dc6026807d02c2054407b8567191d0e6e0a88161191902ce026820d00de0bcc37b804b01661dc413e880d02a20e6a406c2a5185633f4799815718d90e6e1528ca481671dc4059804d00fa03047ed820d00de1cdc27e82f301ee1bdc025827d16660a9459a880d02ae08e462284f301fe33d41cd8136901b012c37b804d00fa03dc106806f05e609f459a80c11fb613f40ab82f3047213cc4068f330e2a309c1cdc39b0c3d20360018c63101a032a59acd051862055c7998c7296670a940a8816119292cc60de81c919d52cae0418e3c8fa312fc3e84ad782d240d2305c59b0c152b2e210844f1cde025a427c2cf0596213a542cd9108d929fe2c68a4d88ce119401a474d809a08e4268874c8e6f083439b823891db23b41658920926309f43b848dd89a619741834441817a11047aa484180a608e2416c5b70b762a6a135c20b054e09aa40ac1fb21a601d21dac0c30769204e26f82730a8920461a68275052d203679c8f1e8ffb02345a347f7810639423e8c42101d600a4754464783b20cec7d346198c32191c45047c7943612ac50147c19a8a2c6a3cac4a309422b523c8cdd71ee63dd23c4cfff0b5d1e161a583408ec716dc416406f80de01f23aacd3d11fe089c114896280eb00ec07180748ea3021414f8e428e9309d40f4472f9a062f22395c419035a105a391c22904b51c862048f2a8e3b092429746e786aa0d4437388ae843b09cc26f821c8e3316e42dd89d88e2316442a58ff08dc3279c43b816913a90cae33986bd065615f4370470f9e7629ea37bc0f51c711bb61af86d6834306841ca429581120a52373c2cf10c11b5e1ca8e6b1cc91a762a582cc8cbb157c79546198c8e1862169c0e905a619740f946478c8e22c41b5888a8d27036c770466793aa1bd44e2465f86be430485b464f9522127444f464986b21daa323c35f06b2224a322ccaf196e31d43878b7e85530ab41548d1885f70bec1c34641831e42ba31ed089214d18a60b28f7c8223044487a4627822a0622311c455095611da30ec36b0b9d183e1b586e28c1716742cb8a4c8c0b126465445f3893219ba2f4c4991cd916a663885a914c9179e1de846c8baf04940968034827f04fc397448d837612322eac1e1222115d62d08d3a880b101471a4569869a20522adc54b102515060428b428507108c141452381b61e121ccc0390fed07ee0c78398805b0c840fd401b805a006a28fc0810ea1062e0eb818a8a370d3c866451581d23ca2280c593205d008e2a78b308037006c01144bd95962b742538ad6897336e41f384188963163c2c98a108927015c6fa448d81ba3a3a23cc1c30f8d11168368d60886b129c86d441f8ed605947ad43fd8aa63fda1fbc58f1afd0ee619f8ccf1e190ed605f84b687371a7c065438b84a208721bbc5530e4230b21b9c49b02d23f2a1b8c11b20510d0e2688e6686671534378432782460ef481386fd21c21bea189c405078e106a187c4cd185a1c8c28143078a92150c15b856086071b9c2b542f5810a1922177c27904390b8e24f8f5a859b08a415942bb8b6e17a215cc69301290ace2c986f70b861b5c33482b28267153c1158132856b153c11586d30cc60ace65184e8855f) (ReplayFast.packedGroup 6 0x12542c58b4c932f05fc24b46e18dc2199a4c9c55110651f663ec871e9303165c2e649099212334447f492b9fc60a4a089c113063522e60298057036d07f60fe81b687930f2445c4397872e3b5a45cc4d107a2210245ac1d91d7922ce1af8cb291470ed4395489786a635223e0c7c11609086e10d8546911b37a447b486b88be1632420cb43178d207e1c0838301ad203e1d68ea4901712dc0ed84968fa70a4c42082968f0b165c24c84a31ba51dee25590768edb0b7c1bc8c4d1a211dae10f8de08e9f126c37846d789362b5a338c25121a1156626c8bc6883f327c093803485c716dc6ff415b869a437a00dc49d13ed00660ad80190ef60b8c066841f00363dec24e8be0883f3dec20f837f17ce2f7a20fcbe109322f9c4c9401b90f20dfc435401980362fb437e82e3019a00642c785690a961a8c20f8559116a1274570455984ea3e7c1a581a71abe15742af8ef906fa101c3c283b91cf1107e37e86d31fbe3e3a00dc0cd0032056c1a581ff02561eec82681b1036e09940bb80a300360902171ca41019a2fb437e866313f20b8c495899685c727e45f686fd0cc629040e9c2d71fbe0baa0adc7d315d5006e2a88b408033033420f801902b6006c2b4854b03a6228c808849d1541074e73286fb0cd6365437e86630ad20d8c63b8b532136404436b85510866074c0e08cd1200e3dac0cd874f1b2d006e00d8aa282b70b8c575401b86c61b942a8855315ce069c1658996803319c42ac818d083e033473280190dfa1af40ad8a9f13c60dfc4c0801b06ae0d3c13a87a5068a0fe40b2848b1539056e73286fb1b2a2d4c63b84330aa20d8c335854b2136074c668876d0eb63dac5d382231016072c0ad41d38ed60b2c4aa401982f60d3c732801913c60dfc4c0801b06ae09d41a2401b9cca1bec6ca86e5179215440d38aa480331bec6ca817b00360d3c5a9849f1ee2162c8228f6d03a6085400c476d8a96399437d8d9506c6436433586fd0cc61d0c803875b0dae08b4168881e8ed7069c4fd46718ab2107c0668aa306c619c456c8f5d093e1c6a338c41f0ab22a8c4fc8363101e2fa473286e50e361b5c37d85570aa612b46cb866b1ed5156620f8aeb0a9627fc5ff8cd117ca266a20fca451482152c20f888d1ef5107e5208a450a96271c3a1837f043e176c4b4432986d64364251816906561c7a17bcc3b13e5099625e84a309562b320d9c355029f02a40d940cd819a2ba42a58a4315de27f453c814f15b6090c3308b5684870dac6ca8e4f0dc6127c20f414f94f216441b585a315c6041e2519062819b03340a7824304ca0b8c1b5871b093e2fb437e86730ed605947ad866305ba163c2b4854b020e3dec2ec819705da27d2171c5691172152c808849d15c909960a78243111a1db2121caeb148227e41b586710e36059417188b2829f29dc44b876c819b0634066824304ca0ca43e9810786d60b742ce8bed07121c6c37e86fb0ab2127c339866b10321bd417c82f702ca071c083820b029d1f4e4ff854b174e24ba194cbef148909961a98aeb148227e41b5867118a2059408d81ff0361090e53b89d70a960992066c18d04862b745f686fd0df619cc33587d3144e167416e876b06520be417b8165054e070c083820b019a1c6c24f814f9eb61c6c3b5854b1ef611f44fa837f029d03362ce89ff1552403464b8c830236266c0f180cc944f2fb437e8673148a271c518837f18a243ac0f189690236059406647d397da1bec3358d9504861f4c51389d714f6299c2a586e50e863dac38d8bc91906155c7d54bf18a963dea5f7c9c718762402459c8b315b12fb62d78e650b3a2912518ca4514861b5c518470f8aba157c06b42438e1e28c4387824314cd1c3e38783591e762912297c52f1e552d5e5ab892c97d712747fe4327899a16642c783268edb152c2b4876c94eb132c41a4a3f88922f02446c88d093a28fa44bc897093a29d208cc119019e00d251ec88d093628f25f4cae913f233445204be397c623ca5f3c4091e2d2f9610f85da97c708ac4704be193ee325c4ca48238932208a5efc9f7093227d25eec355015207da56eca7715d22a8c5208add13f11c762c3858b0e392f6e23181b089ab0764797401980321352542c01915091ff600c87fc949b006452644938032124a2ebc0190bad04fe00c813e877300641dc406d803201b25ecc0191c6d2f4e00c8fa0875f00641d74bcd803236d25e3c01921592f0e00c8d9e970f00647b144b5803212d25bfc0191ea5132600c84c88a37006428d41fd803207f21bec01906f92df600c90a296f700647864b6580323ec25a8c0191e7d2d1e00c8db681af006406b4035803200d25a1c0191b212d063a68f548a5f36e42974187830e125259ac01901523e4483d90dd099206d2599c2671ded2cc6265907c95bb0d642ce82d9201a19c4641811b02ca0b2c0f180cd132d29fe26c90d69263099c2a2483f8a963ff21cdc34d073520361e283cd01691e9613a8dc7017915a62db85b915ba3ba43d2845f0ad2134c39e880d10730f2c03c480d80320d3c0bd8f17081a3c6a39ec3d1205a11b22b4c5b70b722b7422f87a51dd22bac2048f751e2e15a439e899a816f006405b83cd20491cf62db8aef0b7e414439e47a58b6e16e456e8ee90f4a117c3e3c7c7067a3dda3e3c4090162151c26c8eee8f4b16dc2dc8add1dd2))))) (q (q (q (ReplayFast.packedGroup 6 0x221c5c98a1b093a16bc2a586fd1fe227843d08feb14250cbe133832e936726cc32d875b992e26dc438854b093a1d6a4d9c65b1365299e7058a309367164450d888712c6299c2a6849d0dfa35fc0dc85b9077a284c8128dd717da3e1a4cfc9b312da267c56e89a6990f325c4b94a318b221a8c7f38719045628c2641c3571de12dfe2a88f2a906715440d3413d906604f481047a1881202f43d285870f411bde13a8c2508823e7c1be465b9cca1bf4331865b0dee2fc47058ad713f72dfc24e8de690bb217424c849b10dd21764d3849d10d91bde32d8e650dfa19cc33185b70b221bdc1a8854b0d46382c6ea8743043e0a4c1338275113639847a5819710ba126444746f797e227ec1bf8e0a8cb7399437d8d950dfa1b4c2cb84090cb6117c7af8931093e132c332824106ae15440ad86f70499196e32d8c7589b231aa32dc4091cca1bec6ca86fd0da6165c61f85870996137426f8f75093e19941ab8bf10b82139c1de824d083611b41a580510cb525c673286fb1b2a273c64b8c2d12e131ce6368c9718d625aa636c9c918d7117c498d07d1eea154484943899cca1bf433983891032154449849cf9392273c616845f1a59157e13a81a70abe0e32633c5b70b7224fa626c3f920410bbe17282ee988322f4131889c986b1bf438386630ce61a2432046878b1e1a143438c410d451d6e0dc83bd186a046c7c38c971ef6313464b8f7b1c0e3ff22b7ccd105ae32643ad836316a6373c2ab81cb1b2e320a0dcc58f037215bc2b68ff495bb133456e4c6385be21aa630c5b70de10bbe26f82ee966b0d5459a42e189b60b825dec4dd1779046608481188f8f16e4788401780c6005a0fed00503f90c2e2dd830a8e53406c39447a18f8e1e82595c1c31655237606a88dc8e47152c39144358b4210d219ac08b066904ee0dd813a941331fc5044c5f9cca1bf42db8d4a94cf16bc64b8b92839307240b08a6698b73fec22f8bc6959703845654c4d8b7226ba61ccc39063d3126128831e97b72f6c2364aa58b0e2a9423643179f2634447f183168717007409781f6862f30dc18b42e185c20e2a623c389028b051440c49dd93c2277484d89d4988b0b244b24187881241f405e8307088e034c0c3416f869a09d40b742d385460e4c1694c4383b6035a620c56d1e8930fe204907d060e442c21d872a903b14e440e4c399fc63eca431c863093624fa615cb03117e2a0c1948a4a91db30ac4764295811a0a52619ce0d1c8e09aa297c4d90a5d30ae1678c2a9863100c06b4c2b85922632614c3f91dd5309e572853a983f15342a588e89833161c2a1425984b22e840374a318b7216ec4bc4629946218a24d8c54b13613016469849d16311b3e36786f084bb3014592403d807a097260bc4cb1ecd2be62cd859915f1303e26685049813111c18342998c920a646c649b18a9a26c2603c3bd04990a66133816505312e361a381d902e91c565c68cef07ea1c525ffc3c700692fee24f85510a310e361a0838d03b30d040ec834697f315342a589ba97db0144035473789be1cda451cf1911452f56665841a8e6f1d345ea808d0e6d2e2e5c58bed19bd052626e814917792f563a6853d018e2f525fac5b71f512fce2db85b914a92fbe5938b1d094e2bfa5f6c3f119c12fa62c88cd287db0fb481e843d01aa086a5f0c5110a892f7e73a8b1097ab137439b8dc30ac12ef62038548898f11342634bbb880e3baa5aad0010e991fa63f48bbd07e20fd46ba47e99ae22eec1f98d6e8fc31f845aa83f10fd2000c5ea819118712d7e8338c6107e2319a5adcb5b16bd2f5661f83f118812f2e00c892c978b027c2284bbf886e11425decbbd07de2efa5d9cdb91f8e3de25d0c457049607a25b9cba117352dc65b88bb318922dca5d2cdb908892e8668f83f31a452e7e005854495cb36e42878f7888eb2f1423a8bca8e6f15142a3808f0e9912f639b84bc8a27144c12444bd973e2e92132c265097a1e545724b9f973e0fbc5d047378e6e0fd41f98d2e8e6f1cdc69a4bcd807600e40014bc381c607ca5d9c3f507e23282222c445178642045d94bc3a0c20fbc5d746b38d6616ba5c3c8870936284a5bfc85d093624e2320d0c70c8239825abcd8308e6399c092812d170d2d3630585ae837316bc37e86ff0da606e25a0c47307960b6c1188a849617012c5cd4ae1843e3342314cb050936232a0cfc11b098a18a40cf4add88aa169a1b0c5d11b4d04d61b0813505f121e61ac8649031e320a00dc01b10f12b5e1148d14959b087c08d847295530b244c14aa5825e049c5c34aa388e6399c09781271b062e1a46fc8df1e62089c4a94aa187ba359254fc59321c516a62cd85a88c47168431143778b3e0dda0f8c0eb03e11e961a687a482230c34088410988c2410a00bc109002d06e62c881b884af16e412b473180c238922eec0650bb90ee62db8730812312740484335866a0ee254ec0e9222900360e0800c816f3fec05b465b9d9e2f0a072c0e50cb5169e2c985a683e307040f84a7b8b76400a326c64d179929de7878b7e94cf35746b283ef1ad51c762c1871c948336046c383f117a90176052805c919f2c2c24c849b119d28c624c849d1185289e448849b14a127ee433849d12d927e63058ffc93ef2bd424e88bc86e71154255837293c7295c24e8890932f076472047c1994e1f020bfc17f132e) (q (ReplayFast.packedGroup 6 0xff2069d02501a62f146eb430f894e0c3a1c4c5a50aa60e221c5cdb90972106a1c4c4a717e90df67ba907d01623ddc1da81db0ff901761e6805c86e33dd420481c886b31ebc24c87a8864f063c73b419b8456066a10dc4030435066e2c8819a82671b4c0998db320e10c1e27088de85f31c3c2a242dd84e606da157c04b1c7203dc20e429983b60f6a13fc0a3071509b65de83c5080e0a3420d426b869e38ac05b83c5080e105a105c6630ce604b2052c0a517ed081e13986c484072e9420b41c99812150a08bc4070069026e00b8073031a1384191811704fa0d54054812b036a212c29d8c93184231747e180ff1d2e026a08bc4e1046a01cc19180170b2216d437e854b0a762cfc68980690d461264101845f08123dd482981170391080e6f48fe503df0b3c47b41c980e617442a58017206e16b40e4845f0812327c7bb820302f22d520e4c6fb0dfa01cc51881c9192e07bc69c82cb13d907be37e867303de12644e489d904fe279a0f7c6fd0ce627a44e5827f13b507260e489590932256a0e4c5bf133e12644d5832712f106de832872883371bc472d8be882cf13640b340d381aa100c10d80cd880610ec20b4073802e36f400b81ff002e0d4c09487bb033601cc05b8461209101ce305801706a613840a485b50e0617940f781b7041613640698413019a3cac2a48ea5169e01cc2c1820680e713647958551040601cc2de8c2e81a7005c1a981ef09c22f6c0698149019a06946e4853b0391082e00b835303de06c40db85b50dfa1b4c2d6820b077a104c53a8203060e034c231420b802e0d4c0f7814909c22f6c066853107d206940e441ef8256005a0e2cb430ee1066e00b87bb06a604ac44b81290362135404f819b038a05dc5aa8166838b005c1a9812b09aa06c444b838f08c611b4209865c8337005c1a9812b03623974094819b02ee0dec5aa8b9e8337005c1a9812b0362397426a8897071e118c15e846d0826151a0a5c14b0925064e1eb854504f200d20b3c70f02cd04a609490328303100c1be41678a8a150c13b8c30829700cc609412d9cc20dc487540b7928a146a035c181025a01ac05b413588be3fec7ba8f77101a06046d880f3016d02d63728bfb0e350196084845f019e02d200bc65b002e019409a814b19a2087c147875a8297196c00b8065026a16dc2ce865b0b5e325c383868919a22d8410f828f0296152c8088beb0336359c4c3414b992e16742d786fb0cd636544b38868826b16742d786fb1b2a1bfc2c88135029627c42a582cb12c61e845098b8716d5052e2ce85af0df636540b382750a963dec24d814b06c60abc5c7828e82cf16742d786fb1b2a152c7bd849b02962d4c63b849f0596154428c89588297279c204845f1ebe24c424f84d9185a27b209ac877110e31dc84d82cb0aa2220c0d3886480cb005c0328c97029604d44b9854b0f422fcc52a849b13f104d600b8065192e052c09a8bf1093625ac639840908be124426c849f12e1052e64b8867026b152c7ef874280cb16445c989d310e616bc2db854b0df61bfc3788d95093631b426c89ce802f196c0a5827d00ca064c2ce8b610b5e1bf438386730d1204d400b887902ce152c603849d1525059e6b3819b17e1005e2ce85af0dfa1bec3358b6119a2088c1168591038a16ec00b854b17d62afa00bc673169216ec16b859d06d60e2440c86f51ed60be4265826b02ce1bcc00b864a838b29c42db854b17d629aa09ac65b0b3a16bc37d866b1b2a1bf43398cd104522d8416b827d0c323dac0e2820b0b760a646c686490e0213345e485a7026a11fc0f7420b91421d2c2b741c58b3a16bc37d8d95116222544a788ac832701940a5827d03261bf45a641938326082c0e2826d054e295424d8710854f30d4732426da18628bc514854b0b2e404a0e2c20b0ce6196c30c88891126223c0e2871b21d6152c23e868684172d340c987070d1207141058c350e22127452d420b8da628bc22f824d12620ef453a41c58ce6198c0c9865b0c3222244498747072a1c6c3728ee51cbe03a416281c10aae088c17a41938cb628e444585b70b2e152c5f58a3480cb052c13e865b172616bc37e86fb0e0e1bfc3398d950cd61a2441f826d0cce430c3708d8d0c920d647a682dd038a0e54032820b054e03a417a874f03261c423a7c8870aae31da370c59113b221d42a5874e8ccf102414c89e119322dfc4ee426d93e2275433386e107120594136483f8cb62e4c2d786fb1b2a1bf44e289d313860d7c83b86e50e22127c2a88519107d052e32d88c90b5e1bf437d87070cc619cc6ca866b0d12052c64b907311762d844b2839512ce21e40cd8bf112fd259e43887410adf426c2b74965931e25d44c5894f89b20e2245dc97310ce259c32089648297196c46485af0e0e1a2437e86730df6052c45d86e11366253c32483590a960e540c98a3093670b2c43248bb8ce622ec14c894f8596254245dc9f1048627520a5c9c50596253a09ac899117636343248f4d026a09ac080814a8dc31b844f8438d84ea0e324a2c27914ed23262cb859d190e2e4a41fc87309362722406c45f101a375a2dec5bd0b8220fa32dc9b30cb62b744a287a1119e152c5d38c67172907be44988c90b3a152c0f749458cb626cc56e8bed0a962e9c603849d1289301e5ca81b9180e430a5f6c4e11126336c6684add8b22) (ReplayFast.packedGroup 6 0x184e2358c4a8c1302045cd8039172e1cc22afc0f919aa070429ec3b51a4912e62358b63189501be0378f0488ff16447c4447d8b12160426f853d17a61b121e7c0a9204a05e483e88130b1216045e9829a836b06d41338c7a82f305e42338f7685bb0d5414d829301460b721e3cd0b00f2134c0588279079e1ca21cdc07909a602c41398f81079e2932118c4030c863de2103c37b024e0e6c2698bcf1b0608c4103803487370f1c23e437b9b062d020a7c4d309ea134c5e78d8306aa0dec7c8814f02160e6c36284fb04e62ffa1cdcd8309e611f4118437b840207e42ed8ef709e609bc86e8bd920f5061e64d821c8297061c54c8613069a171c0a585d082c305846b6433582f60e6c7ae4187830e2c9a194ce61159a397a0c3c18714410c4e22f84d6830f052c563832920f2099c0c38ef706250ca60a58ac7030e2f94189c2cb137d061e0a58ac706be288446b86410e4e2fbc25c414b8c26061c54c814b06a2309413a8bbd066a0d120a5c1871532184c1bd814b164209d4370414b830e2a64593837b1442184c42484e104ea192c5cf8587099616242c084df1b9a0c4c2a8854706520a3c0bb83af029611b2194c54b0b6e235c2af8be88627132c593860914c6168c1ab8a210b9a1c7c36988471295061e593831311ae184c23f860914c6134c0c38b1306522c72189cb270c2611fc3048a6306d62bb458e844d10922bfc21a831309322c4a23fcb271642152c23f8b130b2218245318107163911fe59085910b7618245318b1d164e152c23f866111ad11fe22f847e820f168c1b581068cc31274194870d04862c4a309c9bf0592252a23fcc9f08fd182600f8a990c1228840ff894b0c260d5c16489bf036605945f286f88cb7128424c871320321b040f190408c1328843048b2111ae007c54c854b0abe192c53d460991ae007c54c8a210abe2bfc1e588d709f601e410f8b131cbe05a422a8661181a1aec1338c290911157e24e8b1c8a4b164c7f844f981c6386a1bcc56519310dc62538cab0ae90d065f58882862f11ec25743098402035a00fc52506963e4c13c82df06820de45d585251f2609e416f8ea31a220de408784f90b0616041848371062e007c20e811689f314941a58f9304f20b7c1a08b28839313e43ea401f86f20d2c7c9827905be14941a08321003e20240e484910c260c5a292c3790b56149419086130ed913e627c87cb1c962582292c4d90b56318a27cc9470f9626ea1b7c58f06dd0e8e0f08b6486eb1544372436f8b8634fc7fe426598de398210ec4d3179e0d343d082751eaa02f45dd8a7716f634dc7bf86f71fd2157c6c9855883a3115425587c682df134c0b784fa813302641314019924a08740e88ad115aa0064567880715a614e41e88bad219e2d0c24f8f7504c90c7e2a58bad0aa615ac1b786e485ef0d5c1ed401989c200620e8c1d100310876164899083a30dd42d584d105ee201c4f98b890a2220fc4928ad3059226445e78ad51cca366c37e83570cc60f6c5398e5f043e13e432d83c7063e0c6410e81d100690dd651d8ad30b661bf43318343043e34544f942f786ea0bdc4c8437595a6314c0d3826714e60dd451d85b30dfa2b54339881886eb2b4c00c81a714e6204c4f98375043e41ac56a4375900e0f2427d42f78592249200ccad515a6249456780190a760bcc73287030bca0bdc2a8855315a213642d585251b723caa17bc54b100a200437282410ad6073421280ed05460b3c30483a305ee0dd223ac475115922c62c58583189122b648f82c91311190634486690cf21902450c34d04ea33fa118c231045e00d244acbcd00ed224e071807a911b248448a835f1299222e03380870852390a444c2a104be427a183c3071e6227ac11289888b7b16f45f147d9993e15623e0c7d90f822bf2367c54b0d9d21e60c38c3e90e73dfc2c480bc90d308bc13685d71681107e77588dd1f890c4e054831308be2d0416d841e871b0d34269874904ea2f3c5de8a7716f60af41c648678dfa1bec35e8d95027920fe2878fc681a7102403c8be721ba034a401c4571ea110862108df286770cec7d647fd8d161a82217ce290d2a11c42178fed10511fb601f8077190a038c66c47d98f822f7a3adc2cf15511d3e60e8b4b07e2306a3a5c06100ce2ec2097cc5916b20fc462b405d825e01723a3c43b0ac11ce668f842f1a4911d616782cb11d109c613882e086833f8c858834087e70fcc5e843d184620f4427d43f388ea0fcc1fa8d788e6f161c5e78b428ac716dc63f8ea10ac6354a089c1130b191c3e20490a4887b10f43f68e03082d1c063ec85cc8deb087c27d44bb9d6a12ec61646f38a9a2582370c4d3173d135e2048e18816702cc26b84f4816743542eb80b28dbf117c6b98e98898f399438286cd0e36320c26346c789a641f2343c4a709863e2c616466b8b6e16e4588466788be134c43584050e7a2df232ec4d9169e2f8232dc3c7079e2df2325c2291295192616c85a1093a16dc0b484551cc62f5c2a886bf0d861b7c33c84cb10051866363873e8b7f250c24e8860862f0c5c2d5876c8b7b08a411389548b4f37ec4af456f911a37a411389588aaf05a487544d596be2d6a25cc7390cc90dbe1b6836f0b6111fe1be8f7702f21cda23ec40721b9118e2c8854b071110761a981ff02510ff62db90ca87b70b7c612438f8b6e))) (q (q (ReplayFast.packedGroup 6 0x34a2079c1bf037a346c0888c80801b03cc68e80c3018202fc5a88c1101ea0032079c0bb0186030405f8b51182203d45cd80070b0a162c01480271a4603640798cb916de3fbc0ca827d050a312c683810d00ae124c76383a509c241a2079c0bf0182030c5a88c1101ea2e6c0148fef012f001c2c485850b16030413e8281041a346201ecb9b00524264449400d973600a47f7827d050a0a046838d1900b608dc2798d26801305d465c4007800e009c69180091a3e159c04b8d28800f00340048d1f000e030c01e867f19a900f66088b9b007212cc2fd86a71b9611ec06c80bf16c602545b680f6801b0024003802901b203bc5cd800d1a3a00f403b803b0c2500f62f58007001203c40068d1d19aa009c6918d1f0846019c01485671a52349c00a8d1b1dde11a4283401586ae0e4c54e83a10fd500360788cd501de2e6c0138d231a3e108c033802901b200fc792807709fa17ac2f7868b0ace34a47778d1b037e444c23785d51a31002600380c31a4e144c77640078186001c0048d1f1a4e20fc1f5871d0a11002669280091a4202fc06080c3004e348c25f8cd516a230440068281028d003605f80c10186009c69184bf19aa2d4460880f5173600e403084250052036438485fb0d3217bc10b8399007a0b0c2f084a905060f8c68e84fd09e614d2004c0271a4612fc66a80bf0182030c5a88c1101ea2e6c21280290756002438485fb0bee1a64345839f09420ffa004c02907f61a9c2f782c90731001e0138d231a4a109401480091a3e001c608800d19aa03d45cd8039002a34842af8acb057e2e4200ac0f5173603cc0138d23084a00a406c844f0d5a17e425c8708801b020403380271a46109401480d9002a0034754401581e6009c691842500520a8c14f8d1b1a32005435786ad0d321a9429f8d2107560e7c11e83ff08e232e423d8c81067a062a2eac53f1a4112ce01480638bde148a003c0091a3e34940138d23000e018c210c5671a51018e69080ef1736009c6918d25039e018c68e41cf88421ab4352846e80c734840788cd5038203bc5cd80271a46073c68c829f00c6177a0e7c0551a4203bc5cd80271a46073c01e828d046e13cc852403d97362e5c01e8d06839f009c69185eb0d2a018c74a400781e233540e08067004e348c21280d9000e17bc3a881478ace051a003c0f119aa070403380271a46109406c85671a5214fc68c8751000e1a64259400781e233540778b9b0052001c0e744b3804e348c2b38d2901de2e6c385806389fa442a004cd250012018c69082a5053e051e0a38d28885b1a042274063804e348c21280150d5a1a941528062842f425c1cc40639a4e34a40138d2301fa11bc68e40158052009c69180d9089d00260138d231a4a002460880ef01e22e6c0318567002a34a46938d2101fa108468e4063973633540138d2300520364000c0610d5e1aac2f7800d000201da00ac0271a46159c69482171a4d00260138d231a4a109401480d9010200246408063039612ca004c081004e348c692842501b2002466a80f51736018421687f7002a32e468d810f173600e401480d90a4617b42fc86408abf2e6c01c80610102009c6918425005203640608acb089e2e4413e82810d562e5c68c87f7002a3f1465c833d1a35002604080271a463494212842d0d1600340048db907f63482216c029004e348c06c8ea881ef312c2ea8d208053349c014883f01e734a401385671a4500a60138d2301b22dcc68f80ef01ea019c2118c1119aa020401485f9012e34a41528058812f019c0138d23084603d466a80ef182200a42fb868b0bf2025c35c8d20812f03d466a80ef1822020406c853f1a320a7c02cc603037a010e0a88c8080532d8c0ab8c4a804f036407980f718222e6c01c8029004e01dc3498d07212e010c76e901e808710b469480f7173603cc60880290d2620fc84b4029885a34a407b80f919aa03cc60880d90bda17e4014855f18962e6c01c85ff203e01646938043012e341c13e828109e6182611b8d188bff20fc69345d5831a064465c810b0e5914f629f8d2889730a040a3c53f1a3100a60a38d21005214f20a3c0f3182203e466a842d1a5212e42af8c4b1b72051a014c0f919aa10b469484b901b203cc60880f71736157c62585f10c6e17ac03080bf00520a8c14f8d1b1a320b140f5818d032232e40858fcc8abf17b42fc8b62897307040df8d250baa346a0a3cd1f0be218dc2168d2901ee2e6c03080f919aa03cc60880d9028e10a439c8d210baa2da468d8cb907263c2a0a3c5eb01022a7468d85d51a4a10bc0a38c80885b03dc5cd80f3182200e406c84b9085a407c03b842d1a3e10c43048d25054a03dc5cd806101e6304404080f919aa03642f5855f0c0206ec65c442d8c12349425c8d1d054a03dc5cd806101e6304401c80f919aa030c05f8dc91b5636e41d2847b1a4210b431d83ff19721aa42af85ff0d260b2478e460981f233540e080f3182203dc5cd843301b20a9425c8d1d00c22e142f7864b203e18246d48f2704fa3802325c5231735157e2f685f90bd60a9407b8b9b00c203cc6088039010203e466a80d90abe2a743008d1b037a320408786408c870cf468c4641812e0254140818d1f9e34622afc42d1a42123c6e544b987ce347c21882a501ee2e6c03080f31822020407c8cd501b2157c30185f90971) (ReplayFast.packedGroup 6 0x2db206dc1d70116001c14e80d7087603661528d2881972e6c07180271896018402780011a42002421581c1010e120440a81fb0c36188405c8631058207aa027c0271896066420a8c1080133494004804f0196010402c8b728197349403dc0071b6101660258c10809f34940138c4b00b2013c5cd803b01c601dc2f685f90196105403d40cb804e312c692804f173600ec07180770bd6188471480011a42002468f842900ce021c0208c1101b2320407f81bd026e180406581db03c232e468d83691d65036669280590082304402a80890032002468f80011a4210a41d580271896013c5cd803b01c601dc2f5869507c216940338087000e2ce459d81df019606ec07981bf1972346c087884b168e0c5469483b309fe00d410285d3020604142bf8458819702240008d2108520eac34a83e100ce021c0038601053a035c223800c809f013c02c4041804e312c0cc8040812703740718b0b182101660038db1000234840048d1f08520eac68e80930bda032c1f0806703c6021c69187ed01d62e6c02c84fd053a15547b48d288197000469080091a3e0eac214869701271a940008d21062e0ffa036c6a5062e1a8201ec80b095d00262218dc9076e009c773846c800336e40008c11001233540138c4b0332010406c8d1d0092024c5cd901f0079000607a80271896002466a80db1972063c0dd81010106000407884111a46036468e808f000e2ce459d80cb053a035c0f0806d1a35032e1f78423074e019c07580490c02390c70e8e1b0c1a1a3434c84c1023e0f0406582230d9d036e07882990003104469180d91a3a0fbc211800919aa03ac69284bf089e1abc000869901b62e6a078c4111a46036468e83ef0846002466a80eb004e312c21f84011a4a03c40e084bf03da113c0c6818f0d5632e42178c37190103c607a80d91a3a18d42f78c8517361a6469280db807e0a0a004c0db18221044004406d856214f415440099a4603d4004842301e2036468e815d173632142f58e290bde039c0308007105234945b4806d19720a7404181c31c8503c60138c4b01fe002206dc0d902ba036c6dc901e81b7009c06c8c4b01b632e40ca815d17363474024803c81b702040138c4b029a320407f83051a4a072c07884c9053a443c68f873908e238bc06d815d173503c60a68c81060a34940138c4b01fe036468e8d2301e203d66dc8d1e81e30fbc21180e1905211c430f869f1de903660138c4b082630446dc8d1f081e348c02080e10332065466a8cb902ba2e6c5b988950bd60534640842f060a3492021c01d05ce3dfc05540418086036402d80f51736010484c85c504fa03c2020c0f51736010c06c805b004e312c0208101197203fc64084f301ee1c5c13e82810c1103de02d808b16e60eb41f4884b08d204fa06cc0d901eb010c027c007009d03c61408e811a31010669180e1004e312c020906e8087348c0138c4b008234745b78b79173617ec3088121004e312c07f804281b32e6c6838b9720b1025e0138c4b01fe066402086151e45024e1fc840f0822024c68e8c110bf617f42fc808101ba38c431b80d91972443c04b40d9804e312c2248101091a04ec77984790085025e04b81db091e36aa05fcf231901025e68f8067004e312c0038d250e72070401f860321660a7464081d717b1024e0138c4b082201ee5b18c10807f11c4021403d8a46036c7814001838203ac35786b1000217bc31b807b05822f0a013c0271a4611ac68e803d02ae2e6c01f8c850bda1a3c82d83bf1a3e0ea46dc8d20807b0fd40ab8b9a807334841fa803f190a0ea482b402782aa3354003815708d62e6c68e802700532efc80f402781c600fc03b85ed0d1e416c1df8d1f074a36a200ac3e71a3d00362aa8d28801305346404007801230440778b9b00c20ed4692800d19aa07040138d23097e005421280070052036405f803d1a3200e413e828d172e224c16985eb0be2346c31b833b03e632e416287f6807b01840e084bf084a15043a886370bde07cc16788928073002460880ef173601841da8d25001a33540e080271a4612fc21280070b1216142c580d90182086413d820d067232e468d808303b900261da8d25001a33540e080271a4612fc212802901b2113c358863703da00e4625800d19aa005405f818d0322002201cc0271a460ed4692800d19aa12fc212802901b201040cc9017012900561da847b1eb600540c680271a460ed46928425000e02fc08a86470306346c19f81cd1a3200e460880ef01e22e6c66a8541097e0e4c31b8bc28073001c00a818d022a02fc0c1833f1a32191c68d82a9076a34940e680271a4603641408039173603d466a84bf007a093a01cc0271a460ed4692842501b2018401c85e0802b009c69183b51a4a109401480d9002a304407b8cd501ea2e6c086814d1902024c3e280971971024e01c80610102189430d85ef0bfa02e41cc82bf0125025e07a8b9b0052025c38b410d876a349400381c70396073465c8c811a360c3442540f7876a34940e080271a4612fc06c81ed007b0ed469280271a4612fc212802901b210b431c4015804e348c1da8d25084a001c01480ef01e22e6c66a8061007a044468d839303e20054318403d804e348c1da8d2501e2335425f80ef173600a406c80c31902098431a86310bde10bc3f6803d1a3e159c68e8ecb0a1e)) (q (ReplayFast.packedGroup 6 0x3b0c22a855315ce136409e8ade81b30b5c63b8b530ec6373c21981c1035d01a607b8a1900d201cc50a89cb01e61ebc2d986fd0ce6061c50d809301ee01cc50a8c47139501a650c80f701e632440498069142e136450d80f11cca285437e854b01c6036c43f406981ee03cc27e859900d2036450a40f7a10627a207ac3cb1e0103ce4ad82c911f103c604980f11436399437d8d950dfa1af426887af0b82081c5e7839b10fe282c0b480f307ae1544026824081e713445e38453009a1212078ca1b1cca1bf426880930b1e1ebc103887f0a56282c1e8840505b6210206cc5af0df6365450b8a1b01b230b2071c58f0a5631ac50540d989a6053c43c804c80d3285c7b286fd0a9603641de80930b1e01a443f852b049a282a034cd39043e176c270806881b7152c06d854b1cca1bec6ca83530f5e01b426c80e3141609fc5018ec30aa20f5c409884081c7038c50c40e788121c8451f908e81c709f4036809307221eac3d68a1b01c631d450b40e39cca1c0c2f284cd1a720c7c2a9825f004d03866b9823881b7286427080db01c2285c26c8c6b1435038650a8a1900d234e206ec45f1f0e409412681a91eed036e50c806d01b6285c50d804d1759036e50587af09b2286c7328f7b0df6382c6ca81490fb2280c76185510a8a00145a7871c81b3152c0918a18819730547c340bf89a602c4107870f04763a0c812409785920b2c4914093812602fc40e8097017e1f744344097812e2442049ca910b6a1bf433189db152216d454880bf09a2399c10f80930b56163c3ee86ff01960bac178857705aa046c435889b06662d044bd40cb817e24441038097859225ea049ca91017e28ac2ce85af0dfa198c04b8093151d025e4ed8097122102fe5488a8d13b62a4c2db85971222152c6ea8ffc812713440498e66815f2b847334097952202bc0398097151902be5488a2b048a13f41918cd1000208a412c8a8c812f2a4451584fd15c22072049c21f1a2a276a044c66315ad01ee2a8837080ef1a1c2e08ec880eb380475240718a961644378406d803e01ca031d0b509ed01862cf85a5160501660a5893507ba24b2027c755129226f41128a1e80932b2458f81e711b1010627a83cb1b062a9201fc45f02f231ac64f874c8077166c4118ccd08920fe46ec40398b0e13c4236402986aa02a40da86c4804f16643598504804316dc34e40158b2605aa004c00911da11d4007cc97001b0b2c16488f0801323b423a80090a960034167874312a500363a188da801301a4183847511da322416782cb11c6425438286cd0e06179437e862b0a9616f422682570ad615bc2a8845f00120ef472b846d033e213a004c1230e4223aa003c089011a003c3c740018002348c006800708a100060008d21002a34740048b9b07ea32140e785eb0bda1a2c03686a10f2a3492006c0151a3a00245cd800d0002348421b84431a4634941fa8c85039e00642f584a10ff9005600683ad1d4a00341f384211a450026004815d19a900360048cd5029a002466a815d1902347c0008d21004e312c5cd803b002a0084006839e8043009c6258c8101fe00046908d1f075610a45b9807b1a4a20a45ae8616802b00545cd8c811a3e002466a84711a4a008475c8b728043009c625803b0002348468f83ab0852008469180e7035601da010cd1f001233540008d211b5a11ec20a8b6d1822018c3534015804e312c5cd8c8101fe00046908d1f0852002466a8d1d203e038469281d5002a3c646914015800200e2006c69b0d3e37142fa8579216500260068041182200240308b0a801300240068d23097e03ac0008d21085607040438027189600843e88e430c06386c7188e45031a063c65c80151a3e01245b98c81009e412a00ac00d002a347469183ad007e32040148420807f001c00680411822005468e8055015609f4044810f186e3c8401a864d064a0cf41028e731a31008600a8d1d0042320401f8049101e0362024c00d1a3e01240a88b728093000469083ab0bde1a640068d2301d6009c62583df009e42745cd403f801a002469184bf01d6070431a82c503e500a60138c4b01fe005468e8029001100860068d230ace008469440299052203c68f4021804e312c07f80151a3a00240068d23097e03ac0e082c51a4e07cc07e86351a3e38c44144015801a010460880091a4612fc0008d21039e2c2a006c00d0002348400a8d1d0752009c6258049001210ac0e08087000e114421b8d1f00ce024c7218e310d220efc80f8151007e02fa006c007005200345cd804f0042347a027c03f0011003600a80271a3a00240068d1f225e36a2006c0af053a0004690842b1e4a13f43a3800c805300a4640800705460a7c1528d1b1a3234a40468e588053009c6258f2300522e6c04b8058805337142f880af004e312c00a8d1d0092001c038802900ed005600481c1004e312c02780cb190200547918e311b8a18d42f880db015e07ac6d78b9b058201d206dc0090196320400a8027189603fc0008d210856021c1ce401588e20052065c04f00023484004842b0382021c6d78b9b00c2038c0658cb903ae349c1f380db1a3e11ec1d5818b01ba13e444584a10d323b641f240dd8116001c14e80d7087634a415882ab0c86346a06dc3e71a3e36bc0658cb901b600046908daf1736038c03080090856070404386030d4a) (ReplayFast.packedGroup 6 0xcc20d7c6fd0d7a020c04388370f422dd441541a38aa2314c316417f82a201fc4348b5682a3017c03981510f161dfc2698e670dfa198c10f8d150ef905460d1854d00be01cc37e86730ca202040428b4905120b2410f8151035e10243b98765103a0d2c5f3817f000a12dc1e341af96ae20aa0a8c05f0dfa163c2dc86a309322d5c41b40e780be053c0a880e7192e068e164876081cf1bf40a781510ce6068c0d7801f0dfa017c35e867300fe020c04380e716921f9c3eb848b007e1f6a073c6fd02a2152c37d8d950e06179435e8083010e1ef43d1806909163efc3d380e70c5906be0a786fd02a2152c339801f03961d143cb81af0e21072e02f8b49174e1d920d1c05f00da1e045a4877c82a31bf40d181cb0ec20544164877c82a31ef437e86fb1b2a1af402f807f0106021c0348b7502a21e9a0e5c6fd034619cc5a481cb003e19cc5a48765039e0b243c041cf839e154c31685ab0ce62d2435e807f0106021c103866701262dd43ed41cf8ce62d2402f81cf0481072e00f87e6834719cc3d88b49003e1f7a0a7c799029e1e0c2a68081010a068c37e865103aa0a220a7c14f00be068c37d8d950ffe072c1ed83570dca2f240ef41cb83461bf433981ca8347017c2d7859b0fdd053e3cc87bf00be020404281eb0f06068c2a687f509a6053c3298b67051107ae3df805f00fe07ac3fa814f0cea0e340e541eb8136017a0d1c081010a068a0f0c5911745017e02f87fb059e1de20efc8330c5907763c382c70edd076e6a8839319c5075e165878083ab08943b341cf8126129c3eb40ef80fe035c1798083010a147c65e8b5101de0c0417f864483971f3c5a4879883870cb43de41a380463564329405f909a017c41e87b7105e020c0438b7509461afc36186c11bbe19e43928b490fc6007c3e685a321b2172c1ab855102b61e34748877882fb10241898f751eee05f4451405f80be1d745f381a310861edc02f875d06a6020404287e3169219dc32a80230f1a01fc22f80dd02f20f3c23e837c8347017c3ae82070f1a0b243bc405f8f6e20f424e884d0b6e020c040859303961e340e785c30c5e195c0d181c300bd073e2a6878c839720f424e8083010a1e8406e87e307962e642a588428387020404280230796210a09cc1bd08260ebc09c41bd84ea1e9443989970a8d06e67a381b91b1106ee2708008837305941fc8872836f204c1aa82dd117206da0dac4a70b2e17ca007c1bd0a9e09f404d81b5001e007c64b80f303720ef40dd849901ba284a0dcc09b192e09f42a78e690372288c24c8a1308be327c2da86fd0da6139c265814918b506d60de81b5192e221a0dec1bd1cca1bf4369854f0386117c03680dd182e24c20e1c1bd00e60dfc0e18e650dfa153c13e801f14cd070e2cb85b70a9e3ff40e181bd00e60dfc13e80f3003e399437d8d950e0617942a7849906b2052425d8a0f0b561f642298f35140209041c2855107a629fa0e1cffb007d06f60de82cb06fe317c07b879b093200fc4f341bd837a06d42a7837f10ee01a4134887483830ef406e41bd836a3d3c1bf82cb10ed035606a821a836b153c64b81b5044e06bc0dc83bd037906ee7bd81bb142616e450441bd835e01a40dd88f70b7231fc47a41bb88be16d438286cd0f2106d664b854f0e6a06be24e80688313062403441ab81522f5483d4117811e045a0d4c2eb00d1067e490886103ce250a0cccc710b522c0a0cac54d002906467fe836f172506267308092830b0b3c455416b81960b247ec4113832206140ba814b09b2047c0ba849d094e168425781950d921c7c332860f022616442a5810502d62b6a089c357031a0c94587825d14be05a42d58321199206243138112832b05d424e85b70d7a055c5eb8b0e8323061424e846300ee036a0c5c2c9135906160c2836b02ea1274253818b089a01dc1b884c30aa21b2435e8bd70cc6052c19286c71ef228445298db91cc216ac53f818f82360dea0c5c175094e16840c5871f0b96154426986c70a8a099c56d816917ae1b0c33c8f4b13f9062e331832902ea27f20c2c175093a129c2d085cf0e3e198c33984351f1a11344fe8183a1d6063c7304175893a129c2b1416b889a130a0abc5911d7d0556193873e82a3081c1cd414f8b3a3d120a3c4cd15ae08a4804413f9bbe363a09ec59314f6170c10f8679217e0a4a09dc3bd1bbe31e209bc409007a3dd2091c36b1edd047e22f837c81b316dc351871f0d0a1bc43368363072a0b4406c4077889a1684253807680df092c037411189b619c2030c59900c100162ae8004821b309c29c41058b720dca081c54b030e036a065c103125a23cc0658769040e2d0408d892f043a314448640cb91c223cc2a6892d192e036c494892f1ef612641e5892709f6087c065410381b613845e588f3125e24b41bf88e11252399437e86730cc6165c2a585690206007c486906b1cc2087c5f5811b0052215a081c929125e24b42cb85690ba2369c5f5885681fb397c54f821f0996399a078c54d040e2662059ca4501b602cc06d80f1148614e473284d10dfa1bfc3318b670f86164c2b482f102360f2c5a080cb12d228f419940f19202081c164896881671f0c05940e39076061206dc0db15d600642d08ae90b5e1bec6ca8adf15d63a847df85510e422b9a06dcad915d22bac2cb85af0df6365437e86bd0032)))) (q (q (ReplayFast.packedGroup 6 0x642538aee816702cc4e340fb85ae1674668821f03ea11ca04ac5b91dfd009e2a984cd0a960bcc2da8027175a34e4372870311121b6c2f2863f0a063ad421180ed012902de1a780b681b3018c7404037843e1704178841f07f215344ac848910ca05a44a8400d801a004c26880fa8027036426885ab05be16340098d43021a1cda009c0d909a216ac16f858d1cce0f2c15784f5001a3fe400f821f10d616d437e866300262b947a782eb05e215cc08d885d02be054c01b8b4300a6431422481a5056e043c09489950fc221ba094ceab1ba5043e4cd89b7134a19ba01bc5b50e0e1a246e888b10aa20d5c372898f136e37b44384013802600da086c22f04e103ee02e8e6681b303ec6c184d11cce08bc10f800d0b6a1bf4331873709a216ac1e480d90b1903ee00685b50dfa198c2688e67043e397c2d586df079613d406c865d01f625e4164890e81f716d437e8663043e397c02e85b50df625dc098897e81b3162c16a901d08d9003607d800d01b103ee2688e671b0603ec5e782db04da210207dc06909a2399c2d585b50dfa163c36f801f00761c642a686a3093203e616488f681b3134473385ab00d203e401dc9570076036207ccd8309a203be4348e6681b31b7c4ac405d859609f4164854d043e036407c8e8100b635cc4fd805d06a60d3c07740f9843e04fc37581e90aa215ac22483cb055e032c101844d06422472077c92320d6242a06cc36f0ada15dc72640038006036206fc0030bb902e60018e1c812f000c2d8409580062e0a03ac003017101160018658806f13442d5803709ee411c03a8526806f16ac00f82df06320d5c268810d1b3600ae04b898f059e23ba009c1290a7603bc009853b0a16399a009c4e10a22145c12982510b560b7c19282f31e7a3fe473e8045005608cc0978445177200dc029874f012a037c07d81e91ef2004c5ec80f91716058c5bb83110bee353c33d8f2c81bf037c28b8511177216ac08781e8812b037c5978baf17620e9c2b280951729004e06f828700262cbc5d78bb1172a0e9c04ac19d05720f0a009c28701be043c59e8d57172a067404a85fb0c221a441e180130241043e15282df064a0bcc21883f1029a0c4419e8c8b1656043a0a6c0030e960bcc18d8d4d029a14545c54129803e23b2077c01f02d501463a7828b01de30041f88050821f330c66083f1170103be7e282811a81039e1e68b4281c7314c0a540dd9066052a066ce7f17ad030e0ff81b28157128c2558a46814b1c8c49e40899fa23ed44c24087927e2c542da86fd0cc60224588808714aa284c114852d1cbe0ad408d8a8b135e0b7c03682751efe0f6c55c8fe906ae0a3c0718fc0810f0224588893f162a16d404386fc81132c542da86fd0cc602245ab821f1a2a284a044ca55014a02245ab40a595720b3c49f4089843e2c542da86fd0cc6284c72f801f1515021e0448a12810b062c49e408380d241d40d440818872310a012c40902f2117c0128b5506f901fe08d802880bf1364058405185022ea2001c05f00061bf40a840038006054402f400380a201fc00186fb1b2a09d4073805f0f461ef42cd81a306ae0d8c1ed879280ff000c33980e7010602140e1879680a3000c07382cb0ef9000e33980e71692000c0eb80030ce601fc10f805116ae053a028c00300fe19cc5a4805080ff19cc5a4805f0d7a198c3698083010e0bc4175811b0af615f42b9837b029e13ac6d083bd0b82037424487da80a308a43b2400382de000c02883cb0469014633180e70006087c178811b05d615f40b78f8700a2077435e86510106021c04080850912170424d82890e810146028903680bb014c052812901f22f52028c0e707221742019ceeb004a3a02011c403019a150a001c16f0cc6000c1e684fb18f200cc2048023069e04a40ae805c80471af43288083010e020404280228067198c1e68c790d7a1944041808701020214012841b00a23e1c011c07f00461e1c019874080ff020c043882b0eb200ce24d8488800701fc33181af000600cc018846107ae101c26e83c50776071428e843c800701fc33180e7035e05bc31586d30102043c2bd80ab04f203bc2398a85077a030c00182e909d605fa061c07f015609e454284731686020c04380c3082630f41748cb481df01fc0d780ab00fe09e42eb40ab85ae15ec03f81cb01de02ac28f810b0e9a00d473381ad039d03be03f8083010e021465f854902161d32055c07f0806104c27d81cf035a00d4093810b015638241a480c101dd073e0ea805e83970b5c2bd805f00fe11cc0e581cf08262a140d681d581361f220e7c087010a34341748c54839702040428c0b05d2000a0d6c05f00fe00bc17784df05c2064c11f862d0aa2009a087c16f01ce198c1c882ed023611cc00440c380fe09e401a8413039e09dc19b833d02ee043c0d681cb0ab2030c2c08c388187030c2b08542839f039c0418087198a40c419e81da8397039c02f809b0eb23d2441b41af8b160b54176811b0212033c5bd416f8e0e1a24331828f069a1e84073816f04ea087c17882eb02360b547bf8c2503b20d5c1ca80e383c63e44071416f82de087c0c782f082ff0b2c3c540e780be039c0a8c5af00be165c2cd8824829f1ec45a487de81cf053c07386fd02a2017c039867302fe1f2442281cb035e1f7a0d1c5cd1792068a0e5c083010a) (q (ReplayFast.packedGroup 6 0x1b4007816b02a100a607e80030052027404280f900ba25e400f896b014a334202ec029013a000c04280f9154603ec02e82c9120503f6014809d01f2000c0148085010e41ac052c21f1545027610380028133021404388f720d6243a014c029150e026400f8a51135224ec04280870b2e16bc37e86631d22283204cc029150e007c5288a0d010a021c2cb85af0dfa198c0e94029941a24ec0428087005226a4112906a8053021c04280031cca314483586fd0236087c3398028810b02645878003040e021204cc0990dd2152c0438003013a021486e85db20f611242b5855101c6204c1378b3500ae049c08b409d877a027454480a51421038e2a8855301c502760428c9b00050266508815d12790246167893a806316dc2c786fd0df61a8c6ca85651301005e60184728007021c0188091002e000c53488a702262aaa048c0310006024443e89d91402044c0434091800600c407e8091010e079c04e809905b20d7c2f1821f16ae2bc204ec2cf121d02460f3849d0b26152c04390c3013a1a744874003800600c649c8017059e2aca001c0870b6e024424e8031002e04fc001891b0d3a065455a81031309000e24e8d7b00061a0c6ca856518ed04fe00b81ef13cd00c6018801714660b3c4814091802e03f44534031812200c41ed886d0592216a07ec2cf10b500c604888c1002e229c01882cb10d900c61c1838106ae21f42c98017114e1d4c04382df1efe061c4508d9311860074018854b0ab223142cf85530e5e0c0c26082e28123021c2db801705be04fc04887f3115226141ed835707020e0c7bf81871142364c55a801d0062055c2ac871f17922ada048c0fd1612051409f8091029e350c0c3414f802e0222048c49d010e16dc04889a90d3a2392048cd43069a079c24e80870b6e0b7c00b83db1efe09d41ab83810706024467f872f1b26078400e80310ab22c320a2c13f010e16dc00b82df0f5201a44ac89e71c16061c13a8a0d0122078209fc0171fa103f600b85d11eae021c07e89a710da05d44ce40fd810e005c07e82cb114d03f607e85b70b6a1bf42c7854d1afd03f61658ab2802f005c0a285b5010e1bf437d85970cc6053c09f8163134e0dfc58283cb18f203f400f809282d730ec4bc4163827e03e607c8958827f058c13e814f002e05142da87030bca1bf43318087072201a4413813f039a17240b5809303120db408d837b160a057404b829082d7007c00b413f8b6a1bec6ca86fd0ce6021c4c08bc90aa22c1c629801f04ce04fa0b1c017028a021c1208551029e16d437e85b7175a058c0ab8b07001a2c120b1c017003e053c0a285b50dfa19cc33180691182024c0c48b0705b2065c1978c5282bb08a4303415192b2003c506414f802e007c0a88145010e0574628906b0236087c0a785c1093a11cc4618ba713f5053e0a28151010e0574835821f18a2046c2db85b50dfa055c239814f118505760a28087113205d453e4151828a021c0a8887c828b2c240a28a89118e021c0898af2828b021464880178962005c5088a53028a2c3c2a5808702ba26b47198d5918c1057600b8af314a6021c2d18145161e152c46384b1161238cc82a838902262fd40a588331511051600b8085002e294c0c780870b46005c5088a5305ae20c40c38a8906d6051413381e90aa2313c176414586d609945084017828a005c043859706f60f2c08d815d0dea331a0aec15d010d051600b8087028a03ec0aec87d00d205460ba8a00828b165c2db888f149e25ac2a68bea802f005c0a2414f82ea2bc20a2c8c3010e2bc40ba8b04821b0bcc00b810d155e22ac2ce89eb1576127484a8b610dfa1c1435e86cd02aa004c55a812d88be048e7ba849f0cdd02c626f802f04f20b940a680b119ad04362ce900f021a0bcc00b8a1f024623542ce86630ce6345410f828f0c7a2a5c0c18f5882470bcc00b810d059626f2086c36305e6005c2ce858f0b5e1b9438d86fd021a061442f410d893e15442b282cf0262146449d40dd8b2e16dc08680dd069a25bc2a68ffc81bb03744b782751efe0d142c4835706ea3d5206ec0dd021b2cb451340dd8b6e15345ce40db89b200141eb88030a89032e22b8c52814709bc14b409d86be39ea00dc5530b3e31841718ff717ea1b540e68c0f055a025a00cc09d01460f6c16f881f1efe11040bb874c802700642b4801301b616d437e815701961e7c4ff80690036126401f89f4815f1bb40f180ae8197375406540b3825607f2057c35f0259004e06e80af0032134c009853909e902be065801909c202cc2d982c90df6365437e86730032134c057895513fe040c4eb81450245040e6c181868007164c15d800281e314e4020401980322a9c16780ca803300644cc80dd8592032a00ccae315de03c445b849d13fa164c00c810d0b42044c53c8103071203745fa40f182a229e400f8a43029e036c57180f113fa2f9c56d815d193626620aec5931a56377c04a414f82a229e457180f113fa164c2b4801f14860b5c5f38adb093202546f28ddf029d054606589fd02a2058c0ae8e5e82c708a410380da82bb2b8c07889fd0b26377c04a802515b505461648998829f2b3468a40f18a9603c406d4103902e040a06cc4d3103a14e406c408d811a023c2a4414d85ca112a09fcee5012504c62dc85d8825f0d4c10090231bb904a60068538821b) (ReplayFast.packedGroup 6 0x15c7424027804e36f40074027813601a403685b50e06179437e854b008e16dc2cb80270682027439080130aa21134148409d8dfe163c04a800280e7163c03940998b0221e203fc58f0b6a1bf437f807f0df6365438185e5006a029c04c8003026221dc43d88750ef6221a04cc40909ae10642c38449178241f203fc405000601ce04a80f680bf16d437e86d3001e09d41a682df1b3a33741a387a1171a2ef44508d93003a15645cf84cb0bce20d2023c9e1110e1274388400f837601cc19084e1037601cc00785b50dfa19cc33186fb00fe1d542cb8027003e206c2d3805f0002097c46d80471cc1017e0dd807300fe007c5a78755001e16d437d8d950e061794629865d00be15442908d4700060a4483f8d65041212b414f80ed084a019c17a407f89c208d429d8d12808f011c179800118663d2c772816502020d5c06f8809099e3ddc54f845b000501462488002804b117c7fd8f870212033c1de8b7d00a2139a00acb19143a164c00a8a95164a2bec012800300fe1924469407f96322bec0128003013228742c9807f15862c942db835302562fe432d409996322bec00a8a9500fe2b0c59281131b7a234a012cafb1632005454a8b25004a044c469401595f6026400a8455026a000a04cc09917f1005604e8c8900fe2b0c00f8a5f164a2bec2d085b7002a000c58c8c05094e1bc45fa8551143a2cc42804015813a234c24d8b25013226ec03f8ac3003e297c2db80151439027603f8ac3003e297c04c89bb004a28745fc8b250b6e395400a4099943a322457d807f1586007c52f82d70f42000c13a8b250b422c6472a80890aa2151c1fc8f5509960742048c15b04ea151c7cf8180811311542ba8e630e3e059435e8c4d10e5021e1c88008810718645eb4015802a251a03fc2cf128d0146265886a80832ab402889190eb6010424e8499114a000c77b85db041e0382020c051155e152c4f2822900820aca03cc5671845014626987f101de260c1648918809b04a407a40418b6e2ac201dca2505b22a6a01bd0951bc606e2015c54b026100460088085043e013c1e580f509de01e404380030a722e842dc860b0b5e1bf437f8663006e00ec0208f850b0600ac467819080830f2c03c80031b0621a410f858f02361bbc058834b012a0bc407b403b806e013c07a8d830c1616bc37e8663010a21a479e853909de004410f8041023640b437782f1032602c4286834b0a9a00ec07b40418b82021410f8011009e0f2c07a8d8300f2182c2d786fd0cc62e8429c808710d213bc7c2858300562424164810e805700ac0b84037810a087c008804f079603d46c180790006182c2d786fd0df6365435e86630dfe14e40028ba110d201042e0854d006e046c03f80831326043a01bc003043e0bc401b845512ad0106331858f012a020a019c38b086e3bf2015c003009a34540554011809e360c1e58041040e0634042821f002603c427e806f017e00cc70082af00062b940158323072e07fc20e812b07220d4c44b80b7095e182c0d8841107e6054c0b284d5097a2dc438a87e9009a00440448789188900ae02780850796360c55280230082081c00980bf0066000c572844508a2104406080b306a60d3c042821f002611142248451082200ac3c280c100a203cc668896c810f2b945d9408596ae013e04d803f807e013c557803f009e28dc2ce8013157616bc37d810d0c0a000c5f38a6d04862b12027c03f001200fc027810d112227345308085054e28b2042c10d1492043453090950dfa1af40de80dd07f205943d0848b0005013e01f801306aa013c37e86fb0cc619cc6ca86b5010a27345308a49015e28b419a80031bf23b0c4198a5c810b182c1aa803f0b5e1bf437d8d95010e3d640f180850122026450f820b152d026637186e5093e12ac2a881b700050246502820b150102162d786fb1b2a0cd40018091143e021450240919fbe3342043c03f06ae18f41b18c25143e162c17282e716c204e45a2408589561b8a027ce65209d00fe027845f010e00fc09a817c809f00fc0438085002601cc3e0860b0c5219ac001804f1d1219bc4d8403f83fe1eec01f408999a22d8402380ff0242384430b86331e463d1c056404f80e6298452481b514ad00fe0398087010a004c11a853b009e00fc00187c1095e17a44738d16809f29840278cd0810f36f403980850026021c0448a6111aa167416b849d0b6a403437e87050d7a1b3457e8155025a000a044c013010e02146de8351201601cc2cb85e90006117c04489e30245022604487a1016a0dac44e40899cca1bec37e8663200e090c08d817500ca2a02043c013010a0d44805807314ae2c6c5b08e6502361bec6ca86b515ea02240018ec31bf21544043408984860194049408794ae2c5c0d3894f012502160348073143e004c3d985e9010a00fc001408580e627342ce8a1f1102004c5028069094e079203fc71d08d901be03780ca80bb111400940299cca1bec6ca86fd0ce6431c63286ed20ee417c0e382ab01d210cc17a40038052017400180911569000e00182070052022202ec02909c200240148361000500a60428029010e017403f88e506fe23da03fc085005201b448780850b6a1bf43398087000623dc04c8c51043e01fa02ec085005201740438597000601b42ed821f19620ef483d81ab034a04ba02ec4e1010e))) (q (q (ReplayFast.packedGroup 6 0x1a405383cb01a6000c0448019803200a2053c06900261134000855b01da1364053811f0005029e009844d1912095c052406b8aa201aa00cc2c9003100960538024817f129c0524089840e00940448099014f044c0524089808609d40718089014901ae2ba80a480cb0d5c1af8c7701320f6c0484043808620e405f4043817e010c22f8ffb0f423ddc032806b1019010e00080bf0b82037407080df0452070412d401d869a02c404780a7082600d400e810b0085005638f86648003000400a403b800200ea071c00101c503e60008c2a81ef000485440f380020662077c001033d001e000800680b3000402c404980020122076c001029503ae00081c881cf000444640e580021bca070c0010b7d037e0008da281bb000432740d980022fe206bc0011059033e00088ec8197000437340c1800238ea05fc0011c6502de00087b8816b00043da40b380021fe2057c001149502b60008a828157000457b40a58002281a051c00114dd02860008abc813b0004466409b800227ba04cc00113bd024600089d0810b00044a1407f8002253203bc0010eed01d600089b480e700044c6406d80022702031c00114b1017e0008ac880b7000454d405780022c0a027c001163d01360008a64808f0004512403f800222ba01cc001113d00de00088d8806300044d1402b800224d2014c00112c1009600088848033000447e401780022482008c001117d003683280028017117c0014001806200041038011000200c400683550152176c005883b0472016c02b802b03ed002e26f881304e6028c005401180020d3c008804f1d26005c00c8810802f0044027801f00110046000834f001a134c64d807d01b214e437081e900c60af453b4001801a14e407a8011002e16d437d8d95004a00040068af9002614dc21e8029006e27dc57a866f093e3d843e0403780020f745918175162d00a61908d64804b003400088d511a222f47df88ca802f16d437e86630002003401b8039002e2b04557801300ee2aea00bc5b5004a00fc00b8c350125005e2da86fd0cc60094018827d002e00043ab889d1cbe0884014403f8df636540008c410e0a1b340008c35093a079c7c18a808073009400680011646235454b8ac515fa398408d8109002614dc1f483dd1aca057c58d81e719f500de0008017006e0b3c5624037802200c41ed8357069a09d4372855110261f4a012c001004a287c440806902ea2812018c017000200c401282c912b900c601880370002009401c803f0002003400b8225137214cc00f81490642004c1f68aa1134100e600b800120d63344164896f003e25f2018c037001a2c0437e8663001a005c00080110a72007c07a8031143e0b6454b4037801a011c004402789b2023406080d104ee0be2006c027001a013a013c00509b2009c2c585ab001a000429d8137095e1f046b682fd02b204247574031800226f47628a1e804f001426c808d0b5616340068013049221ac013853b022212bc07381611481009e00680010f8100360068010804b01340084017804a009c00b88ef0596248c00f8085043e2422012c017004a1e840018037126e009e00b80310f42009c0188017004a000c25190e90e9100c601880170072000c5f380270b2e0f2c27d8f870ed6214201cc025094612640188027002e0c9473287850e36090437e87050892109c1ab82b10d7a1b3441080eb037e37641fc808f0906121c22e816d0c3601d4135873a80630094018854d02ea238a018c025093a3dea013c0250002252401380030bd2004a013c001004e217c5f38016804f00044a48e650dfa16dc01383f70049009e00089491cca0004018891f0b82005c0008c1f06f2009c48340318df636540008775002e009460f87a10122264c0014017802e00044a48025002600c40008017122616d437d8d951266129c131891f004a0c8426340318002005c48985b50df6365401289070c3a24ca00bc0310b6a1bf43318017122e00c42da86fd0cc62d5c10f82f102360bac2be8025079600e47c38867000500c647f802500620f2c00985e90097034c0014031800223ea012c025009a00c2023c53901e900c60008940804f16d417b8030802f397c10f8016804b0004034894101f62412007cf8700050006013809b0b6a1bf400784e10002087c2968d0902360ef441d802b004a003c1a682df00da09d46ce81d9166a2282012c4e1001e009c00085b50dfa087c68483bd005620ec296811b17ba0092015c09d204a029c11c4025800616d437e80270002087c3318e5f0095007677d8a848003003c14784e1001e02ac023809b0b6a1bf4369802b02120004189845f003a156404c854b004900060008027008e16d437d8d950dfa198c2c780030b72012c72f82290a96055c098885910aa1dec431404b804e16d437e858f0a96057409888528057009c02385b50dfa198c2c7811b024a14b473083130452214c0158002808f176c007400189c214ec007900106a20e4404d827d05360a4c050804b04de0c840168d13176e035c0728005054224ac0004027813616d437f800f09c2009c023854b0156017c0398003013a029403f84d908ce0df2055cff30529029604c800f013a10242a585b50dfa1b4c02f807f08ce1ccc012409d84e60502023c5b50dfa1b4c00784e106aa02a42ed854b043e13b41de80a3166a) (ReplayFast.packedGroup 6 0x8e2ab8e4f08fd00860098025006e000c02f808b01ae010c000859100e2152c23f8e7b1bbe393c0c140138006022c06b804300ce0094011802700be015c01b80d300260d6c1ae80210001009e011800306be010401f81130141008e001808b004a035c02180670002028c056805b00720d94069801306ce00862a581e1056619a4111822d05a2047405c401d8006022c02d80ad0002164400e854b1965007600d805b015a16840008591093e152c713401780860074001805f004a00040108016803b010c001808b004a035c00e80e301cd0076001808b003a03b40118d5f004e0f4c0018df7005235b4060801a8053044400182fb05fe0c040ac852921a222d42c38118804f000c6aa815f19da0b3c077402380060e1c1918d54803b000c0458043016a02b4052806100020b642dd84cd0b22152c18586f102763692003c0030b2202cc05180a10b76149405b82cd0d92130c7fb82470952129407480068033010c0498077001f02dc123400d80060022003c2a50089000e0158003000e003c00680a50156015c05780f90b26041c2a6854b014e00c2006c00f000e030400180d7001a011c0278593093202dc63e831d02ca05a407280c3006d00360078007018200ac079801900460074006806306d6183c36b871f013a19cc5998818804701a4048807909323eda00ec02b001e001c0608019001a018c03a860f0e3e198c7488084801f001c0018019012602b402d800d816e12641b88ef30aa20fe4795400780320016002801e8007006400180072002136413a8441017a012c5de8f9f16f600742288e14800f001c2c085830006003c00685930051003e1a5801901b21cf41a180b10465003600180430056003c034800d00e9003e0018043005a003c05b83fc801f000c021802d0b6e008c00080a5006208ac6e08027077a046c0074023800e16042c18023003100b600385810b06000c0218019008e01b405b802d0002008e1a180f5004635a42868054805b04cc36480050986030400f40278002066c014400f8006010c2db800f018202dc18e40078006010c0158019005a009c6c18ff30a76001a016c0d901ca15340358081006201d403d852e804f000c021834b00560064016800101d608d429d8b371b7e009c05880db000a0ef412a80330fc900b60018043069600ac00c84d106860f2c011807d005e00ec01a85b90e7a014c8628231005201ac224871d0b262ff2015c019200200ac1a183cb00660abc03783210796017400c83430b56008c03e802d1e3200ec0608d631ab602fc5da403b8016124c007402b8a7600641908005003e030418b8d6c803f002c04b803d0037025c06e40198a7203d429980ed0002133400c8025003601fc42380e10a961b643348e5f00b6007c026401b81da14cc00c802504fa322400083910b6e00ac021854b0036010c0108000805703b42998019004a000c0768001099a00ac42380e106ee1b6433e80f6805703b4015808500b20c3a00cc001099a03ac11a80d900322cdc2748be90da21b640218d950cd2000c1758e5f007603dc616402f805e002c109408981a237ba006c0890019023604b84d91e5615242a882670e0101de03b8092802b05a400a407783ce00e2019cdb90066105a00dc0770035022e1a685d10b8d0076203801c80e3010c03840898b6e013a040c0b700e901e605b8068805f00bc1728211041e07643ce40239e7a0d0a00ac4990946022419585710029003603181950109000e00190011e9e00340b980f102ce027c44b4003993600a400080230456000c18b80c1046a14ec68b40298052011a026c04d028e01fa011c00319363d3c03a800d016e059463e803080070204001400d9a220d3c0a6800d03fe06c410a8079000a40042d681270e9a00d43b883b1004501e6800858916f60f14011400da00201e40458dea8007003404780bb018a031c06484b5000500361a785c700f2003404680030152111c60c4079869e09dc1a383450b1235f2006c079069e053407d82150a362dec01a8347001a0ed41d140fb8ba2022e0fc830880f301e404580a88007020400140e58a9a01b2071c69d0001014602880a9022a1d7a070c0010452009407540c18182013c250805681bf129c26240dd80160142009c3d50025034e1ec8012817f0fc400940b7889a004a05ac3dd0025000e24a80028153125c00140978812000a046c40b0005022e2068002810305ec001407988ca000a037cd8310d101ae037825880cb022c0404055811a064a025cea30ded009602580470b6e0094644809700d602a403284d900f21e8420484051fee02642248c691bae1064048805518b5019602580470b6e009464480970d461c7c36e8065000102a602580470b6e0094644809700d601e4204908f08923fda04bc04300d6025c2a880250002012c0548409204a423c1de84490ad61ba43698be509d9025e021835500d602dc1e7406b80d2000c0238025191216dc025849909461a8c386871f0d7630b4076806b1e560fe46c480a480f3011c2a885530e4203b2032c27d016a03b42cf84cd0aa60e3c3678505179230b403c82ad039a019404b4025808e02dc01280688097012c02340a7840e0002025c04b00d1022624286c30d8219e4392865e804b061c04c8207004900a603480bf0052012e072854b00020f2c044804a8053)) (q (ReplayFast.packedGroup 4 0xc04580070016003c006803706be00e2007c05706be02b2006c0030116002c0038005018200240098455001a013c02d8049010500361af85a101261b2c06f400b800a030400480130006010401f805f0142028c22a85a1019a11da003c003011600140048007008200fc02f86d70145001e001808b0012003400280c1000e003c00580ad002a02aa007c00300b601240b481a08017010c36b85a1012601dc7c64007800e000c0458009001a001406080010b22004401b8039013a11542d082d904c60ee438f84e309ca3422003c0030116002400680050b72010c0008591004639ec00e804900ee22cc008400580060014045800b0012025c00d80a9076a0224032872a800b001c00b80130006006c0028df7087a14dc6bb4007803e000c2e885c7019609f4000854b0006002406b804300021644003801d00320d7c0278049001d00760218e7b003a01da003c003000e0102006c0250019008e00085910006010401f805f020a028a004c0030286002200fc01b003e111c06a4021812a1adc3114013800600341b08012803b170c33c86f11bbe060c73d40138026003200bc003008e026c1af80988027010c009801d0026005c001808b01ae010c0008021004a0b6429880270046002c26c808d012e1654028858c804f010c065854b0279) (ReplayFast.packedGroup 1 0x2000c0378b568007000c0674001802600042c88003000a001c004804100be0284039854f0041002604380078012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25807 : (runProg 6 (evenMask 217) (s25807,get4 s25807 0) p25807).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h24 h28 h30 h52 h56 h64 h76 h84 h90 h102 h106 h107 h108 h110 h117 h120 h127
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u88 := (R u24 Z1182 24)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u112 := (R u108 (R u106 (R u76 Z2281 76) 106) 108)
  have u100 := (R u108 (R u106 (R u76 Z2283 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2284 76) 106) 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25807 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4477 u100 100) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z798,(R (R Z5382 u90 90) u107 107),Z798,Z798⟩,⟨(R u102 Z1899 102),Z6925,(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z3382⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4946 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u24 Z1079 24),(R Z5553 u107 107),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2310,(R Z7217 u28 28),Z2310,Z2310⟩,Z3613⟩,⟨⟨(R u1 Z392 1),(R (R Z5090 u84 84) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,(R (R Z5810 u107 107) u127 127),Z1373,Z1373⟩,⟨Z2632,Z7480,Z2632,Z2632⟩,Z3861⟩,⟨⟨Z644,(R Z5235 u100 100),Z644,Z644⟩,⟨Z1590,(R Z6769 u28 28),Z1590,Z1590⟩,⟨(R u121 Z2955 121),(R Z7815 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4199⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4603 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z866,(R (R Z5410 u90 90) u124 124),Z866,Z866⟩,⟨(R u7 Z1981 7),(R (R Z6999 u28 28) u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3441⟩,⟨⟨(R u102 Z289 102),(R Z4978 u127 127),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u24 (R u7 Z1135 7) 24),(R (R Z5591 u100 100) u112 112),(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨Z2402,Z7273,Z2402,Z2402⟩,Z3658⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z5125 u84 84) u124 124),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u76 Z1426 76),(R Z5855 u124 124),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2658,(R Z7591 u28 28),Z2658,Z2658⟩,Z3883⟩,⟨⟨(R Z676 u30 30),(R Z5279 u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1653 u88 88),Z6811,(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u57 Z3030 57),(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4675,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z919,(R Z5448 u100 100),Z919,Z919⟩,⟨(R u71 Z2019 71),Z7075,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3503⟩,⟨⟨(R u71 Z321 71),(R Z5029 u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u24 Z1187 24),Z5638,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2469,(R Z7354 u28 28),Z2469,Z2469⟩,Z3739⟩,⟨⟨(R u76 Z525 76),(R (R Z5172 u84 84) u112 112),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1495 u125 125),Z6713,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u117 Z2764 117),(R Z7644 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z4055⟩,⟨⟨(R u7 Z714 7),(R (R Z5312 u124 124) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1735 u38 38),Z6853,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u62 Z3191 62),(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4919 u84 84) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z973,(R Z5498 u127 127),Z973,Z973⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7147,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3563⟩,⟨⟨(R u7 Z338 7),(R (R Z5061 u84 84) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),(R (R Z5688 u100 100) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2560,(R Z7446 u28 28),Z2560,Z2560⟩,Z3789⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R (R Z5206 u90 90) u124 124),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1559,Z6745,Z1559,Z1559⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7749 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u71 Z751 71),(R (R Z5339 u90 90) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1788,Z6888,Z1788,Z1788⟩,Z3328,Z4402⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4482 u100 100),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z817 1),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6945,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,Z3388⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4952,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1101 u30 30),(R Z5564 u124 124),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2320,Z7231,Z2320,Z2320⟩,Z3619⟩,⟨⟨(R u1 Z402 1),(R (R Z5101 u84 84) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1377,(R (R Z5821 u112 112) u124 124),Z1377,Z1377⟩,⟨Z2642,Z7494,Z2642,Z2642⟩,Z3866⟩,⟨⟨Z650,Z5241,Z650,Z650⟩,⟨(R Z1602 u127 127),Z6780,(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u121 Z2962 121),(R Z4226 u112 112)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4622 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z879,Z5423,Z879,Z879⟩,⟨(R u7 Z1990 7),Z7017,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3447⟩,⟨⟨(R u102 Z293 102),(R Z4984 u112 112),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u7 Z1143 7),(R (R Z5597 u100 100) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2408,Z7284,Z2408,Z2408⟩,Z3670⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5131 u84 84) u100 100) u112 112),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1469 u30 30),Z5961,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2662,(R Z7596 u28 28),Z2662,Z2662⟩,Z3899⟩,⟨⟨Z683,Z5286,Z683,Z683⟩,⟨(R u1 Z1666 1),(R Z6819 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z3034 57),(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4704 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z938,(R Z5475 u107 107),Z938,Z938⟩,⟨Z2030,Z7090,Z2030,Z2030⟩,Z3519⟩,⟨⟨(R u71 Z326 71),(R Z5035 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u56 (R u24 Z1195 24) 56),(R (R Z5652 u124 124) u127 127),(R u56 (R u24 Z1195 24) 56),(R u56 (R u24 Z1195 24) 56)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z7359 u28 28),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3759⟩,⟨⟨(R u76 Z577 76),(R (R Z5182 u84 84) u127 127),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1499 u125 125),Z6718,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7667,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z4066⟩,⟨⟨(R u7 Z722 7),(R Z5319 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u106 Z1746 106),Z6864,(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z3231,Z4347⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4924,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,Z5513,Z1044,Z1044⟩,⟨(R u108 (R u106 Z2164 106) 108),Z7155,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3570⟩,⟨⟨(R u24 (R u7 Z342 7) 24),(R Z5067 u84 84),(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,⟨Z1296,(R (R Z5696 u100 100) u124 124),Z1296,Z1296⟩,⟨(R Z2582 u52 52),Z7454,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3827⟩,⟨⟨Z609,(R Z5210 u100 100),Z609,Z609⟩,⟨Z1564,Z6750,Z1564,Z1564⟩,⟨(R u56 (R u24 Z2894 24) 56),(R Z7754 u28 28),(R u56 (R u24 Z2894 24) 56),(R u56 (R u24 Z2894 24) 56)⟩,(R (R Z4144 u84 84) u100 100)⟩,⟨⟨Z778,(R (R Z5345 u90 90) u112 112),Z778,Z778⟩,⟨(R (R Z1815 u100 100) u107 107),Z6893,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z3341,(R Z4422 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4494 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R (R Z5395 u90 90) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1954 102),(R Z6961 u28 28),(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z3415⟩,⟨⟨Z247,Z4960,Z247,Z247⟩,⟨Z1119,(R (R Z5570 u112 112) u124 124),Z1119,Z1119⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7254 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3635⟩,⟨⟨(R u65 Z427 65),(R (R Z5108 u84 84) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,(R Z5827 u127 127),Z1384,Z1384⟩,⟨Z2646,(R Z7526 u28 28),Z2646,Z2646⟩,Z3875⟩,⟨⟨Z654,(R (R Z5249 u100 100) u107 107),Z654,Z654⟩,⟨Z1606,Z6788,Z1606,Z1606⟩,(R u62 (R u57 Z2970 57) 62),(R Z4250 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4644 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z909,(R Z5431 u100 100),Z909,Z909⟩,⟨(R u7 Z1996 7),Z7030,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3469⟩,⟨⟨(R u7 Z308 7),(R Z4990 u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1149 7),(R (R Z5624 u107 107) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2449 u107 107) u112 112),Z7299,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3692⟩,⟨⟨Z493,(R (R (R Z5158 u84 84) u107 107) u112 112),Z493,Z493⟩,⟨Z1473,Z6011,Z1473,Z1473⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),Z7607,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩,Z3919⟩,⟨⟨(R Z701 u110 110),(R Z5292 u112 112),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1694 65),(R Z6841 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4905 u84 84) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z958,Z5482,Z958,Z958⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z7102,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3528⟩,⟨⟨(R u71 Z330 71),Z5042,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u56 (R u24 Z1202 24) 56),(R (R Z5675 u100 100) u107 107),(R u56 (R u24 Z1202 24) 56),(R u56 (R u24 Z1202 24) 56)⟩,⟨(R u121 Z2535 121),Z7404,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3775⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z5194 u90 90),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u126 Z1541 126),Z6726,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2825,(R Z7735 u28 28),Z2825,Z2825⟩,(R Z4086 u107 107)⟩,⟨⟨(R u71 Z736 71),(R (R Z5325 u90 90) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u106 Z1758 106),Z6875,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),(R Z4374 u100 100)⟩⟩,⟨⟨⟨Z141,(R Z4936 u127 127),Z141,Z141⟩,⟨Z1054,(R Z5520 u127 127),Z1054,Z1054⟩,⟨Z2207,(R Z7165 u52 52),Z2207,Z2207⟩,Z3589⟩,⟨⟨(R u71 Z362 71),(R (R Z5075 u84 84) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5790 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2596,Z7463,Z2596,Z2596⟩,Z3833⟩,⟨⟨Z625,Z5217,Z625,Z625⟩,⟨Z1571,Z6756,Z1571,Z1571⟩,⟨(R u57 Z2940 57),Z7771,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4162 u84 84) u112 112)⟩,⟨⟨Z782,(R (R Z5351 u90 90) u127 127),Z782,Z782⟩,⟨Z1822,Z6898,Z1822,Z1822⟩,Z3355,(R Z4436 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4510 u100 100) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5401 u90 90) u112 112) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),(R Z6980 u52 52),(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,Z3425⟩,⟨⟨(R Z271 u38 38),Z4971,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1127 u118 118),(R Z5579 u124 124),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u62 Z2351 62),Z7265,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3645⟩,⟨⟨Z436,(R (R Z5118 u84 84) u107 107),Z436,Z436⟩,⟨Z1389,(R (R Z5841 u112 112) u124 124),Z1389,Z1389⟩,⟨Z2652,(R Z7568 u28 28),Z2652,Z2652⟩,Z3879⟩,⟨⟨Z663,(R (R Z5256 u100 100) u124 124),Z663,Z663⟩,⟨Z1635,Z6806,Z1635,Z1635⟩,(R u57 Z3020 57),(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4655 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5442 u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2012 71),Z7060,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3475⟩,⟨⟨(R u7 Z317 7),(R (R Z5001 u100 100) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R Z5631 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7322 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3722⟩,⟨⟨(R Z515 u12 12),(R (R Z5165 u84 84) u112 112),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1484,(R Z6409 u28 28),Z1484,Z1484⟩,⟨(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R Z7616 u52 52),(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124)⟩,(R Z3967 u124 124)⟩,⟨⟨Z705,Z5298,Z705,Z705⟩,⟨(R u65 Z1701 65),(R Z6847 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4308 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4912 u84 84) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z967 u84 84),(R (R Z5492 u112 112) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2099 57),(R Z7130 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3545⟩,⟨⟨Z334,(R (R Z5056 u124 124) u127 127),Z334,Z334⟩,⟨(R u57 Z1242 57),(R Z5681 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7418,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3783⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z5200 u90 90),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1554,(R Z6738 u28 28),Z1554,Z1554⟩,⟨(R u56 Z2834 56),(R Z7743 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩,Z4099⟩,⟨⟨(R u71 Z745 71),(R Z5332 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1770,Z6884,Z1770,Z1770⟩,Z3321,Z4390⟩⟩,⟨⟨⟨Z164,(R (R Z4940 u90 90) u100 100),Z164,Z164⟩,⟨(R u117 Z1067 117),(R (R Z5530 u100 100) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2212 u44 44),Z7183,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3596⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5081 u84 84) u90 90) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1364 u28 28),(R Z5802 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7471,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3854⟩,⟨⟨Z632,Z5227,Z632,Z632⟩,⟨Z1580,(R Z6762 u52 52),Z1580,Z1580⟩,⟨(R u57 Z2945 57),Z7800,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4183 u84 84) u124 124)⟩,⟨⟨Z787,(R (R Z5357 u90 90) u100 100),Z787,Z787⟩,⟨Z1871,Z6912,Z1871,Z1871⟩,Z3373,(R Z4461 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4478 u100 100) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z808 u112 112),(R (R (R Z5383 u90 90) u107 107) u112 112),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z6938,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,Z3384⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4947 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1083,(R (R Z5557 u107 107) u124 124),Z1083,Z1083⟩,⟨Z2316,Z7220,Z2316,Z2316⟩,Z3614⟩,⟨⟨(R u1 Z395 1),(R Z5094 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1374,(R (R (R Z5816 u107 107) u124 124) u127 127),Z1374,Z1374⟩,⟨(R Z2634 u52 52),(R Z7481 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3862⟩,⟨⟨Z646,(R Z5238 u107 107),Z646,Z646⟩,⟨Z1591,Z6771,Z1591,Z1591⟩,⟨(R u121 Z2956 121),Z7824,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4618 u107 107) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z873,(R (R Z5411 u90 90) u127 127),Z873,Z873⟩,⟨(R u7 Z1984 7),Z7002,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3443⟩,⟨⟨Z290,(R Z4979 u100 100),Z290,Z290⟩,⟨(R u24 (R u7 Z1137 7) 24),(R Z5592 u100 100),(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨Z2404,Z7275,Z2404,Z2404⟩,Z3661⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R (R Z5126 u84 84) u127 127),(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z5856 u127 127),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2659,(R Z7592 u28 28),Z2659,Z2659⟩,Z3884⟩,⟨⟨(R Z677 u30 30),(R (R Z5283 u107 107) u124 124),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1657 u88 88),Z6812,(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u57 Z3031 57),(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4687 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z922,(R (R Z5452 u100 100) u124 124),Z922,Z922⟩,⟨(R u71 Z2021 71),Z7077,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3505⟩,⟨⟨(R u71 Z322 71),Z5030,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u56 (R u24 Z1189 24) 56),(R Z5641 u124 124),(R u56 (R u24 Z1189 24) 56),(R u56 (R u24 Z1189 24) 56)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z7355 u28 28),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3741⟩,⟨⟨Z531,(R (R (R Z5176 u84 84) u112 112) u124 124),Z531,Z531⟩,⟨(R Z1496 u125 125),Z6714,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7645 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,(R Z4058 u90 90)⟩,⟨⟨(R u7 Z716 7),(R Z5313 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6858,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z4324 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4920 u84 84) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u24 Z976 24),(R Z5501 u124 124),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7151,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3564⟩,⟨⟨(R u7 Z339 7),(R (R Z5064 u84 84) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2566,(R Z7447 u28 28),Z2566,Z2566⟩,Z3823⟩,⟨⟨(R u76 Z593 76),(R (R Z5207 u90 90) u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1560,(R Z6746 u52 52),Z1560,Z1560⟩,⟨(R u56 Z2881 56),(R Z7751 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩,(R Z4131 u84 84)⟩,⟨⟨Z758,(R (R Z5340 u90 90) u100 100),Z758,Z758⟩,⟨Z1790,Z6889,Z1790,Z1790⟩,Z3333,(R Z4415 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4483 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R (R Z5390 u90 90) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u117 Z1911 117),Z6947,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z3390⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4953,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1107,(R Z5565 u127 127),Z1107,Z1107⟩,⟨Z2321,(R Z7249 u28 28),Z2321,Z2321⟩,Z3620⟩,⟨⟨(R u65 Z418 65),(R Z5102 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1378,(R (R Z5822 u112 112) u127 127),Z1378,Z1378⟩,⟨Z2643,Z7496,Z2643,Z2643⟩,Z3868⟩,⟨⟨Z651,Z5242,Z651,Z651⟩,⟨(R Z1603 u127 127),(R Z6783 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u121 Z2963 121),Z4231⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4627,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z882,(R Z5424 u112 112),Z882,Z882⟩,⟨(R u7 Z1992 7),Z7021,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3452⟩,⟨⟨Z294,Z4985,Z294,Z294⟩,⟨(R u7 Z1145 7),(R Z5617 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2413,(R Z7285 u52 52),Z2413,Z2413⟩,Z3689⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R (R Z5132 u84 84) u100 100),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R Z1470 u30 30),Z5963,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2663,Z7598,Z2663,Z2663⟩,(R Z3903 u84 84)⟩,⟨⟨Z686,Z5287,Z686,Z686⟩,⟨(R u1 Z1672 1),Z6821,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z3059 121),(R (R Z4285 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4707 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z940,(R (R Z5479 u107 107) u124 124),Z940,Z940⟩,⟨(R u56 Z2036 56),(R Z7097 u28 28),(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3521⟩,⟨⟨(R u71 Z327 71),(R Z5036 u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u56 (R u24 Z1197 24) 56),(R (R Z5672 u100 100) u107 107),(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,⟨Z2507,Z7370,Z2507,Z2507⟩,Z3760⟩,⟨⟨(R u76 Z578 76),(R (R Z5185 u84 84) u124 124),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u126 Z1530 126),(R Z6721 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7668,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z4067⟩,⟨⟨(R u7 Z723 7),(R (R Z5320 u90 90) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6866,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,(R Z3232 u64 64),Z4350⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4925 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1046 u53 53),(R Z5514 u112 112),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z7156 u52 52),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3572⟩,⟨⟨(R u7 Z343 7),(R Z5068 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5697 u100 100) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2584 u52 52),Z7456,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3828⟩,⟨⟨Z615,Z5214,Z615,Z615⟩,⟨Z1566,Z6751,Z1566,Z1566⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R Z7761 u28 28) u52 52),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R Z779 u12 12),(R Z5346 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6894,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,Z3351,(R Z4423 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4495 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R (R Z5396 u90 90) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1957 102),Z6964,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3417⟩,⟨⟨Z268,(R Z4965 u127 127),Z268,Z268⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z5571 u112 112) u127 127),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7255 u28 28) u52 52),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3641⟩,⟨⟨(R u65 Z428 65),(R Z5109 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1385,(R Z5830 u124 124),Z1385,Z1385⟩,⟨Z2647,(R (R Z7529 u28 28) u52 52),Z2647,Z2647⟩,Z3876⟩,⟨⟨Z656,(R Z5250 u100 100),Z656,Z656⟩,⟨(R u24 Z1614 24),Z6790,(R u24 Z1614 24),(R u24 Z1614 24)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4646 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5435,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),Z7045,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3470⟩,⟨⟨(R u7 Z314 7),(R Z4996 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),(R Z5625 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z7300,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3696⟩,⟨⟨Z509,(R (R Z5159 u84 84) u107 107),Z509,Z509⟩,⟨Z1475,Z6029,Z1475,Z1475⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),Z7612,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩,Z3923⟩,⟨⟨(R Z702 u110 110),(R Z5293 u112 112),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1695 65),(R Z6843 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4907 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z961,(R Z5486 u124 124),Z961,Z961⟩,⟨Z2083,Z7104,Z2083,Z2083⟩,Z3530⟩,⟨⟨(R u71 Z331 71),(R Z5045 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u24 Z1203 24),(R (R (R Z5678 u100 100) u107 107) u124 124),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7406,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3776⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z5195 u90 90),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u126 Z1542 126),Z6728,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u56 Z2830 56),(R Z7736 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z4092⟩,⟨⟨(R u71 Z739 71),(R (R Z5326 u90 90) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1765,(R Z6876 u52 52),Z1765,Z1765⟩,Z3317,(R Z4375 u100 100)⟩⟩,⟨⟨⟨Z160,(R Z4937 u90 90),Z160,Z160⟩,⟨(R u117 Z1056 117),(R (R Z5523 u100 100) u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2208,Z7166,Z2208,Z2208⟩,Z3591⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1341,(R (R Z5794 u107 107) u124 124),Z1341,Z1341⟩,⟨Z2602,Z7465,Z2602,Z2602⟩,Z3835⟩,⟨⟨Z628,(R Z5221 u127 127),Z628,Z628⟩,⟨Z1572,Z6757,Z1572,Z1572⟩,⟨(R u57 Z2941 57),Z7776,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4167 u84 84)⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5354 u90 90) u100 100) u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1825,(R Z6899 u52 52),Z1825,Z1825⟩,Z3357,Z4440⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4590 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5402 u90 90) u112 112) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z6993 u28 28),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,Z3427⟩,⟨⟨(R Z272 u38 38),(R Z4972 u112 112),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R Z5586 u124 124) u127 127),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u62 Z2358 62),Z7267,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3647⟩,⟨⟨Z440,(R Z5119 u84 84),Z440,Z440⟩,⟨Z1390,(R (R Z5842 u112 112) u127 127),Z1390,Z1390⟩,⟨Z2655,(R Z7588 u28 28),Z2655,Z2655⟩,Z3880⟩,⟨⟨Z665,(R (R Z5257 u100 100) u127 127),Z665,Z665⟩,⟨Z1638,(R Z6808 u28 28),Z1638,Z1638⟩,(R u57 Z3021 57),(R Z4264 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4666 u112 112) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z915 u90 90),(R (R Z5445 u100 100) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2013 71),Z7061,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3498⟩,⟨⟨(R u71 Z318 71),(R Z5021 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R Z5632 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2456,Z7325,Z2456,Z2456⟩,Z3733⟩,⟨⟨(R Z518 u12 12),(R Z5166 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1485,(R Z6411 u28 28),Z1485,Z1485⟩,⟨(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),Z7618,(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124)⟩,(R Z4049 u84 84)⟩,⟨⟨(R u7 Z707 7),(R Z5301 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1706,Z6848,Z1706,Z1706⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4310 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4913 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z968 u84 84),(R (R Z5493 u112 112) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u57 Z2100 57),(R Z7132 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3547⟩,⟨⟨(R u7 Z335 7),(R (R Z5057 u84 84) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1245 57),(R (R Z5685 u100 100) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2548 121),Z7420,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3784⟩,⟨⟨(R u76 Z589 76),(R (R Z5201 u90 90) u112 112),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1555,Z6740,Z1555,Z1555⟩,⟨(R Z2851 u53 53),(R Z7745 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z4103⟩,⟨⟨(R u71 Z746 71),(R (R Z5333 u90 90) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1771,Z6885,Z1771,Z1771⟩,Z3324,Z4391⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4943 u90 90) u107 107),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1070,(R (R Z5531 u100 100) u127 127),Z1070,Z1070⟩,⟨Z2295,Z7195,Z2295,Z2295⟩,Z3606⟩,⟨⟨(R Z386 u88 88),(R (R Z5082 u84 84) u90 90),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨Z1368,(R (R Z5805 u107 107) u124 124),Z1368,Z1368⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7472 u52 52),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3858⟩,⟨⟨Z635,(R Z5228 u112 112),Z635,Z635⟩,⟨Z1581,Z6764,Z1581,Z1581⟩,⟨(R u57 Z2946 57),(R Z7801 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4186 u84 84) u127 127)⟩,⟨⟨(R u76 Z790 76),(R (R Z5358 u90 90) u100 100),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1894 u38 38) u53 53),Z6916,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,Z3375,(R Z4463 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4479 u100 100) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,(R (R Z5384 u90 90) u107 107),Z811,Z811⟩,⟨(R u102 Z1902 102),Z6939,(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z3385⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4950 u90 90) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u24 Z1088 24),(R Z5559 u112 112),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2318,Z7222,Z2318,Z2318⟩,Z3615⟩,⟨⟨(R u1 Z396 1),(R (R Z5095 u84 84) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1375,(R Z5817 u112 112),Z1375,Z1375⟩,⟨(R Z2635 u52 52),Z7482,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3863⟩,⟨⟨Z647,Z5239,Z647,Z647⟩,⟨Z1600,Z6774,Z1600,Z1600⟩,⟨(R u121 Z2957 121),(R Z7825 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4222⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4619 u107 107) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z875,(R (R (R Z5417 u90 90) u124 124) u127 127),Z875,Z875⟩,⟨(R u7 Z1986 7),Z7011,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3445⟩,⟨⟨(R u102 Z291 102),(R Z4982 u107 107),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u24 (R u7 Z1139 7) 24),(R Z5593 u100 100),(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨Z2406,Z7277,Z2406,Z2406⟩,Z3663⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1447,(R (R Z5862 u124 124) u127 127),Z1447,Z1447⟩,⟨Z2660,(R Z7594 u28 28),Z2660,Z2660⟩,Z3885⟩,⟨⟨(R Z678 u30 30),(R (R Z5284 u107 107) u127 127),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1659,Z6813,Z1659,Z1659⟩,(R u57 Z3032 57),(R Z4282 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4691 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,(R (R Z5453 u100 100) u127 127),Z926,Z926⟩,⟨(R u71 Z2022 71),Z7081,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3506⟩,⟨⟨(R u71 Z324 71),Z5031,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u56 (R u24 Z1191 24) 56),(R Z5642 u127 127),(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z7356 u28 28),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3756⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5177 u84 84) u112 112) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1497 u125 125),Z6715,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7647 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,(R Z4059 u90 90)⟩,⟨⟨(R u7 Z719 7),(R Z5314 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z6860,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,(R u126 Z3203 126),(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4921 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u24 Z982 24),(R (R Z5508 u124 124) u127 127),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u121 Z2126 121),Z7152,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3566⟩,⟨⟨(R u24 (R u7 Z340 7) 24),(R Z5065 u84 84),(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,⟨(R u121 Z1279 121),(R (R (R Z5692 u100 100) u112 112) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2567,(R Z7450 u28 28),Z2567,Z2567⟩,Z3824⟩,⟨⟨Z599,Z5208,Z599,Z599⟩,⟨Z1562,Z6748,Z1562,Z1562⟩,⟨(R u56 (R u24 Z2882 24) 56),(R (R Z7752 u28 28) u52 52),(R u56 (R u24 Z2882 24) 56),(R u56 (R u24 Z2882 24) 56)⟩,(R Z4135 u84 84)⟩,⟨⟨Z761,(R (R Z5343 u90 90) u107 107),Z761,Z761⟩,⟨Z1791,(R Z6891 u28 28),Z1791,Z1791⟩,Z3335,(R Z4418 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4486 u100 100) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z5391 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1914 117),Z6954,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3412⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4954 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R Z5566 u112 112),Z1108,Z1108⟩,⟨Z2334,(R Z7250 u28 28),Z2334,Z2334⟩,Z3632⟩,⟨⟨(R u65 Z421 65),(R (R Z5103 u84 84) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1379,Z5823,Z1379,Z1379⟩,⟨Z2644,Z7506,Z2644,Z2644⟩,Z3873⟩,⟨⟨Z652,(R Z5245 u124 124),Z652,Z652⟩,⟨(R Z1604 u127 127),Z6785,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4247 u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4631,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z884,Z5425,Z884,Z884⟩,⟨(R u7 Z1993 7),Z7028,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3454⟩,⟨⟨(R u7 Z304 7),Z4986,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),(R (R Z5618 u107 107) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2417,Z7286,Z2417,Z2417⟩,Z3690⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R (R (R Z5136 u84 84) u100 100) u124 124),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R Z1471 u30 30),Z5971,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2664,Z7602,Z2664,Z2664⟩,(R Z3911 u90 90)⟩,⟨⟨Z692,(R Z5290 u124 124),Z692,Z692⟩,⟨(R u65 Z1689 65),Z6824,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R Z4287 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4731 u124 124) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z942,(R (R Z5480 u107 107) u127 127),Z942,Z942⟩,⟨(R u56 Z2047 56),Z7099,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3522⟩,⟨⟨(R u71 Z328 71),(R (R Z5040 u112 112) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u56 (R u24 Z1198 24) 56),(R (R (R Z5673 u100 100) u107 107) u112 112),(R u56 (R u24 Z1198 24) 56),(R u56 (R u24 Z1198 24) 56)⟩,⟨(R u57 Z2509 57),Z7377,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3762⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R (R (R Z5192 u84 84) u124 124) u127 127),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u126 Z1535 126),Z6723,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7733 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,(R Z4074 u100 100)⟩,⟨⟨(R u7 Z725 7),(R Z5321 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z6867 u52 52),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,(R Z3233 u64 64),(R Z4363 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4929,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1049 u53 53),Z5515,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z7157,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3575⟩,⟨⟨(R u24 (R u7 Z344 7) 24),(R (R Z5071 u84 84) u124 124),(R u24 (R u7 Z344 7) 24),(R u24 (R u7 Z344 7) 24)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5700 u100 100) u124 124),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2586 u52 52),(R Z7459 u52 52),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3829⟩,⟨⟨Z620,(R Z5215 u112 112),Z620,Z620⟩,⟨Z1568,Z6752,Z1568,Z1568⟩,⟨(R u57 Z2938 57),(R (R Z7766 u28 28) u52 52),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4158 u84 84)⟩,⟨⟨(R Z780 u12 12),(R Z5347 u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1817 u107 107),Z6895,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3352,(R Z4434 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4506 u100 100) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R (R Z5397 u90 90) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1963 102),Z6966,(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z3422⟩,⟨⟨(R Z269 u38 38),Z4966,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5575 u124 124),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7256 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3642⟩,⟨⟨(R u65 Z430 65),(R (R Z5113 u84 84) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1386,(R (R Z5837 u124 124) u127 127),Z1386,Z1386⟩,⟨Z2648,Z7547,Z2648,Z2648⟩,Z3877⟩,⟨⟨Z657,(R (R Z5251 u100 100) u112 112),Z657,Z657⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6791 u52 52),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z3018,(R Z4258 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4650 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5436 u112 112),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2007 71),Z7046,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3471⟩,⟨⟨(R u7 Z315 7),(R Z4997 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),Z5626,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7314,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3716⟩,⟨⟨Z512,(R (R (R Z5163 u84 84) u107 107) u124 124),Z512,Z512⟩,⟨Z1479,Z6031,Z1479,Z1479⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z7613,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,(R Z3939 u107 107)⟩,⟨⟨(R Z703 u110 110),(R (R Z5296 u112 112) u124 124),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1698 65),(R Z6845 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R Z4305 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4908 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z964 u84 84),(R Z5487 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 Z2095 57),Z7112,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3531⟩,⟨⟨(R u71 Z332 71),(R Z5046 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,(R (R (R Z5679 u100 100) u107 107) u127 127),Z1235,Z1235⟩,⟨(R u121 Z2541 121),(R Z7413 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3778⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R (R Z5196 u90 90) u100 100),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R u126 Z1546 126),Z6732,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u56 Z2832 56),(R (R Z7739 u28 28) u52 52),(R u56 Z2832 56),(R u56 Z2832 56)⟩,(R Z4094 u112 112)⟩,⟨⟨(R u71 Z740 71),(R Z5327 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1767,(R Z6881 u52 52),Z1767,Z1767⟩,Z3318,(R Z4386 u107 107)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4938 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u117 Z1058 117),(R (R Z5525 u100 100) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2209,Z7176,Z2209,Z2209⟩,Z3593⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1358,(R (R Z5796 u107 107) u112 112),Z1358,Z1358⟩,⟨(R (R Z2607 u118 118) u122 122),Z7467,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3837⟩,⟨⟨Z629,Z5222,Z629,Z629⟩,⟨Z1574,Z6758,Z1574,Z1574⟩,⟨(R u57 Z2942 57),Z7777,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4168 u84 84)⟩,⟨⟨(R Z784 u12 12),(R (R Z5355 u90 90) u100 100),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1831,Z6900,Z1831,Z1831⟩,Z3359,Z4447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4594 u107 107) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,(R (R Z5406 u90 90) u124 124),Z859,Z859⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),(R Z6994 u28 28),(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,Z3428⟩,⟨⟨Z287,Z4973,Z287,Z287⟩,⟨Z1129,(R (R Z5589 u100 100) u107 107),Z1129,Z1129⟩,⟨(R u62 Z2364 62),Z7271,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3649⟩,⟨⟨Z446,(R (R Z5120 u84 84) u112 112),Z446,Z446⟩,⟨Z1392,(R (R Z5845 u112 112) u124 124),Z1392,Z1392⟩,⟨Z2656,(R Z7589 u28 28),Z2656,Z2656⟩,Z3881⟩,⟨⟨Z670,(R Z5277 u107 107),Z670,Z670⟩,⟨Z1639,Z6809,Z1639,Z1639⟩,(R u57 Z3022 57),(R (R Z4266 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4667 u112 112) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5446 u100 100),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),Z7062,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3500⟩,⟨⟨(R u71 Z319 71),(R Z5023 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R (R Z5636 u112 112) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2458,(R Z7333 u28 28),Z2458,Z2458⟩,Z3735⟩,⟨⟨Z519,(R (R Z5170 u84 84) u124 124),Z519,Z519⟩,⟨Z1487,(R Z6543 u28 28),Z1487,Z1487⟩,⟨(R u117 Z2758 117),Z7624,(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R Z4050 u84 84)⟩,⟨⟨(R u7 Z710 7),(R Z5302 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,Z6849,Z1712,Z1712⟩,(R u62 Z3181 62),(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨⟨Z87,(R (R Z4914 u84 84) u112 112),Z87,Z87⟩,⟨Z969,Z5494,Z969,Z969⟩,⟨(R u57 Z2102 57),(R (R Z7135 u28 28) u52 52),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3548⟩,⟨⟨(R u7 Z336 7),(R Z5059 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),(R (R Z5686 u100 100) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7427,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3786⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z5202 u90 90),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1556,Z6741,Z1556,Z1556⟩,⟨(R u117 Z2863 117),(R (R Z7746 u28 28) u52 52),(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R Z4115 u124 124)⟩,⟨⟨(R u71 Z748 71),(R Z5335 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1773,Z6886,Z1773,Z1773⟩,Z3325,(R Z4396 u112 112)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4944 u90 90),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1076,(R Z5551 u107 107),Z1076,Z1076⟩,⟨Z2299,Z7197,Z2299,Z2299⟩,Z3610⟩,⟨⟨Z387,(R (R (R Z5086 u84 84) u90 90) u124 124),Z387,Z387⟩,⟨Z1369,(R (R Z5806 u107 107) u127 127),Z1369,Z1369⟩,⟨Z2613,Z7473,Z2613,Z2613⟩,Z3859⟩,⟨⟨Z638,Z5229,Z638,Z638⟩,⟨Z1582,Z6766,Z1582,Z1582⟩,⟨(R u57 Z2947 57),Z7809,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4191 u90 90)⟩,⟨⟨(R u76 Z795 76),(R (R (R Z5361 u90 90) u100 100) u124 124),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1895 u38 38) u53 53),Z6920,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,Z3376,(R Z4466 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4480 u100 100) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5388 u90 90) u107 107) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6941,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,Z3386⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4951 u90 90) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u24 Z1092 24),Z5560,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2319,Z7224,Z2319,Z2319⟩,Z3616⟩,⟨⟨(R u1 Z398 1),(R Z5096 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1376,(R Z5818 u112 112),Z1376,Z1376⟩,⟨Z2640,(R Z7491 u28 28),Z2640,Z2640⟩,Z3864⟩,⟨⟨Z649,(R Z5240 u112 112),Z649,Z649⟩,⟨(R Z1601 u127 127),Z6779,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u121 Z2961 121),(R Z7830 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4223⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4621 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z877,(R Z5419 u100 100),Z877,Z877⟩,⟨(R u7 Z1987 7),Z7015,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3446⟩,⟨⟨(R u102 Z292 102),Z4983,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1141 7),(R (R Z5596 u100 100) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2407,Z7278,Z2407,Z2407⟩,Z3665⟩,⟨⟨(R u106 Z473 106),(R (R Z5130 u84 84) u100 100),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1461,(R (R Z5868 u124 124) u127 127),Z1461,Z1461⟩,⟨Z2661,(R (R Z7595 u28 28) u52 52),Z2661,Z2661⟩,Z3886⟩,⟨⟨Z680,(R Z5285 u112 112),Z680,Z680⟩,⟨(R u1 Z1663 1),Z6815,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z3033 57),(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4703 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z928,(R (R Z5474 u107 107) u112 112),Z928,Z928⟩,⟨(R u71 Z2023 71),Z7088,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3517⟩,⟨⟨(R u71 Z325 71),(R Z5034 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u24 Z1193 24),(R Z5645 u124 124),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7357 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3758⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R Z5181 u84 84) u124 124),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R Z1498 u125 125),Z6716,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z7650 u28 28) u52 52),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z4061⟩,⟨⟨(R u7 Z720 7),(R (R Z5315 u90 90) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u102 Z1744 102),(R Z6861 u52 52),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R Z4342 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4922,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R Z5509 u100 100),Z1023,Z1023⟩,⟨(R u121 Z2128 121),Z7153,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3568⟩,⟨⟨(R u7 Z341 7),(R (R Z5066 u84 84) u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1280 121),(R Z5693 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2581 u52 52),Z7453,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3826⟩,⟨⟨Z602,Z5209,Z602,Z602⟩,⟨Z1563,Z6749,Z1563,Z1563⟩,⟨(R u56 (R u24 Z2888 24) 56),(R Z7753 u28 28),(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩,(R Z4139 u84 84)⟩,⟨⟨Z774,(R Z5344 u90 90),Z774,Z774⟩,⟨(R (R Z1813 u100 100) u107 107),Z6892,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z3339,(R Z4419 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4491 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R Z5392 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1951 102),(R Z6957 u52 52),(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z3413⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4958,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1110,(R Z5567 u112 112),Z1110,Z1110⟩,⟨Z2336,(R Z7252 u28 28),Z2336,Z2336⟩,Z3633⟩,⟨⟨(R u65 Z424 65),(R Z5107 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1381,(R Z5826 u124 124),Z1381,Z1381⟩,⟨Z2645,(R Z7510 u52 52),Z2645,Z2645⟩,Z3874⟩,⟨⟨Z653,(R Z5246 u127 127),Z653,Z653⟩,⟨(R Z1605 u127 127),Z6786,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4248 u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4643 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,(R Z5430 u127 127),Z897,Z897⟩,⟨(R u7 Z1995 7),(R Z7029 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3458⟩,⟨⟨(R u7 Z305 7),(R Z4989 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),(R Z5619 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z7295,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3691⟩,⟨⟨(R u106 Z484 106),(R (R (R Z5137 u84 84) u100 100) u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1472 u30 30),(R Z5991 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2665,Z7605,Z2665,Z2665⟩,Z3915⟩,⟨⟨(R Z700 u110 110),(R Z5291 u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1692 65),(R Z6840 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z4288 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4904 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z943,(R Z5481 u112 112),Z943,Z943⟩,⟨(R Z2052 u38 38),Z7100,(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3524⟩,⟨⟨(R u71 Z329 71),(R (R Z5041 u112 112) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u56 (R u24 Z1200 24) 56),(R (R Z5674 u100 100) u107 107),(R u56 (R u24 Z1200 24) 56),(R u56 (R u24 Z1200 24) 56)⟩,⟨(R u57 Z2515 57),Z7378,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3763⟩,⟨⟨(R u76 Z580 76),(R Z5193 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u126 Z1536 126),Z6725,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2790 62),(R Z7734 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4075 u100 100)⟩,⟨⟨(R u71 Z733 71),(R Z5322 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u102 Z1757 102),Z6869,(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R Z3234 u64 64),Z4371⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4930 u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1053 117),(R Z5519 u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2204,Z7158,Z2204,Z2204⟩,Z3579⟩,⟨⟨(R u71 Z361 71),(R (R Z5072 u84 84) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1312 u28 28),(R (R (R Z5707 u100 100) u124 124) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2590,Z7461,Z2590,Z2590⟩,Z3830⟩,⟨⟨Z621,Z5216,Z621,Z621⟩,⟨Z1569,(R Z6754 u28 28),Z1569,Z1569⟩,⟨(R u57 Z2939 57),Z7769,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4159 u84 84)⟩,⟨⟨(R Z781 u12 12),(R (R Z5350 u90 90) u124 124),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1819,Z6896,Z1819,Z1819⟩,Z3353,(R Z4435 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4508 u100 100) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R (R Z5398 u90 90) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z6975,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,Z3424⟩,⟨⟨(R Z270 u38 38),(R Z4967 u100 100),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z5576 u127 127),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7262,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3644⟩,⟨⟨(R u65 Z431 65),(R (R Z5114 u84 84) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1388,(R Z5838 u112 112),Z1388,Z1388⟩,⟨Z2649,(R Z7564 u52 52),Z2649,Z2649⟩,Z3878⟩,⟨⟨Z659,(R Z5252 u100 100),Z659,Z659⟩,⟨Z1633,(R Z6796 u28 28),Z1633,Z1633⟩,(R u57 Z3019 57),(R Z4259 u90 90)⟩⟩,⟨⟨⟨Z35,(R Z4651 u112 112),Z35,Z35⟩,⟨(R Z913 u84 84),Z5437,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2010 71),Z7048,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3472⟩,⟨⟨(R u7 Z316 7),(R (R Z5000 u100 100) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),Z5627,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z7320,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3719⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5164 u84 84) u107 107) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1481,(R Z6395 u52 52),Z1481,Z1481⟩,⟨(R (R (R Z2716 u84 84) u100 100) u124 124),Z7615,(R (R (R Z2716 u84 84) u100 100) u124 124),(R (R (R Z2716 u84 84) u100 100) u124 124)⟩,(R Z3947 u112 112)⟩,⟨⟨(R Z704 u110 110),(R (R Z5297 u112 112) u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1700 65),(R (R Z6846 u28 28) u52 52),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4307 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4909 u84 84) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z966 u84 84),(R Z5488 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 Z2097 57),(R Z7129 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3534⟩,⟨⟨(R u71 Z333 71),(R Z5049 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1239 57),(R (R Z5680 u100 100) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2542 121),Z7416,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3780⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R (R Z5199 u90 90) u107 107),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1553,Z6733,Z1553,Z1553⟩,⟨(R u56 Z2833 56),(R Z7741 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z4097⟩,⟨⟨(R u71 Z742 71),(R (R Z5328 u90 90) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1768,Z6882,Z1768,Z1768⟩,Z3319,(R Z4387 u107 107)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4939 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u117 Z1064 117),(R Z5526 u100 100),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2210 u44 44),Z7181,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3594⟩,⟨⟨(R u71 Z367 71),(R (R Z5080 u84 84) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z5800 u107 107) u112 112) u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7469,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3840⟩,⟨⟨Z631,(R Z5226 u107 107),Z631,Z631⟩,⟨Z1579,Z6759,Z1579,Z1579⟩,⟨(R u57 Z2944 57),(R Z7780 u52 52),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4181 u84 84) u124 124)⟩,⟨⟨(R u76 Z785 76),(R (R (R Z5356 u90 90) u100 100) u112 112),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6910,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,Z3372,Z4450⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4602 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,(R (R Z5407 u90 90) u127 127),Z864,Z864⟩,⟨Z1977,(R Z6996 u28 28),Z1977,Z1977⟩,Z3430⟩,⟨⟨(R u102 Z288 102),(R Z4977 u124 124),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u24 (R u7 Z1132 7) 24),(R Z5590 u100 100),(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨Z2401,Z7272,Z2401,Z2401⟩,Z3651⟩,⟨⟨(R Z461 u12 12),(R Z5121 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1393,(R (R (R Z5852 u112 112) u124 124) u127 127),Z1393,Z1393⟩,⟨Z2657,(R Z7590 u28 28),Z2657,Z2657⟩,Z3882⟩,⟨⟨(R Z675 u30 30),(R (R Z5278 u107 107) u112 112),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1642,Z6810,Z1642,Z1642⟩,(R u57 Z3029 57),(R (R Z4268 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4670 u112 112) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,(R (R Z5447 u100 100) u112 112),Z917,Z917⟩,⟨(R u71 Z2018 71),Z7074,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3501⟩,⟨⟨(R u71 Z320 71),(R (R Z5027 u107 107) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u24 Z1183 24),(R (R Z5637 u112 112) u127 127),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2463,Z7337,Z2463,Z2463⟩,Z3737⟩,⟨⟨(R u76 Z522 76),(R (R Z5171 u84 84) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1490,(R (R Z6563 u28 28) u52 52),Z1490,Z1490⟩,⟨(R u117 Z2761 117),(R Z7625 u52 52),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z4054⟩,⟨⟨(R u7 Z713 7),(R Z5305 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6851,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R u62 Z3182 62),Z4319⟩⟩,⟨⟨⟨Z88,(R Z4915 u84 84),Z88,Z88⟩,⟨(R u24 Z971 24),(R Z5497 u124 124),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7145,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3550⟩,⟨⟨(R u24 (R u7 Z337 7) 24),(R Z5060 u84 84),(R u24 (R u7 Z337 7) 24),(R u24 (R u7 Z337 7) 24)⟩,⟨(R u121 Z1274 121),(R (R Z5687 u100 100) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7445 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3787⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z5203 u90 90),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1557,Z6743,Z1557,Z1557⟩,⟨(R u117 Z2864 117),(R Z7747 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R Z4118 u127 127)⟩,⟨⟨(R u71 Z749 71),(R (R Z5338 u90 90) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1787,Z6887,Z1787,Z1787⟩,Z3326,Z4399⟩⟩,⟨⟨⟨Z194,(R (R Z4945 u90 90) u112 112),Z194,Z194⟩,⟨(R u24 Z1077 24),(R (R Z5552 u107 107) u112 112),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2302,Z7210,Z2302,Z2302⟩,Z3611⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,(R (R Z5809 u107 107) u124 124),Z1372,Z1372⟩,⟨Z2625,Z7474,Z2625,Z2625⟩,Z3860⟩,⟨⟨Z641,(R Z5234 u127 127),Z641,Z641⟩,⟨Z1585,Z6767,Z1585,Z1585⟩,⟨(R u57 Z2948 57),(R Z7810 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4195⟩,⟨⟨(R u76 Z796 76),(R (R (R Z5362 u90 90) u100 100) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1897 u53 53),Z6924,(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z3380,(R Z4467 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25807 ok25807)
