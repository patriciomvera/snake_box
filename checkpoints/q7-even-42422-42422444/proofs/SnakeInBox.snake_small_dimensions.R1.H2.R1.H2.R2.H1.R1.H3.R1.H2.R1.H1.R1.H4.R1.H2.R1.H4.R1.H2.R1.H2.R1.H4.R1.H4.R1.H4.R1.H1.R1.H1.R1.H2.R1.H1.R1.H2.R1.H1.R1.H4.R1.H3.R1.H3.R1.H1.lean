import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s33944 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424613) (lf 8191291226307494019142) (lf 90117)) (node (lf 1466531) (lf 8264916049926136627228) (lf 1466531) (lf 1466531)) (node (lf 120410416455883) (lf 1117019159478976584) (lf 120410416455883) (lf 120410416455883)) (node (lf 8781695141208057757862) (lf 8191237155624174780436) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 106507) (lf 126452897726488) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 123157516910646) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192783) (lf 7674512142180183867400) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992432) (lf 7305631313796454940698) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161191059) (lf 981884783653765174) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 819749697698054188) (lf 12953526455) (lf 12953526455)) (node (lf 52232909905995) (lf 8560172030501967134728) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260675) (lf 8191237162221244547104) (lf 3260675) (lf 3260675))) (node (node (lf 85837127663781805736280084) (lf 10469212184) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 6644359235) (lf 8043645209526441345082) (lf 6644359235) (lf 6644359235)) (node (lf 15101321377) (lf 7231916387398939181068) (lf 15101321377) (lf 15101321377)) (node (lf 3309873) (lf 1044939578966605872) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597573) (lf 3391859) (lf 1597573) (lf 1597573)) (node (lf 56628540137507) (lf 8043618171436002656284) (lf 56628540137507) (lf 56628540137507)) (node (lf 100344827939107644646129676) (lf 1117004865827897420) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13282196222757368004680) (lf 6493974572352735019030) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 112711552966797) (lf 85771236016156) (lf 112711552966797) (lf 112711552966797)) (node (lf 11215908654132681342992) (lf 116561118134336) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728595) (lf 828747002958528520) (lf 1728595) (lf 1728595)) (node (lf 135255098540210) (lf 7453277323980437848090) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 117108525670547) (lf 105560632983563) (lf 117108525670547) (lf 117108525670547)) (node (lf 104466155454618) (lf 918828887084433452) (lf 104466155454618) (lf 104466155454618)) (node (lf 990912328639266970) (lf 5903624713299868942348) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244301) (lf 7453250308979743342630) (lf 3244301) (lf 3244301))) (node (node (lf 990878240020267148) (lf 15033171992) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042054213) (lf 981886980865081402) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789635) (lf 7453376395475658784780) (lf 15369789635) (lf 15369789635)) (node (lf 3506497) (lf 127556101013608) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409392645) (lf 3391869) (lf 1409392645) (lf 1409392645)) (node (lf 10994520702000933650442) (lf 1026906483658915868) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 130305886822541) (lf 765696606900404250) (lf 130305886822541) (lf 130305886822541)) (node (lf 130857723248842) (lf 7305703369191469744150) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 647215) (lf 15301640203) (lf 647215) (lf 647215)) (node (lf 12550856883) (lf 119860458373196) (lf 12550856883) (lf 12550856883)) (node (lf 12544308438262509879364) (lf 828753600028393480) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023607) (lf 8191291202118238208026) (lf 2023607) (lf 2023607))) (node (node (lf 819742003734659206) (lf 1026932874287022156) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7084410014100092207262) (lf 8265123224305089069100) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14832853149) (lf 7453160222693544607756) (lf 14832853149) (lf 14832853149)) (node (lf 3227927) (lf 7305793449980110340134) (lf 3227927) (lf 3227927))) (node (node (lf 12819095703) (lf 123151745351704) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 8265123235300205346880) (lf 1630279) (lf 1630279)) (node (lf 15906676963) (lf 828747003763834900) (lf 15906676963) (lf 15906676963)) (node (lf 3162443) (lf 1044949475108126800) (lf 3162443) (lf 3162443)))) (node (node (node (lf 319495) (lf 123154362793995) (lf 319495) (lf 319495)) (node (lf 90673421238059478307651596) (lf 100067101294636) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449731143) (lf 855760904141242376) (lf 7449731143) (lf 7449731143)) (node (lf 15906676909) (lf 8191237156723686408214) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731785) (lf 918828891312324652) (lf 2214731785) (lf 2214731785)) (node (lf 1396180759362191382) (lf 136354072559706) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1826967) (lf 882806691161735176) (lf 1826967) (lf 1826967)) (node (lf 2105581) (lf 104465953980448) (lf 2105581) (lf 2105581))) (node (node (lf 102814874558611) (lf 1026940571136852058) (lf 102814874558611) (lf 102814874558611)) (node (lf 141300197744817) (lf 1008906378532159542) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101321423) (lf 6272613637970259607564) (lf 15101321423) (lf 15101321423)) (node (lf 3162407) (lf 1044936280029069354) (lf 3162407) (lf 3162407))) (node (node (lf 106113677910173) (lf 10469572636) (lf 106113677910173) (lf 106113677910173)) (node (lf 40136939708425) (lf 1035944469373550664) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608643271) (lf 7674593213570546450452) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490133) (lf 999913479236993104) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 286727) (lf 3178857) (lf 8191291228506517274698) (lf 286727)) (node (lf 15235080355) (lf 6863008536317934354460) (lf 15235080355) (lf 15235080355)) (node (lf 14698520779) (lf 8412670172889455689804) (lf 14698520779) (lf 14698520779)) (node (lf 1908841) (lf 8191246162823429537812) (lf 1908841) (lf 1908841))) (node (node (lf 1155211) (lf 10469212171) (lf 1155211) (lf 1155211)) (node (lf 11879702695) (lf 136351656640566) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192777) (lf 5903633718300100444168) (lf 62128917192777) (lf 62128917192777)) (node (lf 974947) (lf 7305658335394219212826) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 100063074762763) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 8043618180232095678508) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765570287955625001034) (lf 8781541966586139164680) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3482023) (lf 8191246169420499304480) (lf 3482023) (lf 3482023))) (node (node (lf 88521223397517) (lf 954848888546885656) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161584323) (lf 954865381221662778) (lf 14161584323) (lf 14161584323)) (node (lf 15101304993) (lf 882806691430170636) (lf 15101304993) (lf 15101304993)) (node (lf 3506487) (lf 8191237171017337569328) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1597575) (lf 3539315) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 864776895194464284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306155323595) (lf 8412724220483030745172) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638249700) (lf 7305631311597431685142) (lf 15638249700) (lf 15638249700))) (node (node (lf 918828892453707914) (lf 12214951990) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 106114751783085) (lf 126456722931776) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107586627) (lf 7674539163777948139528) (lf 6107586627) (lf 6107586627)) (node (lf 2023543) (lf 891813891624452122) (lf 2023543) (lf 2023543))) (node (node (lf 14295474325) (lf 116557292929096) (lf 14295474325) (lf 14295474325)) (node (lf 4094124077) (lf 1026915279751938092) (lf 4094124077) (lf 4094124077)) (node (lf 6241869909) (lf 828743704692031500) (lf 6241869909) (lf 6241869909)) (node (lf 3162383) (lf 104465954029606) (lf 3162383) (lf 3162383))) (node (node (lf 2214846487) (lf 16643981336) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311491) (lf 954868679756546112) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 8191264172823892541452) (lf 15504007331) (lf 15504007331)) (node (lf 3178821) (lf 936856486981271620) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000343173) (lf 3506557) (lf 10000343173) (lf 10000343173)) (node (lf 102816082649251) (lf 7822338307344378200092) (lf 102816082649251) (lf 102816082649251)) (node (lf 8707854109071898132620) (lf 909820591069544490) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130857051963562) (lf 104465953898518) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1695883) (lf 917511) (lf 1695883) (lf 1695883)) (node (lf 12550824083) (lf 13691125836) (lf 12550824083) (lf 12550824083)) (node (lf 14832804051) (lf 7674593206973476683784) (lf 14832804051) (lf 14832804051)) (node (lf 206716307161204) (lf 828753601639006240) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 18143619751945) (lf 1117004867103031372) (lf 18143619751945) (lf 18143619751945)) (node (lf 864796144030826654) (lf 1008900882047959084) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832804045) (lf 6125012663782550487052) (lf 14832804045) (lf 14832804045)) (node (lf 3162395) (lf 7453376409769309945894) (lf 3162395) (lf 3162395))) (node (node (lf 1318945) (lf 954875276826345496) (lf 1318945) (lf 1318945)) (node (lf 56630151012419) (lf 9150593972437638709312) (lf 56630151012419) (lf 56630151012419)) (node (lf 15638241477) (lf 6125039689778361270292) (lf 15638241477) (lf 15638241477)) (node (lf 3375437) (lf 909834889619652676) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1368199) (lf 1138712) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 112161729380396) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966989007) (lf 7674476113383164837896) (lf 14966989007) (lf 14966989007)) (node (lf 62129856897103) (lf 8191246163922941165590) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 5436088337) (lf 981879286095626284) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091735) (lf 136354475212896) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967005383) (lf 999900281473581064) (lf 14967005383) (lf 14967005383)) (node (lf 210014640652382) (lf 936849888300892192) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 120409073868947) (lf 1026943869671735392) (lf 120409073868947) (lf 120409073868947)) (node (lf 141300197695649) (lf 1116992771199664182) (lf 141300197695649) (lf 141300197695649)) (node (lf 1843297) (lf 7305631306099873546252) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 7453376411968333201450) (lf 3309863) (lf 3309863))) (node (node (lf 105563922088092) (lf 123155772080156) (lf 105563922088092) (lf 105563922088092)) (node (lf 57729796874309) (lf 1026940568519524424) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407277777063) (lf 7674638249566820237332) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440987) (lf 8191246189211708604484) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286739) (lf 3285391) (lf 8781695136252470034526) (lf 286739)) (node (lf 15369347235) (lf 8043600157037493141532) (lf 15369347235) (lf 15369347235)) (node (lf 1679437) (lf 8486484170782192386124) (lf 1679437) (lf 1679437)) (node (lf 62129454243913) (lf 8560199058696801173524) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1155085) (lf 819740903416971292) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 119859250413626) (lf 12819226795) (lf 12819226795)) (node (lf 101553901350691461298487312) (lf 855766401699463176) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 811059) (lf 828755800259641370) (lf 811059) (lf 811059))) (node (node (lf 46731190509587) (lf 981886979388424203) (lf 46731190509587) (lf 46731190509587)) (node (lf 1414163272303001642) (lf 864785691287486508) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 122610379350219) (lf 8781559980984648679432) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178761) (lf 8560199065293870940192) (lf 3178761) (lf 3178761))) (node (node (lf 121506572230797) (lf 11543085080) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235342531) (lf 1035930175722291258) (lf 15235342531) (lf 15235342531)) (node (lf 17248821409) (lf 1044936278015803404) (lf 17248821409) (lf 17248821409)) (node (lf 3440955) (lf 8560181059691454447664) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335443) (lf 3424633) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 8265006121918684200988) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 1117015860944175200) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960227) (lf 8560009908611962896406) (lf 16040960227) (lf 16040960227))) (node (node (lf 385041) (lf 1105992) (lf 385041) (lf 385041)) (node (lf 12886352046) (lf 14227767368) (lf 12886352046) (lf 12886352046)) (node (lf 14295916691) (lf 828750301493461000) (lf 14295916691) (lf 14295916691)) (node (lf 974951) (lf 1044936278955327514) (lf 974951) (lf 974951))) (node (node (lf 30238247673875) (lf 125353654517832) (lf 30238247673875) (lf 30238247673875)) (node (lf 4094009373) (lf 7822338316140471222316) (lf 4094009373) (lf 4094009373)) (node (lf 6510321741) (lf 7453151215494289850380) (lf 6510321741) (lf 6510321741)) (node (lf 3293455) (lf 936849888703545382) (lf 3293455) (lf 3293455))) (node (node (lf 6375596055) (lf 100063074762776) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311429) (lf 105560633049152) (lf 125907840311429) (lf 125907840311429)) (node (lf 59930162520133) (lf 828744804740546580) (lf 59930162520133) (lf 59930162520133)) (node (lf 3211591) (lf 936857586492899398) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1155205) (lf 3408255) (lf 1155205) (lf 1155205)) (node (lf 6862972516324592599178) (lf 8265096193911231774748) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465227) (lf 111063023394890) (lf 5436465227) (lf 5436465227)) (node (lf 7584194605) (lf 936849887629803542) (lf 7584194605) (lf 7584194605))) (node (node (lf 1433759) (lf 16644104312) (lf 1433759) (lf 1433759)) (node (lf 1515669) (lf 125358553464916) (lf 1515669) (lf 1515669)) (node (lf 14832804037) (lf 7453250292487068925960) (lf 14832804037) (lf 14832804037)) (node (lf 17249018089) (lf 8560036935707285307424) (lf 17249018089) (lf 17249018089))) (node (node (lf 32437673615379) (lf 1026937272601968724) (lf 32437673615379) (lf 32437673615379)) (node (lf 175926223011888) (lf 837769591081353270) (lf 175926223011888) (lf 175926223011888)) (node (lf 1826911) (lf 855768600991186956) (lf 1826911) (lf 1826911)) (node (lf 3326235) (lf 8191264187117543702566) (lf 3326235) (lf 3326235))) (node (node (lf 53328528777241) (lf 1026943867054456856) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027736546106405347334) (lf 1008918473160097864) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61029942616135) (lf 7231844334202947633172) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178833) (lf 909835989131280454) (lf 3178833) (lf 3178833)))) (node (node (node (lf 40133852274697) (lf 100064886702104) (lf 40133852274697) (lf 40133852274697)) (node (lf 15906250925) (lf 125355869110316) (lf 15906250925) (lf 15906250925)) (node (lf 16040714443) (lf 5903624711100845686792) (lf 16040714443) (lf 16040714443)) (node (lf 16040911023) (lf 8560199059796312801302) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812111379) (lf 1026915282369413164) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841239) (lf 15435956326) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108007568218308758) (lf 891817188951375880) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 17249018049) (lf 891817190561988640) (lf 17249018049) (lf 17249018049))) (node (node (lf 8043618171440365453450) (lf 1117015861950873696) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1153027620231119008) (lf 8412697182392592056374) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1585320401457348640) (lf 828753600296828940) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3244331) (lf 8560199070791429079082) (lf 3244331) (lf 3244331))) (node (node (lf 123158188531868) (lf 136349911810076) (lf 123158188531868) (lf 123158188531868)) (node (lf 12101532530700077023300) (lf 1026943867054456904) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 131407143526567) (lf 909828289731313684) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342687) (lf 8191291225207982391364) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (node (lf 15369347205) (lf 7084387479601361141788) (lf 15369347205) (lf 15369347205)) (node (lf 59928820162629) (lf 9150593979034708475980) (lf 59928820162629) (lf 59928820162629)) (node (lf 66527500738633) (lf 7231817313704694988822) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81000834017446539126980612) (lf 1008892087766876188) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 12483166266) (lf 16040583343) (lf 16040583343)) (node (lf 14027440332) (lf 7674521149379438624776) (lf 14027440332) (lf 14027440332)) (node (lf 2023603) (lf 8191120065332397817882) (lf 2023603) (lf 2023603))) (node (node (lf 83418980732527781374738436) (lf 918839882200645643) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015911276699) (lf 8265006130714777223212) (lf 105015911276699) (lf 105015911276699)) (node (lf 120410684874907) (lf 8560289124092278980616) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293449) (lf 8560289137286418513952) (lf 3293449) (lf 3293449))) (node (node (lf 121506572181645) (lf 589848) (lf 121506572181645) (lf 121506572181645)) (node (lf 42336097181763) (lf 8486421110491804434490) (lf 42336097181763) (lf 42336097181763)) (node (lf 6913040483) (lf 936853185493598220) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 107764891713604) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3539321) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 918820090991411228) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 909804098395127820) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906463915) (lf 7453232285785140805654) (lf 15906463915) (lf 15906463915))) (node (node (lf 385035) (lf 14227767307) (lf 385035) (lf 385035)) (node (lf 1499315) (lf 15435874376) (lf 1499315) (lf 1499315)) (node (lf 14698569923) (lf 7453205256490795139080) (lf 14698569923) (lf 14698569923)) (node (lf 2040055) (lf 7674728324857902694426) (lf 2040055) (lf 2040055))) (node (node (lf 10256632915856673923078) (lf 981896874993221643) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 106115691372719) (lf 918828889500385324) (lf 106115691372719) (lf 106115691372719)) (node (lf 6241755165) (lf 8781316788803793485836) (lf 6241755165) (lf 6241755165)) (node (lf 3227925) (lf 891817190964641830) (lf 3227925) (lf 3227925))) (node (node (lf 14966595743) (lf 1116998268757737496) (lf 14966595743) (lf 14966595743)) (node (lf 1026932878448541828) (lf 918839884616663104) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13134604257418583777348) (lf 7674521155976508391444) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3342663) (lf 936859785516154954) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1613957) (lf 3539327) (lf 1613957) (lf 1613957)) (node (lf 59926672416811) (lf 981870488190664732) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302214727) (lf 5460866824533992112136) (lf 5302214727) (lf 5302214727)) (node (lf 1941733) (lf 1044939577221775382) (lf 1941733) (lf 1941733))) (node (node (lf 1140957193) (lf 819749699509993516) (lf 1140957193) (lf 1140957193)) (node (lf 65424633159703) (lf 123159932829786) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728711) (lf 7453277314084833198088) (lf 1728711) (lf 1728711)) (node (lf 1153058410315186360) (lf 7453277327278972731424) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 85232590957989897410068490) (lf 1117009265149542484) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691389105) (lf 864791191529979958) (lf 106115691389105) (lf 106115691389105)) (node (lf 6376087631) (lf 8191048000041778364428) (lf 6376087631) (lf 6376087631)) (node (lf 3178785) (lf 7305703380186586021930) (lf 3178785) (lf 3178785))) (node (node (lf 53330676293657) (lf 94568469331996) (lf 53330676293657) (lf 53330676293657)) (node (lf 15503843527) (lf 1117004865827602504) (lf 15503843527) (lf 15503843527)) (node (lf 61029808136231) (lf 8560009907512451268628) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375445) (lf 936859785918808138) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9740205143287027277830) (lf 116557292929048) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1433647) (lf 105565330604086) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 855765302187819016) (lf 1712209) (lf 1712209)) (node (lf 62129856913457) (lf 6125039693076896153626) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5570224147) (lf 100064886849590) (lf 5570224147) (lf 5570224147)) (node (lf 9076653869361651925158) (lf 819749695013699628) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950549) (lf 7305793433487435923464) (lf 16711950549) (lf 16711950549)) (node (lf 3187075) (lf 1044939577892864032) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236557) (lf 126453166243942) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 1026920778115612726) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212113) (lf 855777397084340236) (lf 123710025212113) (lf 123710025212113)) (node (lf 3457325) (lf 936849889374634032) (lf 3457325) (lf 3457325))) (node (node (lf 6644097059) (lf 774704902646890524) (lf 6644097059) (lf 6644097059)) (node (lf 99739700883462732043010058) (lf 1035953265466703944) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407143297191) (lf 1044939577087557652) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490145) (lf 8781695121958818873412) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155653) (lf 3457381) (lf 8560226107782356140102) (lf 155653)) (node (lf 1859747) (lf 8412490002516081475612) (lf 1859747) (lf 1859747)) (node (lf 13893214411) (lf 136347495825480) (lf 13893214411) (lf 13893214411)) (node (lf 9076843046387410583718) (lf 8560172037099036901396) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 221195) (lf 9060614168) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 125356540198966) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 8191020976244990836744) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312604388730732592) (lf 7453205266386399789082) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10403111059) (lf 1008906378532012043) (lf 10403111059) (lf 10403111059)) (node (lf 16711622839) (lf 7084387488397454164012) (lf 16711622839) (lf 16711622839)) (node (lf 52232909905947) (lf 7674737322161552801800) (lf 52232909905947) (lf 52232909905947)) (node (lf 3318163) (lf 8560172043696106668064) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663781805736280076) (lf 774704900767711256) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 97322144410151951708749891) (lf 8265006138411358617658) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 141302345490641) (lf 7305703363693911605260) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359031) (lf 7305793455477668479024) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1138823) (lf 3424627) (lf 1138823) (lf 1138823)) (node (lf 10846928735012479320070) (lf 8264979100320919928860) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 100344827939109294114897932) (lf 8265123246295321624660) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835916005) (lf 828750302432985110) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 774704907278172292) (lf 1116978478823964700) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11216124826914795126800) (lf 119859653066816) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107603027) (lf 7231817306008113594376) (lf 6107603027) (lf 6107603027)) (node (lf 991349) (lf 7674638252865355120666) (lf 991349) (lf 991349))) (node (node (lf 14295408787) (lf 112159246352456) (lf 14295408787) (lf 14295408787)) (node (lf 104466155389082) (lf 954857684640268332) (lf 104466155389082) (lf 104466155389082)) (node (lf 999919527894007962) (lf 6124985642184786214924) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260685) (lf 828759099599880230) (lf 3260685) (lf 3260685))) (node (node (lf 990879889489035404) (lf 15301640216) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55531042086981) (lf 8412724206189379584058) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789603) (lf 7674737324360576057356) (lf 15369789603) (lf 15369789603)) (node (lf 3522881) (lf 130854635896942) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431523) (lf 1035913683047874588) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854109071898132676) (lf 909811794976522266) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130857723248810) (lf 7453277321781414592534) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 81605370723245044590002182) (lf 15301959780) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 123158993305676) (lf 12282388643) (lf 12282388643)) (node (lf 12544308438262509879316) (lf 7231871349203642138632) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2039929) (lf 8560226083593100328986) (lf 2039929) (lf 2039929))) (node (node (lf 18143619768341) (lf 1026932874555457612) (lf 18143619768341) (lf 18143619768341)) (node (lf 864796144299327662) (lf 8486484153190006341676) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101305045) (lf 7674521151578461880332) (lf 15101305045) (lf 15101305045)) (node (lf 3277079) (lf 7674728331454972461094) (lf 3277079) (lf 3277079))) (node (node (lf 14966579351) (lf 125351037042712) (lf 14966579351) (lf 14966579351)) (node (lf 43435608825923) (lf 8486484164185122619456) (lf 43435608825923) (lf 43435608825923)) (node (lf 15369789637) (lf 855768601528057876) (lf 15369789637) (lf 15369789637)) (node (lf 3195211) (lf 1071971072872398928) (lf 3195211) (lf 3195211)))) (node (node (node (lf 581639) (lf 85770966892568) (lf 581639) (lf 581639)) (node (lf 11068532865973856059404) (lf 102266124582956) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7449862223) (lf 7231754255613330292744) (lf 7449862223) (lf 7449862223)) (node (lf 15906480301) (lf 8560172038198548529174) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473609) (lf 954857684640038923) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091763) (lf 125359358771296) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023623) (lf 891813890416492552) (lf 2023623) (lf 2023623)) (node (lf 2105565) (lf 882806692772347936) (lf 2105565) (lf 2105565))) (node (node (lf 120407060603027) (lf 119854284357643) (lf 120407060603027) (lf 120407060603027)) (node (lf 141300197744801) (lf 1026920777310076982) (lf 141300197744801) (lf 141300197744801)) (node (lf 14967070927) (lf 6493974566855176880140) (lf 14967070927) (lf 14967070927)) (node (lf 3211559) (lf 909831589742592042) (lf 3211559) (lf 3211559))) (node (node (lf 123705863954589) (lf 112160655638556) (lf 123705863954589) (lf 123705863954589)) (node (lf 57729796874311) (lf 116555749425224) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608643239) (lf 8781397857995132813332) (lf 128108608643239) (lf 128108608643239)) (node (lf 3539285) (lf 1044949475510779984) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 155659) (lf 3228009) (lf 8560226109981379395658) (lf 155659)) (node (lf 12013887651) (lf 7084369465202851627036) (lf 12013887651) (lf 12013887651)) (node (lf 14698537163) (lf 954875278705459276) (lf 14698537163) (lf 14698537163)) (node (lf 62129454243941) (lf 8560181044298291658772) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1269899) (lf 10470121500) (lf 1269899) (lf 1269899)) (node (lf 12819243183) (lf 105565599039546) (lf 12819243183) (lf 12819243183)) (node (lf 53331750363153) (lf 6124994647185017716744) (lf 53331750363153) (lf 53331750363153)) (node (lf 974931) (lf 7453232287984164061210) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 864793387331960843) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 8264979109117012951084) (lf 1531963) (lf 1531963)) (node (lf 12765570287955625000986) (lf 7674755336560062316552) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3514795) (lf 8560181050895361425440) (lf 3514795) (lf 3514795))) (node (node (lf 121506840682651) (lf 1026906483658555416) (lf 121506840682651) (lf 121506840682651)) (node (lf 15235326147) (lf 981886979388538938) (lf 15235326147) (lf 15235326147)) (node (lf 123709890896033) (lf 891813890684928012) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522871) (lf 8560172052492199690288) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 127005875298467) (lf 7527136358968959959068) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082829) (lf 9150593983432754987092) (lf 114912724082829) (lf 114912724082829)) (node (lf 136355080093924) (lf 7453205264187376533526) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 7527046286980775231620) (lf 12482723851) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105564995961004) (lf 12885819456) (lf 105564995961004) (lf 105564995961004)) (node (lf 1745107) (lf 8559982879317617229832) (lf 1745107) (lf 1745107)) (node (lf 991351) (lf 909828290133966874) (lf 991351) (lf 991351))) (node (node (lf 14295408773) (lf 116557561364552) (lf 14295408773) (lf 14295408773)) (node (lf 4094124061) (lf 1035922479140896812) (lf 4094124061) (lf 4094124061)) (node (lf 6241869901) (lf 855765302456254476) (lf 6241869901) (lf 6241869901)) (node (lf 3211535) (lf 882806693175001126) (lf 3211535) (lf 3211535))) (node (node (lf 6375612447) (lf 864785690750451736) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182403) (lf 981890277923422272) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859779) (lf 8781559983183671934988) (lf 1859779) (lf 1859779)) (node (lf 3195205) (lf 999906881764573252) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122437) (lf 3539325) (lf 1122437) (lf 1122437)) (node (lf 11745452195) (lf 8265060165114212745244) (lf 11745452195) (lf 11745452195)) (node (lf 8707854107422429315212) (lf 104465416757296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 882806692101259286) (lf 1941613) (lf 1941613))) (node (node (lf 1302663) (lf 1106032) (lf 1302663) (lf 1302663)) (node (lf 1515699) (lf 136353133035596) (lf 1515699) (lf 1515699)) (node (lf 14295916741) (lf 8560036922513145774088) (lf 14295916741) (lf 14295916741)) (node (lf 17249018103) (lf 7231871362397781671968) (lf 17249018103) (lf 17249018103))) (node (node (lf 1269787) (lf 981901276328181844) (lf 1269787) (lf 1269787)) (node (lf 860289795624386718) (lf 9150593961442522431532) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832803997) (lf 6272586616372495335436) (lf 14832803997) (lf 14832803997)) (node (lf 3195163) (lf 7674737338654227218470) (lf 3195163) (lf 3195163))) (node (node (lf 35736342749213) (lf 1008918473160097816) (lf 35736342749213) (lf 35736342749213)) (node (lf 12027628456416746422278) (lf 1026926275673751616) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15906676933) (lf 6493974571253223391252) (lf 15906676933) (lf 15906676933)) (node (lf 3391821) (lf 936856487383924804) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1630343) (lf 94560952975371) (lf 1630343) (lf 1630343)) (node (lf 11611234445) (lf 116559775957036) (lf 11611234445) (lf 11611234445)) (node (lf 16040730831) (lf 8559919828922833928200) (lf 16040730831) (lf 16040730831)) (node (lf 62129856897071) (lf 8560181045397803286550) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5436219409) (lf 1008900880973791243) (lf 5436219409) (lf 5436219409)) (node (lf 101717107859607) (lf 126459138850916) (lf 101717107859607) (lf 101717107859607)) (node (lf 14161600663) (lf 1044936277747367944) (lf 14161600663) (lf 14161600663)) (node (lf 25636552814) (lf 999900283084193824) (lf 25636552814) (lf 25636552814))) (node (node (lf 6862900449933387776138) (lf 1035951068658057312) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 141300197630113) (lf 8043699250522946633782) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332690051105) (lf 7453205258689818394636) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326247) (lf 7674737340853250474026) (lf 3326247) (lf 3326247))) (node (node (lf 123156108132508) (lf 125354795368476) (lf 123156108132508) (lf 123156108132508)) (node (lf 44535120437257) (lf 1035947767908483144) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805324288199) (lf 8560081965106489327636) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490139) (lf 8560181070686570725444) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548883) (lf 3309935) (lf 548883) (lf 548883)) (node (lf 1876131) (lf 8264961085922410414108) (lf 1876131) (lf 1876131)) (node (lf 44535388921925) (lf 981896876469731404) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500755017) (lf 8781559987581718446100) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 42334217805837) (lf 918820095219302428) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452267) (lf 123157785346106) (lf 16040452267) (lf 16040452267)) (node (lf 101553901350691461298454544) (lf 7231799291609604079624) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13651122103079349665842) (lf 855777398023864346) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 46731190542357) (lf 1026922976333217803) (lf 46731190542357) (lf 46731190542357)) (node (lf 1414163272303001626) (lf 7527136367765052981292) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 122610379350171) (lf 8191291192222633558024) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211529) (lf 8781559994178788212768) (lf 3211529) (lf 3211529))) (node (node (lf 88521223348365) (lf 12214255640) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235375299) (lf 102262098165818) (lf 15235375299) (lf 15235375299)) (node (lf 141302345375905) (lf 882809989965053964) (lf 141302345375905) (lf 141302345375905)) (node (lf 3473723) (lf 7674755358550294872112) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 1035927981061849222) (lf 8412580074508629049372) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793849485) (lf 1035953266137808996) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040960171) (lf 828753600967917590) (lf 16040960171) (lf 16040960171))) (node (node (lf 647185) (lf 1138760) (lf 647185) (lf 647185)) (node (lf 12886352044) (lf 14630469704) (lf 12886352044) (lf 12886352044)) (node (lf 1794259) (lf 855771899257683976) (lf 1794259) (lf 1794259)) (node (lf 974903) (lf 909831588668850202) (lf 974903) (lf 974903))) (node (node (lf 30238650343447) (lf 126452897726536) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115691405495) (lf 8043699245025388494892) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510321693) (lf 7674512144379207122956) (lf 6510321693) (lf 6510321693)) (node (lf 3326223) (lf 999900283486847014) (lf 3326223) (lf 3326223))) (node (node (lf 10805829787) (lf 102259413696536) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182341) (lf 1116998268757803072) (lf 125908377182341) (lf 125908377182341)) (node (lf 59930430971973) (lf 7231799298206673846292) (lf 59930430971973) (lf 59930430971973)) (node (lf 3227975) (lf 999907981276201030) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 3441023) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 8412670146501176623132) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 114361558278224) (lf 5436465223) (lf 5436465223)) (node (lf 7315693645) (lf 1044936278686892054) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695903) (lf 16643981323) (lf 1695903) (lf 1695903)) (node (lf 12349489300) (lf 126458065109076) (lf 12349489300) (lf 12349489300)) (node (lf 14295802005) (lf 855780695350837256) (lf 14295802005) (lf 14295802005)) (node (lf 141303956185273) (lf 7453250305681208459296) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 50031738740763) (lf 1035944471588290644) (lf 50031738740763) (lf 50031738740763)) (node (lf 175926223011872) (lf 864791188845625398) (lf 175926223011872) (lf 175926223011872)) (node (lf 6510338139) (lf 7305604284502109274124) (lf 6510338139) (lf 6510338139)) (node (lf 3391773) (lf 8560226090190170095654) (lf 3391773) (lf 3391773))) (node (node (lf 35736342732817) (lf 123152819290136) (lf 35736342732817) (lf 35736342732817)) (node (lf 12027736546106338197510) (lf 1026932871938015304) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029942616103) (lf 7305631310497920057364) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244369) (lf 936857586895552582) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9739988966106397196292) (lf 102263641554968) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130304007577741) (lf 126455380754476) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972615) (lf 6124985639985762959368) (lf 14966972615) (lf 14966972615)) (node (lf 131407076245678) (lf 8191291199919214952470) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 3422724115) (lf 94565516541963) (lf 3422724115) (lf 3422724115)) (node (lf 135802505322663) (lf 136354877866086) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843413) (lf 909831587460890632) (lf 1843413) (lf 1843413)) (node (lf 17248821441) (lf 909831589071503392) (lf 17248821441) (lf 17248821441))) (node (node (lf 8043618172539877081226) (lf 1117015862219309152) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1153027620231053472) (lf 981884781841825846) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1585320401457250336) (lf 7305658327697637818380) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260715) (lf 8560226092389193351210) (lf 3260715) (lf 3260715))) (node (node (lf 1335331) (lf 6715389547731715719196) (lf 1335331) (lf 1335331)) (node (lf 12101532530700077006856) (lf 1035951066443415624) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 127008828350631) (lf 936849887495585812) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408225) (lf 8560226106682844512324) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 1876101) (lf 837755297430192156) (lf 1876101) (lf 1876101)) (node (lf 44535388872717) (lf 8486529206778466173004) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642313) (lf 7305604289999667413014) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 95118293049477) (lf 1026906486276390940) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 136351925076026) (lf 1450033) (lf 1450033)) (node (lf 123159329751244) (lf 8559964864919107715080) (lf 123159329751244) (lf 123159329751244)) (node (lf 1859795) (lf 8560054946807259938842) (lf 1859795) (lf 1859795))) (node (node (lf 10182981044251920580612) (lf 954868679756480523) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015911211163) (lf 8412580083304722071596) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253867210) (lf 8781695088973470040072) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326217) (lf 8781695102167609573408) (lf 3326217) (lf 3326217))) (node (node (lf 720662262378037388) (lf 13690830872) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 46734412128323) (lf 8043735281518988918842) (lf 46734412128323) (lf 46734412128323)) (node (lf 6913024067) (lf 999903580276899852) (lf 6913024067) (lf 6913024067)) (node (lf 3375425) (lf 108864403341382) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 32438613270563) (lf 954848888547246108) (lf 32438613270563) (lf 32438613270563)) (node (lf 121510062301325) (lf 909808496441638932) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040878251) (lf 7674593214670058078230) (lf 16040878251) (lf 16040878251))) (node (node (lf 647179) (lf 14630469643) (lf 647179) (lf 647179)) (node (lf 1532083) (lf 917576) (lf 1532083) (lf 1532083)) (node (lf 14698569875) (lf 7674566185375712411656) (lf 14698569875) (lf 14698569875)) (node (lf 16712130743) (lf 8560172040397571784730) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256632915856606773254) (lf 981896878281670732) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691372703) (lf 8043735273822407524396) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305051) (lf 5682272791614206427148) (lf 15101305051) (lf 15101305051)) (node (lf 3277077) (lf 909831589474156582) (lf 3277077) (lf 3277077))) (node (node (lf 10671579287) (lf 112155286896664) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276495052932) (lf 8043735284817523802176) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130307766132963) (lf 8191029990041315360788) (lf 130307766132963) (lf 130307766132963)) (node (lf 3408201) (lf 999910180299456586) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1105927) (lf 9059893259) (lf 1105927) (lf 1105927)) (node (lf 59926403964941) (lf 8412724189696705167388) (lf 59926403964941) (lf 59926403964941)) (node (lf 6375989323) (lf 5682227753418909384712) (lf 6375989323) (lf 6375989323)) (node (lf 1941709) (lf 7305793441184017317910) (lf 1941709) (lf 1941709))) (node (node (lf 2214731789) (lf 837764092583575563) (lf 2214731789) (lf 2214731789)) (node (lf 1396146124410372118) (lf 125358956118106) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1728663) (lf 7674638242969750470664) (lf 1728663) (lf 1728663)) (node (lf 892989) (lf 7674638256163890004000) (lf 892989) (lf 892989))) (node (node (lf 87421711769747) (lf 1008926169741606923) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115691389089) (lf 918834384642572342) (lf 106115691389089) (lf 106115691389089)) (node (lf 12913153249393756454942) (lf 8559982881516640485388) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211553) (lf 7453277332776530870314) (lf 3211553) (lf 3211553))) (node (node (lf 87045020344130017658339344) (lf 100066027552796) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1035941177349128326) (lf 981901273039798344) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 65427854647335) (lf 8781370836397368541204) (lf 65427854647335) (lf 65427854647335)) (node (lf 3391829) (lf 999910180702109770) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9195012228) (lf 119855827861528) (lf 9195012228) (lf 9195012228)) (node (lf 3288719403) (lf 12214403126) (lf 3288719403) (lf 3288719403)) (node (lf 53331750412365) (lf 7231790284410349322248) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856716849) (lf 6272613645666841002010) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10134659219) (lf 918834388870463542) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 7822239236948668891180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16644833492) (lf 7453367386077380771848) (lf 16644833492) (lf 16644833492)) (node (lf 3195139) (lf 1071961175657136160) (lf 3195139) (lf 3195139))) (node (node (lf 15944730714125) (lf 1117019160754192486) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 864793387868880954) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212065) (lf 7305676342096147333132) (lf 123710025212065) (lf 123710025212065)) (node (lf 3506477) (lf 1044936280431722544) (lf 3506477) (lf 3506477))) (node (node (lf 3422904355) (lf 7527046286976412385308) (lf 3422904355) (lf 3422904355)) (node (lf 12175202411205714526218) (lf 125351842578504) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 135805189808295) (lf 7305793440084505690132) (lf 135805189808295) (lf 135805189808295)) (node (lf 3514795) (lf 7674755370644922777670) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3506533) (lf 8560289158177139441734) (lf 286725)) (node (lf 11476983971) (lf 8486276978811053899804) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 8043735291414593568844) (lf 120410282221763) (lf 120410282221763)) (node (lf 9076870068535266164902) (lf 7453376399873705295892) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 352267) (lf 7516389387) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 126456051843126) (lf 7449468967) (lf 7449468967)) (node (lf 62127843418185) (lf 8559955857719852957704) (lf 62127843418185) (lf 62127843418185)) (node (lf 974965) (lf 8191075029336124031002) (lf 974965) (lf 974965))) (node (node (lf 12013723795) (lf 1008906381418037302) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184567) (lf 837764093523214380) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909840411) (lf 8191246156226359771144) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 7453376406470775062560) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663780156267462668) (lf 819740897712504856) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13356277955) (lf 8412580091001303466042) (lf 13356277955) (lf 13356277955)) (node (lf 123710025113761) (lf 7453277316283856453644) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408183) (lf 7453367408067613327408) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204359) (lf 3473779) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 8412553052910864777244) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082885) (lf 8412697198885266473044) (lf 114912724082885) (lf 114912724082885)) (node (lf 136355080093924) (lf 855771900197208086) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 918820095354028164) (lf 11543085067) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11216124835161333678096) (lf 123158187999296) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5704933443) (lf 7305604282303086018568) (lf 5704933443) (lf 5704933443)) (node (lf 958565) (lf 8191147086930162090010) (lf 958565) (lf 958565))) (node (node (lf 10537312389) (lf 112155286896651) (lf 10537312389) (lf 10537312389)) (node (lf 102816283967642) (lf 981879282807144492) (lf 102816283967642) (lf 102816283967642)) (node (lf 1810525) (lf 6272559594774731063308) (lf 1810525) (lf 1810525)) (node (lf 3293453) (lf 7305703377987562766374) (lf 3293453) (lf 3293453))) (node (node (lf 1302559) (lf 15435874328) (lf 1302559) (lf 1302559)) (node (lf 97926090784102505085681668) (lf 1026922977138868282) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892579) (lf 8560181039900245147660) (lf 1892579) (lf 1892579)) (node (lf 3547567) (lf 891820490707484740) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3441021) (lf 4630683653) (lf 4630683653)) (node (lf 11611234467) (lf 85769423749148) (lf 11611234467) (lf 11611234467)) (node (lf 8117504253868195217548) (lf 101165808132128) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130857723052202) (lf 7674638250666331865110) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1302667) (lf 15435874315) (lf 1302667) (lf 1302667)) (node (lf 12282388627) (lf 125358016593996) (lf 12282388627) (lf 12282388627)) (node (lf 12544308434414017740820) (lf 7305658325498614562824) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1693419988264583272) (lf 8781587012478017601562) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 13745439023113) (lf 112159246647372) (lf 13745439023113) (lf 13745439023113)) (node (lf 864796144299327646) (lf 981879284283686956) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15101305037) (lf 8559964867118130970636) (lf 15101305037) (lf 15101305037)) (node (lf 3293463) (lf 8191237165519779430438) (lf 3293463) (lf 3293463))) (node (node (lf 14966841503) (lf 126450682888216) (lf 14966841503) (lf 14966841503)) (node (lf 56629748359235) (lf 8412724209487914467392) (lf 56629748359235) (lf 56629748359235)) (node (lf 130307766132933) (lf 7305604288900155785236) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244363) (lf 1071984267011932264) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122439) (lf 1105944) (lf 1122439) (lf 1122439)) (node (lf 11068532865974057410572) (lf 105564659515436) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14027448523) (lf 7305541231908302716936) (lf 14027448523) (lf 14027448523)) (node (lf 1957999) (lf 7453376400973216923670) (lf 1957999) (lf 1957999))) (node (node (lf 5435957257) (lf 954857688331354156) (lf 5435957257) (lf 5435957257)) (node (lf 101717107957911) (lf 126458870415456) (lf 101717107957911) (lf 101717107957911)) (node (lf 1630359) (lf 909828288926007304) (lf 1630359) (lf 1630359)) (node (lf 1941725) (lf 891813892027105312) (lf 1941725) (lf 1941725))) (node (node (lf 120409073885339) (lf 119856096477274) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115288670369) (lf 1035927976699035702) (lf 106115288670369) (lf 106115288670369)) (node (lf 14967070879) (lf 828750301761896460) (lf 14967070879) (lf 14967070879)) (node (lf 3227943) (lf 999903582290165802) (lf 3227943) (lf 3227943))) (node (node (lf 123708011454623) (lf 116558702215196) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535120453641) (lf 1117009263874179144) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805726957799) (lf 7453250299084138692628) (lf 135805726957799) (lf 135805726957799)) (node (lf 3359067) (lf 1071984267414585448) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286731) (lf 3342697) (lf 8560289163674697580624) (lf 286731)) (node (lf 15235113123) (lf 819740898920677404) (lf 15235113123) (lf 15235113123)) (node (lf 14698504387) (lf 9150539935839179931724) (lf 14698504387) (lf 14698504387)) (node (lf 66527500755045) (lf 7674755343157132083220) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1400971) (lf 774704900767711243) (lf 1400971) (lf 1400971)) (node (lf 16040468655) (lf 12482838586) (lf 16040468655) (lf 16040468655)) (node (lf 101553310987325458780586000) (lf 6493929528659879837704) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974899) (lf 8560036932408750424090) (lf 974899) (lf 974899))) (node (node (lf 7748434236364146507923) (lf 918836583665713163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064422427) (lf 8412553061706957799468) (lf 33539064422427) (lf 33539064422427)) (node (lf 12765570287955624935450) (lf 8191264170624869285896) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3547567) (lf 7674755349754201849888) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 85769423388696) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 1008908577555415098) (lf 13624729795) (lf 13624729795)) (node (lf 17248821457) (lf 909828289194442764) (lf 17248821457) (lf 17248821457)) (node (lf 3359035) (lf 7453376415266868084784) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335435) (lf 3375481) (lf 1335435) (lf 1335435)) (node (lf 127005875364007) (lf 7822284264148849655836) (lf 127005875364007) (lf 127005875364007)) (node (lf 121509793849541) (lf 1026937270790029396) (lf 121509793849541) (lf 121509793849541)) (node (lf 16644907238) (lf 7674566193072293806102) (lf 16644907238) (lf 16644907238))) (node (node (lf 139275) (lf 12483387450) (lf 139275) (lf 139275)) (node (lf 11879694508) (lf 136352327729216) (lf 11879694508) (lf 11879694508)) (node (lf 14698586323) (lf 6125039683181291503624) (lf 14698586323) (lf 14698586323)) (node (lf 8121147495) (lf 936849887898239002) (lf 8121147495) (lf 8121147495))) (node (node (lf 954848892909928580) (lf 123154362794056) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362575917) (lf 94565516771372) (lf 4362575917) (lf 4362575917)) (node (lf 6241869853) (lf 7231790286609372577804) (lf 6241869853) (lf 6241869853)) (node (lf 3244303) (lf 891813892429758502) (lf 3244303) (lf 3244303))) (node (node (lf 2080595991) (lf 1008900880973791256) (lf 2080595991) (lf 2080595991)) (node (lf 125908377247941) (lf 1026926274868215872) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859747) (lf 8781587004781436207116) (lf 1859747) (lf 1859747)) (node (lf 3342661) (lf 1044942878038360132) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221568645) (lf 3359103) (lf 13221568645) (lf 13221568645)) (node (lf 12550791339) (lf 8486421093999130017820) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898083468) (lf 1044931878425788464) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194661) (lf 891813891356016662) (lf 7584194661) (lf 7584194661))) (node (node (lf 1433735) (lf 917515) (lf 1433735) (lf 1433735)) (node (lf 12416606357) (lf 119860995244116) (lf 12416606357) (lf 12416606357)) (node (lf 14295916693) (lf 828755799051681800) (lf 14295916693) (lf 14295916693)) (node (lf 16712130793) (lf 7453232291282698944544) (lf 16712130793) (lf 16712130793))) (node (node (lf 32437673631771) (lf 1008922874092453972) (lf 32437673631771) (lf 32437673631771)) (node (lf 1581121) (lf 1026915280557473836) (lf 1581121) (lf 1581121)) (node (lf 14832738461) (lf 6493947545257412608012) (lf 14832738461) (lf 14832738461)) (node (lf 3244315) (lf 8191246172719034187814) (lf 3244315) (lf 3244315))) (node (node (lf 35736342749209) (lf 1026932871938015256) (lf 35736342749209) (lf 35736342749209)) (node (lf 98531217785703672605851654) (lf 954875276826345544) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1062977070778040516) (lf 828750302298767380) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3457357) (lf 999906882167226436) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122313) (lf 94567328481304) (lf 1122313) (lf 1122313)) (node (lf 15906218155) (lf 119858310889516) (lf 15906218155) (lf 15906218155)) (node (lf 13893198023) (lf 5534689829625983565832) (lf 13893198023) (lf 13893198023)) (node (lf 13503521126143398363182) (lf 7674755344256643710998) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1204243) (lf 1008900883859898412) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 15301738596) (lf 135802102669463) (lf 135802102669463)) (node (lf 16577716423) (lf 1071957875511640072) (lf 16577716423) (lf 16577716423)) (node (lf 25636552798) (lf 1044936279357980704) (lf 25636552798) (lf 25636552798))) (node (node (lf 8043492070650799079562) (lf 123154362925152) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 869299194036617376) (lf 8412670160794827784246) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332689952801) (lf 8560009903114404757516) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162411) (lf 7674755355251759988778) (lf 3162411) (lf 3162411))) (node (node (lf 1008911880453079196) (lf 126454307012636) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 57729259970569) (lf 119854284357704) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608413863) (lf 104465953882132) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277151) (lf 7674755369545411149892) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548899) (lf 3342703) (lf 548899) (lf 548899)) (node (lf 1417349) (lf 8412535038512355262492) (lf 1417349) (lf 1417349)) (node (lf 44535388921869) (lf 8412724216084984234060) (lf 44535388921869) (lf 44535388921869)) (node (lf 66528037642341) (lf 8560226080294565445652) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 80999653353768227677749252) (lf 954848892238331932) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 125356808634426) (lf 12819226791) (lf 12819226791)) (node (lf 123709085573325) (lf 7305586267904576503816) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023651) (lf 7453250302382673575962) (lf 2023651) (lf 2023651))) (node (node (lf 46731190509573) (lf 102262098051083) (lf 46731190509573) (lf 46731190509573)) (node (lf 1414163272302936090) (lf 7822284272944942678060) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 122610245066907) (lf 8560226073697495678984) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 8560226086891635212320) (lf 3227913) (lf 3227913))) (node (node (lf 121506840682645) (lf 12482723864) (lf 121506840682645) (lf 121506840682645)) (node (lf 8338874188302428700867) (lf 1116994970222919738) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9445746397716005126304) (lf 891817189219811340) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3506491) (lf 8191264192615101841456) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597603) (lf 3473785) (lf 1597603) (lf 1597603)) (node (lf 1035927981531652230) (lf 8486367050803601473564) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121510062301381) (lf 666607519493423112) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906660555) (lf 7231871356900223533078) (lf 15906660555) (lf 15906660555))) (node (node (lf 90119) (lf 13691314252) (lf 90119) (lf 90119)) (node (lf 1466419) (lf 15033172040) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 7231844327605877866504) (lf 1728707) (lf 1728707)) (node (lf 7986798647) (lf 999903581216423962) (lf 7986798647) (lf 7986798647))) (node (node (lf 84022336846697872777953286) (lf 9329049672) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115691405487) (lf 8265060173910305767468) (lf 106115691405487) (lf 106115691405487)) (node (lf 6241820749) (lf 8191020978444014092300) (lf 6241820749) (lf 6241820749)) (node (lf 3178773) (lf 1044936279760633894) (lf 3178773) (lf 3178773))) (node (node (lf 10805829783) (lf 105557948629016) (lf 10805829783) (lf 10805829783)) (node (lf 1026937276964839618) (lf 7822338327135587500096) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 107598678076773038304280644) (lf 7305586274501646270484) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260743) (lf 1044943977549987910) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1220741) (lf 3473791) (lf 1220741) (lf 1220741)) (node (lf 33538393350187) (lf 954848890426392604) (lf 33538393350187) (lf 33538393350187)) (node (lf 6376005711) (lf 111063426048074) (lf 6376005711) (lf 6376005711)) (node (lf 7315693613) (lf 909831588400414742) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695919) (lf 16644137080) (lf 1695919) (lf 1695919)) (node (lf 1499191) (lf 14227996756) (lf 1499191) (lf 1499191)) (node (lf 990909030104334484) (lf 7231916385199915925512) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17249018041) (lf 828759099197227040) (lf 17249018041) (lf 17249018041))) (node (node (lf 85231410240267290920763402) (lf 116557293158484) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926222913568) (lf 8043645207327418089526) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510338127) (lf 7453178237092054122508) (lf 6510338127) (lf 6510338127)) (node (lf 3490077) (lf 8560289140584953397286) (lf 3490077) (lf 3490077))) (node (node (lf 53330676293661) (lf 1117015860944044056) (lf 53330676293661) (lf 53330676293661)) (node (lf 13893165251) (lf 1035940071326974024) (lf 13893165251) (lf 13893165251)) (node (lf 57731273252903) (lf 7453205263087864905748) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260753) (lf 1044943977952641094) (lf 3260753) (lf 3260753)))) (node (node (node (lf 79791760533807327459983364) (lf 9060286488) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15906218125) (lf 11543642156) (lf 15906218125) (lf 15906218125)) (node (lf 16040714439) (lf 6493920521460625080328) (lf 16040714439) (lf 16040714439)) (node (lf 62129856946225) (lf 8560226081394077073430) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1812127763) (lf 1116987274916986924) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322647) (lf 16643981424) (lf 135802505322647) (lf 135802505322647)) (node (lf 2040021) (lf 936853185225162760) (lf 2040021) (lf 2040021)) (node (lf 141303889002688) (lf 936853186835775520) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1286173) (lf 125351842578443) (lf 1286173) (lf 1286173)) (node (lf 1153027619828400288) (lf 8412724203990356328502) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1585320401323032608) (lf 7453232280287582666764) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3309867) (lf 891813893100847152) (lf 3309867) (lf 3309867))) (node (node (lf 2886000675) (lf 6862963500321660567580) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 123152819290184) (lf 1663051) (lf 1663051)) (node (lf 135805726941383) (lf 909831588266197012) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440993) (lf 8781587035567761784900) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 1204357) (lf 1204357)) (node (lf 125355869618308) (lf 7527109337371195686940) (lf 125355869618308) (lf 125355869618308)) (node (lf 100344827939109294114947140) (lf 1026932872743518284) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751488355205487820872) (lf 7453178242589612261398) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 112710479093893) (lf 1035913685262712860) (lf 112710479093893) (lf 112710479093893)) (node (lf 62126769446959) (lf 12885491776) (lf 62126769446959) (lf 62126769446959)) (node (lf 15034097870) (lf 8781325793804024987656) (lf 15034097870) (lf 15034097870)) (node (lf 1859763) (lf 8781415875692177211418) (lf 1859763) (lf 1859763))) (node (node (lf 10182981046451145187332) (lf 981890277923356683) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 102816351084699) (lf 8486367059599694495788) (lf 102816351084699) (lf 102816351084699)) (node (lf 999920078253867162) (lf 5534689831825006821388) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178765) (lf 828755801064947750) (lf 3178765) (lf 3178765))) (node (node (lf 990879889489084564) (lf 14227767320) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 46734412161093) (lf 954865383100809274) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504023779) (lf 7305793435686459179020) (lf 15504023779) (lf 15504023779)) (node (lf 3408193) (lf 111063426596938) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 981870486714122268) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323533) (lf 936830094205911060) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040681643) (lf 7453250300183650320406) (lf 16040681643) (lf 16040681643))) (node (node (lf 385055) (lf 15033491552) (lf 385055) (lf 385055)) (node (lf 1466531) (lf 16643981384) (lf 1466531) (lf 1466531)) (node (lf 1744981) (lf 8191075019440519381000) (lf 1744981) (lf 1744981)) (node (lf 2023655) (lf 7453376403172240179226) (lf 2023655) (lf 2023655))) (node (node (lf 12282159251) (lf 1008918473160097803) (lf 12282159251) (lf 12282159251)) (node (lf 105015911309487) (lf 8265096202707324796972) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832853205) (lf 7231799293808627335180) (lf 14832853205) (lf 14832853205)) (node (lf 3162391) (lf 1044939578295517222) (lf 3162391) (lf 3162391))) (node (node (lf 12819095707) (lf 116553870278680) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172895966150788) (lf 8412670166292385923136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108474425541) (lf 8559964871516177481748) (lf 128108474425541) (lf 128108474425541)) (node (lf 3457353) (lf 1071967774337515594) (lf 3457353) (lf 3457353)))) (node (node (node (lf 73735) (lf 1105931) (lf 73735) (lf 73735)) (node (lf 59926672416781) (lf 9150593952646429409308) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449731147) (lf 5903588682303826657288) (lf 7449731147) (lf 7449731147)) (node (lf 1941677) (lf 7453367393773962166294) (lf 1941677) (lf 1941677))) (node (node (lf 3288473613) (lf 864785690750451723) (lf 3288473613) (lf 3288473613)) (node (lf 1396180759362289702) (lf 126458467762266) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1827015) (lf 8560081958509419560968) (lf 1827015) (lf 1827015)) (node (lf 761917) (lf 8560081971703559094304) (lf 761917) (lf 761917))) (node (node (lf 102815008792731) (lf 1008926172627337306) (lf 102815008792731) (lf 102815008792731)) (node (lf 141300197744825) (lf 954863182198407222) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321435) (lf 8781343810401557757964) (lf 15101321435) (lf 15101321435)) (node (lf 3244321) (lf 909828291207708714) (lf 3244321) (lf 3244321))) (node (node (lf 87046200935750735069642768) (lf 102265050841116) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 44535120453701) (lf 1008922871206674504) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118798918) (lf 828753600833699860) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424597) (lf 1044946176975896650) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9195012228) (lf 123154362794008) (lf 9195012228) (lf 9195012228)) (node (lf 3288719399) (lf 116560447045686) (lf 3288719399) (lf 3288719399)) (node (lf 53331750412361) (lf 7305577260705321746440) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129454063665) (lf 828750302701420570) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403094675) (lf 954863185889493046) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 8043600165833586163756) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794139) (lf 7674728314962298044424) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 7305793446681575456800) (lf 3227907) (lf 3227907))) (node (node (lf 33537051025421) (lf 136348502524016) (lf 33537051025421) (lf 33537051025421)) (node (lf 5033746499) (lf 7527136375461634375738) (lf 5033746499) (lf 5033746499)) (node (lf 15101321425) (lf 7453250294686092181516) (lf 15101321425) (lf 15101321425)) (node (lf 3178801) (lf 891817191635730480) (lf 3178801) (lf 3178801))) (node (node (lf 1368227) (lf 7822194192156302082076) (lf 1368227) (lf 1368227)) (node (lf 12175256455500821782538) (lf 1117018059967332424) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 9076870068535266394310) (lf 7453367392674450538516) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375461) (lf 8191264204709729747014) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 548869) (lf 3424615) (lf 8781650087062056714310) (lf 548869)) (node (lf 12013854883) (lf 774704905331245084) (lf 12013854883) (lf 12013854883)) (node (lf 13758980291) (lf 8265096220299510841420) (lf 13758980291) (lf 13758980291)) (node (lf 9076870067985174806694) (lf 7674737328758622568468) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 614411) (lf 136348502523928) (lf 614411) (lf 614411)) (node (lf 11879702699) (lf 12214730806) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192781) (lf 8781316786604770230280) (lf 62128917192781) (lf 62128917192781)) (node (lf 958547) (lf 828753601236353050) (lf 958547) (lf 958547))) (node (node (lf 14161207443) (lf 1026920779927552054) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 7822257251347178405932) (lf 16711688377) (lf 16711688377)) (node (lf 50033349713947) (lf 8560181037701221892104) (lf 50033349713947) (lf 50033349713947)) (node (lf 3449251) (lf 7674737335355692335136) (lf 3449251) (lf 3449251))) (node (node (lf 88521223397525) (lf 85766739034136) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624713411) (lf 918836583665827898) (lf 13624713411) (lf 13624713411)) (node (lf 15101305041) (lf 8560081960708442816524) (lf 15101305041) (lf 15101305041)) (node (lf 3424567) (lf 7674728336952530599984) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335431) (lf 3506547) (lf 1335431) (lf 1335431)) (node (lf 10847144912193109417990) (lf 837755300114546716) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 121510062301387) (lf 981901274516242516) (lf 121510062301387) (lf 121510062301387)) (node (lf 136355080093924) (lf 7231844335302459260950) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 918828891447050372) (lf 11543863340) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11216124835161333661712) (lf 125357211287616) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5704933395) (lf 7453178234893030866952) (lf 5704933395) (lf 5704933395)) (node (lf 958549) (lf 8560081968405024210970) (lf 958549) (lf 958549))) (node (node (lf 117108525670533) (lf 112159514787912) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575931) (lf 1008900880974020652) (lf 4362575931) (lf 4362575931)) (node (lf 6510321755) (lf 6493920523659648335884) (lf 6510321755) (lf 6510321755)) (node (lf 3326221) (lf 7453277330577507614758) (lf 3326221) (lf 3326221))) (node (node (lf 2214846491) (lf 917528) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289283) (lf 918839882200711232) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 7674755338759085572108) (lf 15504007363) (lf 15504007363)) (node (lf 3457347) (lf 909834889216999492) (lf 3457347) (lf 3457347)))) (node (node (node (lf 9463472261) (lf 3473789) (lf 9463472261) (lf 9463472261)) (node (lf 12550774955) (lf 1116978477548503068) (lf 12550774955) (lf 12550774955)) (node (lf 8707800064226900869260) (lf 909815093511405600) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 129757540335786) (lf 8560081966206000955414) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1433739) (lf 15436177510) (lf 1433739) (lf 1433739)) (node (lf 12550824099) (lf 126457528238156) (lf 12550824099) (lf 12550824099)) (node (lf 12544308438262509764628) (lf 7453232278088559411208) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1693419988264583272) (lf 8781650062872800903194) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 18143619768329) (lf 112157702848523) (lf 18143619768329) (lf 18143619768329)) (node (lf 864796144299262110) (lf 8412724198492798189612) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101304989) (lf 5903651734897633214476) (lf 15101304989) (lf 15101304989)) (node (lf 3326231) (lf 8560172046994641551398) (lf 3326231) (lf 3326231))) (node (node (lf 8191210140627843104918) (lf 7516782616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 56630151028807) (lf 1008911877164236864) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906709733) (lf 7453178241490100633620) (lf 15906709733) (lf 15906709733)) (node (lf 3342667) (lf 891820491110137924) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1237127) (lf 196619) (lf 1237127) (lf 1237127)) (node (lf 11879686315) (lf 11543314476) (lf 11879686315) (lf 11879686315)) (node (lf 14027448519) (lf 7453115184498247565320) (lf 14027448519) (lf 14027448519)) (node (lf 7584211047) (lf 7674737329858134196246) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288604689) (lf 981879282806915083) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091751) (lf 15033303136) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023575) (lf 936849886690279432) (lf 2023575) (lf 2023575)) (node (lf 17181802716) (lf 909828290536620064) (lf 17181802716) (lf 17181802716))) (node (node (lf 120409073901723) (lf 1117012563684425818) (lf 120409073901723) (lf 120409073901723)) (node (lf 141300197695665) (lf 100063074910262) (lf 141300197695665) (lf 141300197695665)) (node (lf 1008928926708908190) (lf 855771899526119436) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260711) (lf 7453367404769078444074) (lf 3260711) (lf 3260711))) (node (node (lf 123708011454621) (lf 119857237147676) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729259986953) (lf 1008926169741606984) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407277777095) (lf 7453277320681902964756) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391835) (lf 7674737355146901635140) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548875) (lf 3244399) (lf 8781695128555888640080) (lf 548875)) (node (lf 1417379) (lf 7527091322972686172188) (lf 1417379) (lf 1417379)) (node (lf 8043708269824413548682) (lf 8265123241897275113548) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528037642343) (lf 8191264177221939052564) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1663115) (lf 774704907143184412) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 116560715481146) (lf 11745452199) (lf 11745452199)) (node (lf 101553901283135817486237712) (lf 828744803935240200) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811091) (lf 6494019610548032061466) (lf 811091) (lf 811091))) (node (node (lf 1220629) (lf 954865381221548043) (lf 1220629) (lf 1220629)) (node (lf 32439015923739) (lf 837764096207568940) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765561280206010400794) (lf 8560199052099731406856) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3383707) (lf 8191264183819008819232) (lf 3383707) (lf 3383707))) (node (node (lf 121506572230805) (lf 1116978477548142616) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161600707) (lf 1026922976333332538) (lf 14161600707) (lf 14161600707)) (node (lf 15101206689) (lf 936849886958714892) (lf 15101206689) (lf 15101206689)) (node (lf 3391803) (lf 7674737344151785357360) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597579) (lf 3408249) (lf 1597579) (lf 1597579)) (node (lf 819750800901554310) (lf 8043645193033766928412) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130305886871749) (lf 8412724223781565628506) (lf 130305886871749) (lf 130305886871749)) (node (lf 16644907236) (lf 8191075027137100775446) (lf 16644907236) (lf 16644907236))) (node (node (lf 253969) (lf 12885426187) (lf 253969) (lf 253969)) (node (lf 105564995961004) (lf 13690830920) (lf 105564995961004) (lf 105564995961004)) (node (lf 14295916739) (lf 6493974564656153624584) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 999900282681540634) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 125353386082376) (lf 1237015) (lf 1237015)) (node (lf 4362575901) (lf 1116987273641525292) (lf 4362575901) (lf 4362575901)) (node (lf 6510321749) (lf 7305577262904345001996) (lf 6510321749) (lf 6510321749)) (node (lf 3260687) (lf 909828290939273254) (lf 3260687) (lf 3260687))) (node (node (lf 6375596059) (lf 100060390408216) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289221) (lf 1035933474257174592) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 6493929535256949604372) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 909835988728627270) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (node (lf 12550758563) (lf 918820093407363100) (lf 12550758563) (lf 12550758563)) (node (lf 1695823) (lf 12752191605) (lf 1695823) (lf 1695823)) (node (lf 7584194637) (lf 909828289865531414) (lf 7584194637) (lf 7584194637))) (node (node (lf 1695879) (lf 1138800) (lf 1695879) (lf 1695879)) (node (lf 1466517) (lf 123159530176596) (lf 1466517) (lf 1466517)) (node (lf 117112149942421) (lf 7305676339897124077576) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130745) (lf 7674593220167616217120) (lf 16712130745) (lf 16712130745))) (node (node (lf 50031738724379) (lf 1026937269984591883) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738221944865) (lf 7084387493895012302902) (lf 35738221944865) (lf 35738221944865)) (node (lf 8265136760400524181660) (lf 828747003226963980) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3277083) (lf 8560181054193896308774) (lf 3277083) (lf 3277083))) (node (node (lf 35736342732825) (lf 112157702848536) (lf 35736342732825) (lf 35736342732825)) (node (lf 12027736542807803314182) (lf 981896874993221704) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892455) (lf 855771900062990356) (lf 1892455) (lf 1892455)) (node (lf 3490125) (lf 1044942878441013316) (lf 3490125) (lf 3490125)))) (node (node (node (lf 40133852209157) (lf 100064618266648) (lf 40133852209157) (lf 40133852209157)) (node (lf 11879686285) (lf 123156845821996) (lf 11879686285) (lf 11879686285)) (node (lf 14966972619) (lf 5682263782215928414216) (lf 14966972619) (lf 14966972619)) (node (lf 16040911055) (lf 8191264178321450680342) (lf 16040911055) (lf 16040911055))) (node (node (lf 1543675923) (lf 1026915279751708683) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841255) (lf 136354743648356) (lf 105015642841255) (lf 105015642841255)) (node (lf 14966907031) (lf 882809989696618504) (lf 14966907031) (lf 14966907031)) (node (lf 17249018081) (lf 1071957877122252832) (lf 17249018081) (lf 17249018081))) (node (node (lf 8043618172539944263818) (lf 123152819290123) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1153027620231119024) (lf 8265123229802647207990) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1585320401457348688) (lf 8781370831999322030092) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195179) (lf 8191264189316566958122) (lf 3195179) (lf 3195179))) (node (node (lf 123158188531870) (lf 10469900316) (lf 123158188531870) (lf 123158188531870)) (node (lf 57729796874249) (lf 1117012562409111624) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407143526599) (lf 891813891221798932) (lf 131407143526599) (lf 131407143526599)) (node (lf 3318163) (lf 8560199085085080240196) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441009) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1876141) (lf 819740901605031964) (lf 1876141) (lf 1876141)) (node (lf 42336231399437) (lf 8486511192379956658252) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454227529) (lf 8560289130689348747284) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 81000833945388945089052676) (lf 981870490002604060) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 126456320278586) (lf 16040452263) (lf 16040452263)) (node (lf 123159329751244) (lf 7453160220494521352200) (lf 123159329751244) (lf 123159329751244)) (node (lf 2023635) (lf 7674611231267590848538) (lf 2023635) (lf 2023635))) (node (node (lf 10182728842672787832836) (lf 105562176553024) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1414162721943142426) (lf 8043645201829859950636) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245001371) (lf 8781587002582412951560) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260681) (lf 8781587015776552484896) (lf 3260681) (lf 3260681))) (node (node (lf 121506840682637) (lf 12885426200) (lf 121506840682637) (lf 121506840682637)) (node (lf 1613893) (lf 8043699252721969889338) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 909831587729326092) (lf 1859683) (lf 1859683)) (node (lf 3522875) (lf 8781560002974881234992) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7158066364012550996100) (lf 3506553) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 9150449837458353291292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306155323589) (lf 891789699885613068) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906660523) (lf 7305658333195195957270) (lf 15906660523) (lf 15906660523))) (node (node (lf 253963) (lf 14228185172) (lf 253963) (lf 253963)) (node (lf 3959873587) (lf 15301640264) (lf 3959873587) (lf 3959873587)) (node (lf 1728659) (lf 7305631303900850290696) (lf 1728659) (lf 1728659)) (node (lf 16712130791) (lf 7305793443383040573466) (lf 16712130791) (lf 16712130791))) (node (node (lf 10256524826167014998022) (lf 954875280517398604) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115691405471) (lf 8412634126500250615852) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241820701) (lf 8559955859918876213260) (lf 6241820701) (lf 6241820701)) (node (lf 3195157) (lf 1071957877524906022) (lf 3195157) (lf 3195157))) (node (node (lf 12819112095) (lf 1026926274868150296) (lf 12819112095) (lf 12819112095)) (node (lf 954875284410613892) (lf 8043699256020504772672) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13134604257418583777378) (lf 7453160227091591118868) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3293511) (lf 1071965575314260038) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 3506559) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 8412697168098940895260) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 1044946172076949578) (lf 7449747535) (lf 7449747535)) (node (lf 7315497005) (lf 936853186164686870) (lf 7315497005) (lf 7315497005))) (node (node (lf 927837191354269830) (lf 819749693805658123) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 30239992635415) (lf 136353669906516) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827027) (lf 7305703361494888349704) (lf 1827027) (lf 1827027)) (node (lf 16712016057) (lf 7231916398394055458848) (lf 16712016057) (lf 16712016057))) (node (node (lf 85232590831888008332066826) (lf 116555749425163) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1441187618913386528) (lf 8412580088802280210486) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6510338079) (lf 7674539165976971395084) (lf 6510338079) (lf 6510338079)) (node (lf 3522845) (lf 8781650069469870669862) (lf 3522845) (lf 3522845))) (node (node (lf 35736342700049) (lf 125351842578456) (lf 35736342700049) (lf 35736342700049)) (node (lf 15503777987) (lf 112157702848584) (lf 15503777987) (lf 15503777987)) (node (lf 56631493189671) (lf 7674566191972782178324) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342673) (lf 1071965575716913222) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9740205138888510980100) (lf 112159246352408) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062946280693907596) (lf 136350985551916) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040845519) (lf 828743704423596040) (lf 16040845519) (lf 16040845519)) (node (lf 62129856913489) (lf 8560289131788860375062) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3422740499) (lf 864791188308672523) (lf 3422740499) (lf 3422740499)) (node (lf 135801968320663) (lf 7084369473998944649260) (lf 135801968320663) (lf 135801968320663)) (node (lf 2040033) (lf 1044939576282251272) (lf 2040033) (lf 2040033)) (node (lf 3162371) (lf 999903581619077152) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236565) (lf 1117018061242564708) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 1008906379606097974) (lf 1597507) (lf 1597507)) (node (lf 15101321437) (lf 828755799320117260) (lf 15101321437) (lf 15101321437)) (node (lf 3391789) (lf 909828291610361904) (lf 3391789) (lf 3391789))) (node (node (lf 3422871587) (lf 7084324429206577840156) (lf 3422871587) (lf 3422871587)) (node (lf 50032947060803) (lf 1117015860944044104) (lf 50032947060803) (lf 50032947060803)) (node (lf 135805726941351) (lf 936853186030469140) (lf 135805726941351) (lf 135805726941351)) (node (lf 3473761) (lf 8560289157077627813956) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 1335429) (lf 1335429)) (node (lf 30239724199971) (lf 7822257242551085383708) (lf 30239724199971) (lf 30239724199971)) (node (lf 100344827939109294114947084) (lf 1035940071998275660) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282160193960349040712) (lf 8559982887014198624278) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112711552835717) (lf 85770967580700) (lf 112711552835717) (lf 112711552835717)) (node (lf 62126769446957) (lf 112163071557696) (lf 62126769446957) (lf 62126769446957)) (node (lf 15034097868) (lf 5903651732698609958920) (lf 15034097868) (lf 15034097868)) (node (lf 1728691) (lf 7305703371390492999706) (lf 1728691) (lf 1728691))) (node (node (lf 10537312403) (lf 1008911876090232843) (lf 10537312403) (lf 10537312403)) (node (lf 104466155454634) (lf 864785693971841068) (lf 104466155454634) (lf 104466155454634)) (node (lf 999920078253801626) (lf 5682263784414951669772) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195149) (lf 7305676356389798494246) (lf 3195149) (lf 3195149))) (node (node (lf 990879889489084556) (lf 14630469656) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55530505183301) (lf 8265123232001670463546) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876195) (lf 7453367388276404027404) (lf 1876195) (lf 1876195)) (node (lf 3440961) (lf 114361961480272) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630585349) (lf 3375485) (lf 4630585349) (lf 4630585349)) (node (lf 10994466657705893576714) (lf 1008892084880998428) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121509793800333) (lf 909809595953266710) (lf 121509793800333) (lf 121509793800333)) (node (lf 15235375275) (lf 7231916392896497319958) (lf 15235375275) (lf 15235375275))) (node (node (lf 647199) (lf 15033171979) (lf 647199) (lf 647199)) (node (lf 1466515) (lf 116561923440716) (lf 1466515) (lf 1466515)) (node (lf 46734814781461) (lf 8560009900915381501960) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781943) (lf 7674737332057157451802) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282224791) (lf 1008918476045942860) (lf 12282224791) (lf 12282224791)) (node (lf 105015911309471) (lf 9150539918246993887276) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832853197) (lf 7305586270103599759372) (lf 14832853197) (lf 14832853197)) (node (lf 3211543) (lf 1071961176059789350) (lf 3211543) (lf 3211543))) (node (node (lf 14966579355) (lf 119852807815192) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276964839556) (lf 954868681635692608) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15638241507) (lf 6125012668180596998164) (lf 15638241507) (lf 15638241507)) (node (lf 3490121) (lf 999913478834339920) (lf 3490121) (lf 3490121)))) (node (node (node (lf 188423) (lf 100064886702087) (lf 188423) (lf 188423)) (node (lf 11068532865974057410602) (lf 8486529180390187106332) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 6375989319) (lf 828739306377019400) (lf 6375989319) (lf 6375989319)) (node (lf 15906676941) (lf 7674728322658879438870) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957261) (lf 918828887084204043) (lf 5435957261) (lf 5435957261)) (node (lf 1396180759362289686) (lf 14630649946) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 2023647) (lf 104465953783816) (lf 2023647) (lf 2023647)) (node (lf 1711431637323710524) (lf 8781442900588476366880) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 120407194837147) (lf 1026940568519524363) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691323553) (lf 981884780365283382) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025195727) (lf 6125039685380314759180) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277089) (lf 936849888971980842) (lf 3277089) (lf 3277089))) (node (node (lf 87046201075363972919787536) (lf 105563585773596) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57729259987013) (lf 1026937269984591944) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777123) (lf 7453232284685629177876) (lf 131407277777123) (lf 131407277777123)) (node (lf 3473749) (lf 1071967774740168778) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1138699) (lf 125353386082328) (lf 1138699) (lf 1138699)) (node (lf 7449485359) (lf 119858981978166) (lf 7449485359) (lf 7449485359)) (node (lf 62127843434569) (lf 7453151213295266594824) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488510992464) (lf 855771900465643546) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013707411) (lf 981884780365135883) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 8264961094718503436332) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52233044189211) (lf 8191237149027105013768) (lf 52233044189211) (lf 52233044189211)) (node (lf 3252619) (lf 7674728328156437577760) (lf 3252619) (lf 3252619))) (node (node (lf 18143888187405) (lf 136348770959472) (lf 18143888187405) (lf 18143888187405)) (node (lf 5570617411) (lf 7822284280641524072506) (lf 5570617411) (lf 5570617411)) (node (lf 17248821471) (lf 8191120057635816423436) (lf 17248821471) (lf 17248821471)) (node (lf 3211569) (lf 909831590145245232) (lf 3211569) (lf 3211569))) (node (node (lf 1400995) (lf 8043555121041219354652) (lf 1400995) (lf 1400995)) (node (lf 12175256455500754599946) (lf 126451354222664) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9076870068535266394278) (lf 7674728321559367811092) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391845) (lf 8560199086184591867974) (lf 3391845) (lf 3391845)))))))
set_option maxRecDepth 524288 in
private def p33944 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46b61b281eea1ef43dc06151ab8502431a8d4c7b10f8720f43e151a7811a0a1c06b50f986ca07a23d9c0c321f204da396c0c30e521cb441d882b0e221ecc1e5800700ed46961f5848ca347035415651a190a21ba28cfc03b0131462607184592311466e228805d06fa466a8cec05d23370f941e6519981c6117c2ea9188a32f030c396912d00ed46562c7849c8e671ccc061519384a60ab28c8c4d309f5463e02e8147026d463606882aca31744b43e9518987ce1bfe02e86fea30f1ca406150c9a19208928c2c12909a9208642188210d25460e070807980ba01e23b4c14701c209f43b4518180ba00fc1f68074a20315b424950dd869a0ac23b4c05d22021fbc3b482230022001486e510180ba1c643a29100a1ef43dc113517f84de0ab28bec0d105611d363a0874ca1cb005c06190e50df545ee3f78774a2f303ec86647b98f321ee28bbc3590561443e88780c2a2eb1cac0615143a286045a8b9d12f03b545c602e80d9012a01d48b7d12d0e4142ee03490baa2db06f41458346847b021411e51538d46454a8b5c32706a145a6428878f90861e3a8b3c7410eb945964088772a2c708fc04a91618eea1fbc392515f84de0aaa88dc08904de446a8aec8310f3d456e13782b28e071c0c3eb5159851208ba363c6c722af1b7c417884310811b2635186c88e171c2c3f050bb851242ea8aad0890ae1454e35586c6a2a309bc0d150b390a21f9e42187e68f1b45143c6884f216520c641988308e631cc4061514f821e0b4a8a6c6a30d561b2636484a30a5220bc26187db90861f6a83cc76d20f20a82862c45b2189429e1a890a70f19452e0f38372a29306f41a551478c1a40d28a2c2b70625450e39b883d0e25450623580d6a27f11dc2b350cd80ce0704866513d86b607a289dc23f018643943b7513990761db289bc62f0bfd012e025807ca26b0d341a1513383ea17641145131818643dc863476590561d92897c75d225b20ac38a512180c24482895c05f018643e409d5129909e1e32893c58f03dd4496069834aa1ff1dbc87f82a2a247012403e5121807a01ca38fc83d0e3d430e86182a2a0731a4c36f9039103d447e42686eca15f1a8c857884d8dbe40e4426511da04a1ff288dc05101454466042806103ea441411f8763222f20f43b750f7a1ee1d9288ac1e706e9444e0309104a223069c0bc80c3012e443e394883b0e3943ce044804701451c16023804903411c0e06187050e651be63b087690df21c0c38887b721e5443639680c28dff030c394872d0df21bfc38887b321e743cc03b510b81860f34396910990561eca883c7690fde1eda882c1f50449440e1be83d2a20301cc0018134a1ff20f43bf50fd809201ea87dc08f08ca035a87ad0f501851d064158740a1f31d0487bc82b0e5943d6397907102691e063818780a1e7001c1e650bf8112064c85f50f190761cf2877c0732183030c8608710a1db20443a750eb85aa0d0a874c1ad0269439e41d87608e9720f43a547af90761eba872c83d0e55438e1af8346a1c31d640ee416f811605ba86fc0fb02811d0e3a188110ecd437609a807321b71cf441d8710a1b3076c86bc11721ab1d6c869c83d0e6d43463818768a19f011c03d50cd85d20502865c28b055943263b480c30e061cc20b9c08b02e5431e0fa822282e7040c0b950c58542430e061877d218320ec39450bf809e028a85ec069052a42ee0fe822e903301a414a81fd04611c263848818a1731aac37590270d8942de026807c868b022c0b94343868a03441a1478b81a60d1a386c70d0f15081e10382090d411c2e3858836a16b14cc0e88570a1671e6c1a950b18d5a184c362470f905a1c3c42690af8d561bb2383c8310e0e1e7c1a850ad85720b4a855c7f90e161e841a950a9a0c600da853c70f0f3542963cd90a38e1e213484f50a183fe014410e509f8d661bb23c1c84f0f0542762b7909b8fb6210c3f950998d461b2284bc53f0dcd208e41186928fbb20cc3ee50958fd61fec3ca47e5909e1f92849c7070f0e0b7a848c29104a1423e2a4865f075a110a846c65b0a7e1024221508b8ade422641888330fe9421e00e8033076d4216100908383fe0c92840c6e30a8a07c483fc1eb036e0dba825c38d209541f6377862ea0f70a8c3b0907990761df283bc0d303d541d603586bd07b541ce3da907190221d0a837c06b08da0f6c836c5e10bd61a82835c0c9019e00da834c64d20cf1a942dc90658dbe20044198844a0c7080410186a0a0c31b5c27d505f836a07a282ec47701ad416e2a28448a0b31144248505781f604b282ac6630dcd414e2c29048a0a30ac406881eca09f0d94158504d851a19ca825c08f08da103a2c1c5930b161b9a2bcc5830af21b9a824c469093915ee0dc81e903d61bcc2bd86e6a087023c1c39042a08f119c822c06b070a0f6a03ec06500f9410e2128465081d410625a84b7207940fe36f83511082210c3ce503d8436084c01b503b8a9a1b9a81cc84f107d40de1028250a06b1a8c36385b7206720bc3ffc8430ffd40c636f87791036211a817c663205b1514373502b8d3e049416950298dd6409e4169025909e2132811c10b02d9408634d86970c0617f414b822ea03f1a8c80ec6af0d91406e25784b1006d406615b9017864e0c4280ac64f0a62107212fc29f0ca2097a362c6a30d89404e24284891831) (ReplayFast.packedGroup 6 0x3dfa8b8c8410ff215ba1ccc3991ec50f0e3b3907102750e6679d83c307320b548b851898ee21d94890517183ea09f48b8823f04ae365a1e1c3c31efd461e0fa824122e31dc43b28222a2c7051c87443c387863d8a8acc175014544f62c0858f1ede11547b65133893a47d424c5119809e064c8f5476d85a237921e1cf3b237a0e641e18cf318aa3acc3b68ef28e2b1b0417c43c383ea021413e806105aa33cc75980e322421d8c8688765222e1c6411f8253217e37d4078803d23ee1bec03b81451caa0f0c905910c87870f0c38a5111844e441c1e6510f81ea04ea881c2d11e5d440607591c08ec309ec3b050fd8102443a864c061219143de03090f6a103036c888506f810e462280ac27d23311be603186f8909f0e34837484b81ca4692424c4552201211e04391ae908b018c899484388b6440a41fc08122e120f62a69080907706a48e548338352463a3b4c1a90ed120ae229919c904702048cf481b8502446203bc05d00ed01ce02e807280eb017403a415581060552111c061044502660408098847f021411f41578106055a0acc08302b10f3e03183ce879b018c1e64095810202521fdc08707f50f2e03183ca87a7018c1e943d180c60f42114c061045108960308224844f0184113413b80be04ea09bc05f026d04e602f8138826b017c09a43f9810e0fe21fec08707f9025e0408096902b121c80a44c58d4e1312263c6a7098d130e35384c28483021412043ff810e0ffa260c6a70981097e196825e8b731a942dc45b58d4a16d22dbc6a50b6d204e03390fc902320cc41148079066201a3c3c8330f0d200641988009017210c41f47cb90861f2a3bbc8430eed1d4e42187528dfb20ac37e47fb9056202a39cc82b0e711f0641d91868def20ec37b47a590761f023d1c7a50f451e5e3d287968eaf1e943ab47f98ff61fe23f5c7fb0fd51f863fd87e08f9f1fec3e747bf8ff61efa3aac7fb0ea90e0e40d83828f9b206c3e647bd90361ef2401c81b10051c0642787008f331e6440a480d8f3220323f8c7990fe11f5e3cc87d68f5b1e643d647ef8fde204a3f6c8110fd91d7e408875e8df720f437d47ab907a1eaa36fc84b0dbd210642486de907f210436f4829907e1b7a413c8470dbd209642286de8d2720a4349481f904e1a4a3d3c8250d251c0640f869287071e9c1c140178e02005a37ec6fd002d1bee37d80168def1bdc00b472b81c20174395512180c246aa874c0f500be43a2882c1a72409431e0349158a12306dc89e5079811a4242207c08f081d02ae04480aa814f0224053422f80d208ba11bc069046d08ce0348232846301a4118423580d208d2128c08d04a140de046903687b701ac1ed414180ce0502052c0890149028e04480a28153022405450238116408a0b6c08b02d905ae045816a82e3022c0b84775853245021ccc3991e763dfc7598f6304fa020c0fa91631de6039c83c8d9704ae05e411f87750fde1c9404a8039007601f467950799efe458c7798eb31ec6315403d8cf30edb09643a48df48ec341e411f474985a23e7239bc45f0e2b13947e8425981ce069c0fa808304fa0184078814902ee47fc01e9121069e1c443898715107620f441586f70e921d843b687370eba005c9028157220a431c11f811903ba166c254830f0d6a09642979038a2c73d8c0fa8eb301063dfc13e92071bea47ec6cb80dd04ae01040bd9162a3f7481c6fa8eb300f633cc7bf8f6323f6482e0d784e11fb547ee01e80e301e207d4041827d00c213942708fd101863f6a8b9c65f0dcd1cae8b980728e53038c01e80f123f5030e22f80c321921ca4395883b107a1c4437d8077078a005a904cc7f02f6319a903c1b521bf019c86f5205810603c40bb8154a40716ac01b5201887212628ffc0e3029205dc8b99120a3fb038c8fdd14322411de640d8778a3f3371c1688eaaa3ef038c89051f5887a160a8f9c3690dce197c10e51eb8112029405181eb23d607a2816c6f3205947c603381b5028147be0cd8980a3db47b40bc81771a6147b66b5817b1ba91dfe1688dd48edf08fc3b78775107a1fbc3bf8725054202541a691b280f7011c033807aa3d71bcc817439980960e628f2c66308850e661cc8f3b1efe3acc7b18cf31caa018413e80831f3a07d407181ad23d6051c0a28ef323ca37d28f5d1eb23cd1cf607a81ad0e2220ec39e918ea3d703d40d691e981c60184890871110761cf409b51e785a237d28e0d1c108aa15b4394883b0eb21f440ef829f092147960c990bf23ae094c7ed823f0ede20f4395877f23820a847ec834d23c7163c0f851e185a2377a8efc2d11bcd47760f891db8b1247662c886e6a3af06e42c081ea87333cec7bf8eb31ec633cc72a8d9700c209f404181f501c606b407a803b04ae08fc88c87710ede1dd42e7882b107a1fbc37e87150e561dfc392801700ee030c151809907320f0c23f8fc91fa2411c7ec51d58ace474e2598520a2cb197413b474fa2ca1d3a8e8c6e306dd1f1e3cc87c6a39f1c748e6c83b0e91472e07781430269472604581bf2375471e14482aca38b07f410e51c3818619ec394883b0efa0a928e0c0eb08aa030a8dfc58f03d51cbe39780c2a37b011c03e51bb88d2035a887d10f01311cee408873aa37319ec24751b78f5e1c428dac74b0f6146ce0ba81e8a363104424c5167a2ce077a8d7c37d07fd)) (q (ReplayFast.packedGroup 6 0xe643948f2119a247a43b651fd836e44628f4ce9501e200f48f48ed302ee05248fe51e99d2a03c48cf8e3d035a05148f452278e2248968788136a33f0d6c8cc4e1384ea1b9a62bc19908760292394d19f237a489439492268ee744a441447298ee648948cf83990e520b4462b4e0f81ce07d4030827b010a08fc3b89117225a1d048ba8073089e000c01f8499087220cc72e4e05807e01ca62bc1a701ce07d413d80850112315c0a481471b6e019c0e084e109ca383c702845f219217643ba8e1298af07240288c572466206c36b91598b9e18b262bc0510392315c8ac923384a6028c053843b033948c61c283b6a45f00d41dc522d834e039c0fa806104f608fc90987711cda1d0407a8832a457418c10e4773a33e46f49128773244f329c913922985a2371a913c1f504f6052401e91f70e221c4c873913921a601441119113047e090435a825304aa0adc051831302ea1e4408b878701de0b7a3b9d225233e0e64394805105a21dca909c27b010a08fc87f8771222e44b48ba847f00f11dce0d380e700c209ec0428089242605240a38e0d1b6e019c3b984e50f821ccc70287110f720f9403b80070795484e0d380e7039207d4030827b010a02244329227130248a411f8253242548a60308771222e44b48ba91f70ee5489e0d38085011205d40bb80a30ee6094c89d4c5798ae09647085225a33e46f41cc80c3194e3a0c0db835b03d244640ba8dc7233200f470e814501de47f283dc27d0ba619e483d8224a3eb43c439a519f80123a2a89ac455226a07147ca5135889e115c06b82991f2d44163e090e08e530e6400480c305a21ca286bc2990ce53b3686b81dc9a2304dc3a681568ee7113c706845508ae383c70981c51d991ca60e481f504f61ca4688823f04a61dca688c08901ce069c030827b010a445c8bd9175237a31fc0a18c9700ce070427091f51a1a118c688472983ea09ec394823f04a607243b9c0512426028a394c0e7034e07d413d87710ee61d94876875f04460b548de8c7f02ee44140ed830b22691c961718325068d05f615d8324818700240fa827b010a467c07180c30e52311c6b58257007608fc3b090ff22f61c9441180950c9e14e40be91aaa4330c2c1a35217a27208fa907c07300763632904c1f521ce44e4875c22304820b546d4c30b06811ca6061919f00120e6439481b701c607d413d876f1b1a06dc0fa8061010a0d6c8bc81ef1a8206b42c785811b4e36a422a873121a245ec875515981c607d413d881b047e43fc3b8861124091ca600481f5233e0e640db876f01861ca46c6476f81c609ec042825700761dba394c1b706b63d42061c72901863b9a3bfd0d1241d030e394808504f600240fa919f01c645643bf806101e200f40a28e2b09ca13847828f0f035e030a8acc729243245623a7c1550e9e09028acc729233e014400481f504f6375407891f7007a1c44389913921a608fc1299159022d1ca68cf80e3001207d40428399036e1ca490492171be2051472781b723d60bc41695209836e038c030827b010a0d6c0f781e90a8e064c8cc922500a24822912c03d028a163c2c085911cda39bc37381af08aa470472e910d07d648368968076a41336dc2c785911c1a1b9c91284110ad206b42c085911c1e1b9c22a84410f8237f43e8884aa35f11d48224729836e46bc39451eba41a0502394c051223247ac6f881750e5146be0db835b235d43ae11190eb048146be8d781e903de151c8ec519f8012467c90480dd0096319a904c1f504f6012c6338257047e45ec3929209242b0b44672519fa42a0e648cf80eb237a342c67281b706b6449a8cfc399001246f4028922704a6029c8cf8ce4a3eb0a6406b844f08ee1cc40d78d0ca33f10440db835b03de47d4685919f192e46661749198a33f15a41ad81b703ea018413d8085035a160468684550e621f0486887d10446124416a919ea44f01440db81f504f6021411f876121fe1dc41a6876503de088c16a8ce5233e342c2c191f5244b09d4053519f8cf6344414c919f0681488e18580d50681488621e80a69f7b46747de521985a23b9a904cc672412486463f521f8f461b7a90ec1b71c71486e0db81e8a433010404a5217a17e064c1298761069a07a290ad1bd197143fe13d90ff047d484e053854d0339484632d86e6a1d70c2c875520f88be1cc2906c10505a5482e32f903a8e8744843a190e89d9b0a6406b4ddf8b920eea663c7210e72045a004c0091d9a0e640258cc71bbe3cba902d12d00f147860d38177007a1caa6efcddf23c147fe21c80a6a31f0e141dd4ddf81ce069c0bb8149007a01cc3958711069a43c48e68ddf220a45861858342a20702548b0823e8013463c0044f5183d238e60f785470341377e16a82e91c72051487440099aea037412b827b010a440c6ef817b00820254390871d225a44e411f80090096331c03981451c7213842728f511e9206bc22f87c0a3f7193c81c51ab8dbe1e8c1a9518fa31e0e648d58f2ea3970e2c1c486a0a383014413a8441014d46be02882750cb6029a8d5c2d5036e0ba488c8e391bbe46f466380e3028a00f48d2c07321b643a28cfc2cb0649463e8c78f2ea33b0a641a4518fa37a331c0718399036e463c88c8ddea31f0d6c0db81e902ea463c71c9199a19a04141928342a31f00f407881452287450c03943998732) (ReplayFast.packedGroup 6 0x31546cb803b00e61c44389871721ce1f0438f90d30ebe4484889844f05aa1ad42548df5240e3bcc0bc809703ba10442b4847b09363f62254d1cd095113be140808500c21dc488b912d0eca45d403980792226113c01f803b078e173c6cf90451b410f260048f3b246e06647ce826f07923bcc27791e68cd3196c32344ef81e200f40bb914287930224033828103ea021403081b5217e37d4078803d00e61c4487387c10dee444c22783c901ae3f441468fdf09de118c7ed44a981e205ec37b8157012e04642cd83c909520e6c334472b8cb640ea0ccd1ef1f3a06648ad8d970eda479a0ccc34d1f3a0d941b38ef323c237d43b78d9704de013c05180a702ea066439586e7007e11047e45237801248f4909474f992e33948bc923718fe0c2c078874ea47b012c91e523f86b2466291ecf5b19c948ee1ac81b7236648b2914d22922e9464e8c9823ea1c343c487052398b3e173291bc1c105160d641748340a467069c0d68e2aa1d70a040fa808500c24434398876522f643aa916c1b706be0a2c14081f5035a03d43a7830b06820b54874873f24530aac88b8253047d488e0258ca6a427012c67951fd851a0ab28faccf3237a365a8f7c1ad1ca947b60d38ef2a20703440f44f3b8012440c79d51df86be3c9a8b0c283221944f606a849683db16140f65103851645dc7975051a0a20acc2c5c5930b1609cc37343618dce0d8415751018a921b9a87fc175223542460db8fbd86be3e5e1458f8c9f2b0d7c90d4f8d868e3e161a48f7785820c927adc3591e4f0a2c1584f21866e035a76cc2710c8e1a741694ea1851607148dd4e43838a0e62707c6731c0b1694323425d86f20f2a024c07d130201240cd400984ba00247bb4d858f321daa3bac1c100ce1dd266cc1dd012e1c7c3ad400984ba00247ae477fa3960eea3b7c03b02f21caa3b0c47721ad1cf613e85d30cf219b2334c3830f4d0e6614c905c869f167c32342598b4a180a061d0d30231002612e8eab001207d413e825904ae097406181791e421dbc01c807d19c9096612e8eab04ba363406181a701ce0214004827d00c209741cc91bd19ca09640a481471be2393c0e080fb0282138416a84e51f7644843bf8fae84b3069c12c834f1c9e070402780e703ea021413e80610e7a3ee433480a3014e05d421c8fa7007e01cc38887170f821d7c22781dd0ad21272334c1f5010a09f40308253047e1d8487f881b0ee2445c1a6876522ea448433482d51f791cf602780e7010a484c12980a7082244042708fba8e5344bc0ee434f825e096402781a701ce0d3c7078253014e10e439e8e051f4d0d3e09781a701ce021413e80611f7248b412980a708221cf488080791f760f9426e8fae84b3314412c8df084bb0e64394825d1e4e3a846c2834f1db2012c66c91df24461db26f3c0db0e261c5c38f875f012e076c295903e869f3d6c7508d85069e33648ef835b03ea0a04078817b0eda051472182e909c23e540d791610e9d30e68fa81168edf00ec06c91028edb05ec078803b01b2450a1a7c35b036e42440f785472246068212ec729073200243b6825d04fa3a546aa81f52452039c0bf80410edd09766f38c391afa09740a481471bca45e471e425d807605e462481a701ce1cac039834f0e221c4c38b91cd0e3e434c3af8095012e077412e85310dbe1e5c7b38de522f238f407a8769203205527b3c0f1022d30e613e81f5187200ec7904c39987209641688d309bcf379c6688f671f1a3e1471e4f8d8286448c6f24f6f8836025a7b3cde71afa05e40e4898105a2066a6f3cde71ede00e47c6807d1ecd3e4e8bc8d309f1b3dbc0a18f8d05a231fa7c6c03900f93dbe0fa827d1e42319c7b78d411f0b43347b8c01d00f93dbe13e81f51e42050c8918d309ecf319c64b804122f231fa6f3c2d11bcd3c8607381790edd379e0e491ed23dd1dbe12b91028edb002439483990eda3a546aa8e8303ea06dc025876f194d1db6004827d00c21ca41cc8083018635f476980dd06b6012c668876d1bce38f417484e109ca3dbc7b481af202a3dc4745c6d70611379e1ad81b7010606b40a28de5224e35f401d835b1eda379c3e0871100ee0fac1f783e51ece3dc47b48057070a134c83083b70776197c82d4de7836e113c89e845503e23dbc0ca91d48edb012c668803b01ba09f4039871321a61db471e82e922f247c46f280ed0e851db601d80730e220d6c0db808300c206b43e0913d03dd1d0e0bd811680133a2c0048f208e530e648de87291e4e3a847ad8cd90e863b64911876d1f26488c07081a701060a040fa806101123e1403987110e26473487391390f82434c89091130482113c15b86b51f1a390c16f8067038245e43c280d71bce1f9c14c80f102ee04647cb86f702ae129423185290a113e3607a91fc9f0b0a040fa8061007200fc7c28439014e094c11f881b0ee2445c2e7912d22ea411c03c83c71f19488e0a481471bce45e4721476d81c2069c04492231c8607048bc8de7007a069c04191e1069a1db2911c0f523fa00f48ef51fda44e01ca3a1cea11eb6467c8fe8e431bce051401e8742a26741c400b4743810606b491980f5050207d43a182d506b606dc0f481750e9e488c899523588ce125a919c35b036e02243b68f92a3d3172489ac6d70c5d1db6072828100c201cc38892090f82033489a4729a37a))) (q (q (ReplayFast.packedGroup 6 0x1840428dd501f6050416a91310e6e3f6a392c1990012012479d8c9705e20c340e18dd4861f16b4901430d8afa11a42b391d50a7e126a178c28103ea0184042884505160bc40d281c1038a39bc14580851be238ac77342f1908a36dc14081f500c20214392876f01f645e40a08fbb1dce3ee462882f105ea136c0d584550ada13943508731221a1f043978faf0b2e45ec88487d10fda0f941e885db079609042ad8849091a0dfc187830d09fe47ea3b7c28b050207d4030808524661dbc737c1471c9e39bc715c35924511dbe145828103ea01840428df11dce1cc41ac876e8e4b1384422828b050207d4030808524661c94398917b04820c2c78781471c56393a787c1f505020214030873122f60904185828b1dce38ae1ac83468e4b0a2c71581471c9e0d643928348908b36dc14081f500c202148f6884501a237540e18fd91fb61154782c73122f6464a750cea108aa117c7fd4ea1a012114c7fe4e558bde17d43504845a3da0a040fa8061010a0a6c6ea80fb02820b5436084e11fb23bcc62a8fdb08aa15b47ce87310f821cbc17284db09ca43448bd87d10fda1a847e882290482156c2cb83e5108a176c2ea830f0a062044249848d102e193c3404e2b9e1a114c26e8f049bab3bcc0a38e549b6f1d246ea923f1b6d37c678684551e1d37566f881491dcd36de6fa81491de51d263a48e2b029236da3a4c145028e37520cccc97009200240cc91f9028a3aac70e836523323aca0ccc00900923cec64b819921221d220ccc199073206d47de8f9d033306641b28f6d06ca3a848934f9581120682750c1b51a1b37d40a28e54833342440cc43998732393a0ccc1991f390e660a28df083330d9475081991bea05141cc8e548333066400e803900a63f646fa8fc9028a0fac72a8077036a050438882d521ce44820ccc365050201846868df5028a39540da819903de065c2c886e704e60aba737ce6d08aa39ba686c08501a20a340f481ef032e15a47ec8fdf08ae16442c086e71fb609cc0d780a70f82104422087d110963f2264bcf3b050207d40248009192e012c6539215029933ce7ad8cf28e9f152c373414d9972069c63f814d02861d3c6794c978012325c0258cf306be3db264bcc972246485264bc0091e76325c67280091e76325c68691bd1f3a0d7c90e4d0d9f2a3e7264bd22306ca43fc14081f500c20214025914303de33cc145923f192e06b42c08d0d08aa48a28a1c1b719e543fe8ef8fd8a1f30e441c786a0a0bf06d48934f6d836e449a750c28b036e3e323d3c26f217d012600480490f4e012c66880e101ca03647698f6d1afa446c0288e951d413d4602781931d2a315c2c18f5103e13c4e2c7849e8f4f01243d380d901c200247898d6b23be365a828c3650b0607c2789c0490f4e002478980e121223f767ad8ee69f27472c1db4f1380921e9c0708ef300921e9c0048f131f393a860cb8ea11ea30dac3734f1381ca3f641b28f1320a2026c1594f139d2a4144750c58305620acc06a80a10935367e23383da8f4f488c0248f3b0012484c6cf87a72246319c06d8cb919ca45e491d8c969d2b09cc9104d9f8f4e3d6c6cf8de69c7338e406d80e91b4d38e66b580df1e19379e6c680db1dcd367e7ad835f036e367c71c905e9b3f06dc1af91b3245a393a3d3d1bd0f4e3392624d12319c91d0e1b386e68d27365c06d8ef2829b31fc0bb8cb8809300240a680490d261d0c7ae477185160d7c155474386b20a2c74a8c4905361d0c6f291791c7a06b407a87a71afa00ec03991a50e221c4c16a91cd0e3e1dc404a809702aa055c19486570616379c1a081b71da51dc61ac817502f2486c76947439d2a03c401e80730e26434c3b887431af91dc601e80730e26434c74a80f121fe045a349c14d1ec50e661b281b51ea101260a6800919a23d7402482b1051a191432e82b280933a548918de5237a35f40bd83650091053679d8009246e05341cc87711aaa00ec03987110d263aaa3b8c3990f4e3aaa254c35f05610e6625481a7034a0a2c14081f507321dc46b5803b00e61c4487391392242090416a830b06951dc61cc8d9f09520694145828106be1dc21ccc4a9212202240d781a7017e0694145828124663c3c033876d07323a842398f131e1a3c142ec83e50df2444a6cfc4a9035a0694145828106b248243888073007600f43d38f931a811e9e1ac828b22bd1dbe8bd9219048112a623d87a7095113be38884550f8112a60fa828109de08fc2548241061a483c38b875f0e261c7c14d8d8d1dce00ec3b7825b02f2077404b853118a240fa3d3c47b09520a2c140835f036e1dc69048711241d12a60fa828109de12a23b6c0670382035a349c28103ea44e4254c23f04a60a2c1ac82aa88f70a2c8bf414d829a3aca1e4c03b00e50e6e01d83eb083601d41c1d16f012d06660da90f882a3070c0a0414da46e3cec14081f5010a01840048199025e0f248f68c5508f6365c01d80730e221c4c87391390e3e434c890911304820b5435a830f029a054490380970dee37d420883770b36046425e84a507361e9c7e4838300b20ef42ea85c91fb911ee62a91ed050207d4042806104de42fc6fa80f1007a01cc388871321ce44e437b90d32242444c120859b0d6a0c3c0a68119094a1a4c38682de8793002479d923703320a040fa808500c20f242778241061e) (ReplayFast.packedGroup 6 0x23432a8942a543128c261529d811e022c29e929ca53f00ac00d812ca53b12b4290529b825e0b7a94cc5df0d414a5e41387090cfd4a5641388030b694a4e13b80c705614a467078644a4ff21343754943829a250a849c14d0439373e30a88ce9b8702240458dcf1b851c36357870c9b9f49fc6e7817b1acd39fe84988529b87370c73f470d85be426438688388def07d437b528f829e4a363b98312920f023c0468655120d4a2e24e8448a5131544857450b8aa6142a943c08f0116474a483c14d120d4a1601580c502814a0e0bf81771aad4a0606382ac9d2b3a544125051a0a21302363c6a30d8d370e6e1817f1aa149fe0bb81791a5549f61478205046149ee1449274a4f3014c053527795a22afc1cf8ab08417082c10686a0a4eb07f411851a988b20df41e991a907fd49ce1b282aaa4e311741be85d907a549be07a87b2a4db021c22d87c0a4d709a40535269837a0c6c0b552678d621baa932c1b701ad498e2a2842f0dcd49860dc80d6a4bf0a1c156525d88ce126292dc28704ce49660ff8250a47b06dc91e52578066480c80d812ca4ab186430a8bfea36719348d952538c2a16e481986c4a4a30cb41a94ed389663b4a927c0590efd250691480d701160c92491c92f12460e844a0492f87460e74497524d882a104c6965245a48a0c22925c32d053e40fa924c681248f1c2441a5245836e13dc0f747378e6e0f2a170c6490cb6103a16dc2db0d1a0b826f1c27d04fe378a921c03b082a025a920c50507f148fe391809682ab06b407a8154a47b0a2c1a0523b85160d2291bd16f012948ce3fc8840a45b039422887b2a453023414880d6a447412c910c65b0c85487607780f51a3d486e0848344a4331bec38947b380be1eca90ac1ad02aa1d3409b521384ae483e0fa823ca413016401b52038b4e47ee35f86a0a3f311842e883cca28711b48a14dbb9b7613746da47f58a5e15bc3f987f50fb620c426384c307be1a2c36251f589e60eda8f7c33305820c7a8f6d01f204f409c37651e78a9a02840d151e185160d2a8eed0250dd12dfe50f832f16fd46ce2cc85b6a33f15c48ccc7f910ad464e37886e6a2ff150c373517b8a8634328bcc4b30a39457e07e816aa2b70a441a45149864e0c528a1c38d07b50efe82884c6876b0ed401083bea263209c87fc7090d05433e029843121230e1c1db50518fc22102811c6ef0dcd40262a985270ae13fee204834e9fbf05940be4fdd8fb61ffc2da868f09813f6e29a83a308413f6625684d49f930eb426a4fbd8d8213c27ddc6c105f53ebe34d85cd00b20e241db4f9d85763e5e12383249edb154428e4f5d8c2a1b1279dc59f0c813c3e37981e706e13c3629f84090a353c162a08ed382ca1472286c5530a191fa625187e91d2b1f742614e6f8d564262727c291068d38f641884c30d16426271cc1d90ae9107e243864f083d049e09384d48b47168c2d080369b4314cc6d04e2b898613040878397034611340e484790ae93876256851a99e714a46794df1a2ba0d4a0f1c1e301ad379e418901e84c30a7c1304de5848e190a6eac7eb0a1d371e123831e9b6f091c6d5c2bb063d369e0438081090e107a6d0c08301020cbc0ea81829a1b1bcc3734cf38946143a672c29106364522668c0610f6e4424868910d001a089265cc08901ad329e2a680d70112067a64bc53f0a41315e02980a498a31c7c3d84c49879a46dc03b4849837246ea422c05f108641cc09d4811a1e21c723e8c03f01c60fb403b476f8b4a19023a4c54703451cde8db80748e4b36ac2ec8da08d2714ec2a2816d003a0292023c0470149166e08191f08ac7158c259851a8b1706ec081816a894b198c22543998a2a408a12ac1bb028108fe14081f500ba021401e91f701de1c4438986f721ce44e48699121222608fc12086b505ae166c12a831302361e442528810869f12cc29d855d0a3509ce10e82bd05a5071e06f8043083602620a6c659069d01260b5816f0216146a004c0490012012c668814d1da605240a38f5d1bca38f48bc8f6283330ab406a8498829b3d74168804b19a237940a28e3d233e3d8a004c049001206640a680e101ca03640e38f0d1ad63b9c139804f18ae3a5477983590dce1b542c686f484e71d2491f8ef2838f071c13983991ea236321ccc273073236347ce81b505160d7c0f7858b055d09ce1b2869304e6163c0f781b71b2d09ce85f819304e64142349d05f0b1e07bc0db8d0c838f369c7dc8365038e39b40a28e0d217e064c13991dc838f467c7ec414d8332071c0a68ca71d06019406d90cf1aa905360e381991e760124004814d1892448c67942f18b1a1b9a0a6c28103ea0534178807d008e379a178c065219e3d6c34941c785e200240e3858f1f3a0d7c186c1b703dd0bc6178800906ca163c0f781b724250bc60cc82f1039203a471c91bd1a150bc60cc82f1038f066400481c719ca46f418641c786ca45f41b28f97038d0c367dc80df1b190bc665c91bd1c71071e87f80df23e906660248c970332071c7418149028e3aac6e38e1d22f23aca0e3c199192e3cec14081f500c2021402480091b6e0bc40e3828b061a1c948bc8fbb1dce13940d58faf08be3c12392c28b1fba051c8bb8e4e861b071418641c78012012479d8c97033236dc14081f500c202148f687250ede03440e38fdb0e6e3c123b7d1ed0502)) (q (ReplayFast.packedGroup 6 0x20ec30a8217118520ee453860911aa207e37886d880130024456425b9ec2364412b8f7a8013096c27b80088a0f0324063808f011a1a5435b8eae8013096c9538009114e23d445185070eaf151437992108a0f023c044808d01162524049814d0a0e207c4b3450792ee252406380c5011200bc00d929d12b20ef41a583a31b25096e004825b114e141c3ab929d12ce23d4044808b10764ab4451483b929202240458093103f053c6a747578192023c04485490cb64a2a283c00904b623d4194897311520adc4ac86a70a5e141c3ab897f0ca2023c046865b0c8e165c2d290390d6a25ea3abc08f011612842518c9712cd141e064849b114e002412d897312fe25244ac808f005e006c0468487029a25dc1de83a31f510fde242867e84b71bc445380c7018a0d2c156836e8477023c04585410a3d06160c28d43082634f20c2c415082e397a08ac48722e1044634f82d28013229c942808f10da21c440f80091122241412d8111069e2402088c8fd0a6e241c42f83290d46022403f808d0116053c36f88290eae1f94679850711f6024c1fb8d4b1a7606140c1823b022a0444899883a8a0f1514447425b8de64a742a18901029e02240458d4f0126484447d4009914e21b4438881f00124a74283889504b645ec4ae425b8d460224046808b0a5a053c15b83291d22353c12d928c912b21b4438881f0012141c15b83290d46192c44a852d251d22564388009253a13cc4ae4893855a0dd2283d29d1132424c44b917f1eba1abc19486a3011e023432d88930a56202c41786c5194e3d7419486a30a5620a481286af0c2a1834478400990da21c4453881f0012141c194808f011202340458895029a223c4a889370caa024c29c8d4f029e252c944851e912b21b4438881f0012141c29b888f112a192c29b83290d46407244ac2b70d5e0ca4351808f011a022c32286470cca1a6c2cb85211276195c93f488f811e02340a68089005e006c4474507811e0224017801b011a22542838893029a223e32d92b28a0f0ca429a808f011a053444d83a311421854834400990da21c4453881f111e151429d85250dca0adc35783290d460024047808d1eba225444b84a30c8e165c81c4009856e0ca435786a3018e023c044808d005a022c0a686470b2e169411b80091276195c04988252072353c4008507129625944b08615074616d249dc943126e40e4251893a911f149437282b70d5e0ca4351808f011a2534447853f12ba128c0a6864712d2165c32a9038911f229c44c893f012625340478089005e006c046814d12d20ef41d18d88903f4abc953894d120a0adc35786a3111e1b94292854d0a8224fc4ae84a3011e02340a6864712d2165c1d1881f12f31f84260488fa54e253448286af0112022c0d0810f250e1b244ae487190da229c43889791b82223a7aec08f011a3d726e0d29d06521a8c047808d255e225c2938dc09ebb1954653c14d1135223e45389791eba223c292852f0a4e4a1c4a5488f994e072419486a3011e022444787f90aea11e480f882f1016192c32b89431c7b15342244ca78ad20ca406480c7018a008c044808b0336329c08792a30cae38f48ab4f5d914e25e444a852f1eb9424e06480c7011e023437092909ebb0ca4351808f011a37060a692ab113525e619486a3120e224495788fd0a5e21043f087f90a5e02240458dc10392067c0cd854112f13706297808f011215d42b885511b8215342a088fb1202128c7ae84c09b8314bc04780890116068428f8979821e4a844804871914e25e46e088fd253a24040a781750ad20314045909310e13706453886d12f21a8c29983291b824aae32a901c9d5f19cc3244dc1811e02340a68569019203140458951253a25842b3814f0aa63aba4bcc53310da0ca4351808f011a25e43579099105e20b440590250c9623b43224979920e38f4089887091e3023c04689790b4a1924476c6650dd5239640588e1905e454a46cc08f011a0532447c3290d4620dc420901f120d21b645388d910da2394476888f0a6e0cac15b86af11c123a66e68dc102f234a2470c6a3011e023484c882f1016192c47888e111d24ad441048e9811e022c25084a3192e23a2476c6af254e23b495584a3256e150447452ab8a5e023c044808b213220bc41b87db0ff24ac426184c10392043c2ba81a10a9a23847aec41b08263632436c8a7253a23a47ae854b0a86223c0a7886c9ebb4a744748f5d111e053c279886d911e21b4062808b11da424e0f581d11cf93d76044808b2555229e18388d5212622b47ae88a6a56f023c04584a10946148447452b38776112a478c08f011a23c2958c0890116067c0cd8541021e4a8447448f18ca605344784f5d91524acc467836506b2085c95886af0d464adc325866311160cac6e1929f253a4ae440588c3105e3d7295cc5390a5a24ea95bc6af011e02341689099105e1ffc6e1889b0c2a19342db92b58b2e191a959c089011a4592958c2d101120234045819b03420d943728276a55f022404592ad8a964aae09481a0a54f022404592a6a5531fbc398509384a6424a953c54703ce067a71ec52f1c794a9641288311cdd424e047801b011a00b48494e3d8d46210441287e11c79455e35188fd203b455c80e52a386521a8c044808b11f624fc80e883112862094292852f034204a449b4943811e) (q (ReplayFast.packedGroup 6 0x40763628701105938166408c7b22fe4074373460580ca15a444f86051c0a42c64bb8c809c0b15a47024e8187be33f2702c2d1019e0194302889f093a339a3fac887213242c48a986a91102182430c8e048bb7009400c85d7a07604b2098c5d90ce6345a07cc0cd0c5e198415640f784fa016c8ba873112d21bec86885db0bae03dc07c82230e0204c441686c5110d181630282d11d01181644f80cf0fea18141f388b5893a3852302c89f019e01ac45a46018c0a1a5430047f5913e033c03587f5116b127470347f5913e21d41f089771bfe1fd445a862ea117032c0f748b58c1221d41d688d1116a454c298908a8feb21d43fa4e81913e033c740849d1be53a0644f887500d613ec2698ddf92ee35a26ddce4b028e3b8a6d8c3ed07c23ed26b4cfb112ab0f847d448b7805200646ef47f591a21fd445b489f90ea01ac0328955113e338c8878d69232237ba6b4c95500ca01ac44f8ce300ce39340a28db0928b2514740817b1ad125160bf81771aa5227e44f83eb12aa120c244887500d6019c6d88dbb128a4644959ce5b028e3bf24a2c0cb00d600a400c81eb03de06541b4835b128a1b9c32d83b91f8d2516373865f128936ee6d8889f07d60fbc4aa8875019601ac0338dbb1c5207ac0f78369256e05147358e5b09f6132c95952b792aa227c6d880671b7638a406581ef06d207ac1f7887500d631ec7048e0b09ae13ec959d2b30a964ad62e286e69b7705240a38dba9c5301ac0338e29028a374a959c0cb005200640f581ef0a960da426a86e70cb60ee2958c85d0f813f2625585491f914ab635586e8a51b102432051858a2e159a44fc06b12aa0194065889f196e07bc767c35b19e1227e43a806b12aa019427d8067192a1224767814303a231f4094889e92fb198c050844c92ab122443a83e307ba25f48a9882f105a1f6c812918512aa14bc260868b0dd94616946848907c6120c4a291851d9d4aae1ad81eea30b12ac43a897d22a620dc3fc90b5113e15248c283ad0c5d4a3643a848907c6120c4a283dd07ca032c0328ceb22e234048c88c85251a1344767814322ae07bc1b49210a553152c8c252a386fa0fe2937c1ad24dd4a460658025207605b2946c87509f54a2629e86e698df327c6388c5902f231ba64fd28918ba05ec64f528982fe05dc62d523f819607bc465520da21e338a8e7c06b00ca338c1f18ceaa2ff01ac0328c8507c631f28bdc52f0ae1312600a8005189145c6035806700ca326c1f18c94a2af01ac0328cbf07c632da899c3eb1cb543960328ce098f701ac63d83e507d637ea63dc06b00ca24ce63e83dd18f5232e0338065126521d64658874826304cc09890e4a21f0f941f58fa49197232c45e50398e221ebc1e54c5198a2025a80ec029003217141dd43058d760c1440f501187ca0f8c68c50078d721b627abc6b9060e207a767c87d1b63122444148cb91621224465492d828e219243ac86510ea24b2499c92f126631dc0338065194f050c647493380ce24bc0328cb0925f24bc0a381491b6124be6e681451c450f0e1e18228913b40ec44e49299932050c6404875819e032c2b384f509be24bc65386d70daa25dc1838875124714fc908487580d601a40148019076e3d5c43a8f151e0e3bfc76790390baa24a4499897f124521d60358067028e407443a4f5780d6019465d8d151a0633f41ef8874925f033c065856709fa13d40358067005200640f781eb0de205d42a086e712ee0c1c7ab8df30326061c32c83bb200e3ec47288d8f1d5a3ea401d80d901ea06b41f08157125243b4497923ea00f01946734f5780ce01946738f55828a3942496cf551259329e067849d194d3d564328065019e1b5c7aa8f57093a344a7abc30700d63d5c0a38f191e120f9c4584f5780d6019c73b8e691c5e0f9c43a4f5581960c1c0f74f4da00e3d547a685d11ead401e80890050ba6401a808c5d50bb24042496c9771f7d245e1a887a310b121d6496887503b2245a848c147029236e281cceff07da3c5280ece6707ce39d27aec54b0a9a0eda702c97f10fd370606682b09b27099c1554d118a821b9a653c06700ca394467381471dd125fe035806912f716743014977819e12724b9c7170f6a0f941e5800700e925a613e90c88df31be4112496781be06bc0bd85051ede473c49f49658a82068a4b0c28504492576246920d0fa5256683583da92a311d41ed494d8b4a19224a5c5ed24e9252606981ee92870e1c207493f81e205ec0ab493b84fe037488645158a2a0d1249bc207045d241e051903b014d24162828158920306b488748fd80be06c439848fb86b60c7a47ac4b507261a82478c18d22bd158e29f84010ac5231e0d680f502ee050c68848a9a55219b2451cdf122a51f763ee879e914301a4118802d01ad226e35686c4913312ac44bc6c10d4122562a3859488470cc421148918812112a447c5cd00b24242211c6570126209c3e6842290e31b8c37084030891142629385530a1121b633180a104ed217e02980aa9077023c0468e04902f18a440f480199823cac1f08f2c8a0f233c2838009011e0224046814d0cba191c46182770c8a165c326829b0cca1a042db8801102d141e45386091076141c40f88cf10be2352283c8cf1076141c42fc60f118d141e28388d4907720ec35b88cf11aa023c0468615029a230a41dc8cf0012) (ReplayFast.packedGroup 6 0x150c2a3812d18d9330e0338065192631fe1ee8c9898f70f8c7404c7380de0884373858d18e30b44636c06518f63202441c6e10dca220c2ca44c580ce019464983dd07be32642628c9a916b0884037806b00d201946628cc119860f741ef8cc9199613162c3858d0dae220c3734221916a08842628c358b1a161c37344c592ee088626283eb044201ac7d882d11c0d24b60a387298e5201ca45ac8b5098a0fac03780cf00d635a432d8498916b13141f683eb044201ac033901d1cd6400c7ad892d1e15220e0678c70898b0884037806b1f4a0b446fd44a78c36220a110c06f00d6019c1f083e5094e13141108d6918fe392a110c3e507c201bc11088b51bfd0886262858d044215141f383e100de30d437383e100de0f9c262858f094e051c78186d718da088261ac0671cc61b5c63686e68e1709f484044c587ca0f8403784c505a21c2a262c06b1bbd129e11083e707ca0f840fc806f019e01ac61a84c51ad2127422f84a68e1725dc6ff44c583f201bc1f083e507ce088461a845f019e129c24e8dff00de0f841f283e7019e07e422f8221186a129c24e8ff30aa21c2c63944a7836215a427b84f3110e21e48a9882f0fb6131425384a31bc304dc6dcc55b0fe21d1a385d17300d601a403386bd09e2180c26686d71b721c2c4434c358aa2033c0338e4b1cbe36cc73186d7110e12748a9858d105e1f6c61a84f31b7321e416691730d7a131425086a0986b18942798c3498ff051c2c78ee284430f941f0806f0442033c24c8dfe84430f941f0806f0702088216bc05b01c2051c42d82d7110d31ce36b862c916b0f941f0806f04430b447d4406f819e00a400c911300de0edc269822118e60f941f388b51c2931ce032802900320edc26980cf22fe320445ad1f5092d176e2e483b880df176c16881f9222645dc0378545116a31cc1f38fab1c2931ce208845f00d2019402d8c8118e6321421285d518fe210c1be87b1187b1f0c1fd48b580de13cc45b4221a3d2176a07bc0f924cd01be8bb81f92226117c2ed806900ce42c41f388b50dae25dc6dc8de1187a06c48308d33087e10c42208e0d06fa499c6f4808704fa038c1f3805b19d24434037910901ee0f4c0088221225541864bb86d7082247746f480f920c2499e3a18dc0a0c3134483051dd81b200ec0348de100b60064013827d21fa094c2e4821c916b033c45a50b180ca42c28bbd11300ca0f941f18c850b9245da381c703092145de88983e50bb60f8c03291351909444e2ed806b222645dc703806b00ca31f41f791e91c1546b639987f10ab545de16885da8bbb199c2ee470b8e16454a8b9c06b00ce1a6c34a84f0a2b3199c933511392ee161c7d54def8dce1b5427d45db9bde176c067849d1f570dfc1784f5b8b1e25da6f7c06b00ca3d6c2698c771bde0f946f94f5b80ca3d6c8898fab19cd444e7ad83e5116e473a7adc06b1f6201940358f5b19c5176e03586e309a2456488985db1bdd456603284d10dc6176c63b51138052006426883b7086a0f947d5c3e7116e3f02734c69f0d3213c2700c0cd01961bcc1a44ce981c609f43e087b30e22000c03942d785ae42e2643c1f5219125c6140911286ff033c1bf470f8e1e454a2edc0290032321a2ddc545076d0dfe21b849883f30dfc0fc85870b1a033c908849883f325c40fc80650b760b4467445bb83f20dfc4b88e690bb615dc2bf85bb07ba019401480191f5638046704fab80ca1b9c7d58d01203b1b5c7e6c6590c5d3eae2698efe8b7739a44b8806503f20dfc67385db0b7634527c4cd0b082e31a22ddc6d70afe15dc37382cd09be135c2dd45db80ca00a400c83e307be33f468984d3076e3bfc2bf85da9cd325c41bf81f900d6019401480191a0634142bf8e6907d2380467c4e6980ca25c40358d0509ae25c4032806b1a0e0dfc6828e6903f13c2629492a09cd301940358ce30dae15fc2bb84df0dce0b342ddc6a10b7618ba4b8c37f03f225c427983e107d60e5c067806b00ce3e242be858f0b0e16347348f09028e21e437383a10932197c43f4f8980d60b446b44f5b80d60f941f788b71f6925c61bf81f912e215fc2be806b005200647ad8e01221e3ea27adc2d103f13bfe01480190776197c1db4e099dd20f947724e059dfa0f9477f4e0189a6321e1dd8c35076d320e7f8858f1e0130d632f85da92e301ac4b882d11f6525c61f283e712e2161c2c684f3186931e67e68f5b1f1130d60678c351fee3eac36b86e718e31264636c65f0c5d30d60148019077645cc1db49719fe2403426988b68c0b1b148ee882c83f307e41bfc605117907e60fc806b00ca31f470480671b6a16044968dd283f3033c0fc83e507ce0dfc70a8e1712d715f424e437f8c0a22f40fc83e107ca0dfa1c0c0cf09310dfe279837f116e38021bfc4f30afa22dc6ff42d9a1b620ca0fcc1f909ee21d20fcc0651906181403284d709be07e427985770afa15fc70241f980ca31dc4b88977190245fc22983e305b20dfc8ac886103f225aa1bfc0cb00ca03a40758c71235a31d216cc06700ca31b406581a918f24aac63841f980ca31dc0fc806918e6019c6368c3500b60b5c16c8c87056a4a620fcc06500d231cc066827d18f245dc63a41f783f207dc38042d9a21a44241e9801307020dfc89582d920390b5e2ec8285221a44241e9801307020dfc89582d905ae))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc34980bd1eb647a416c44ef819600640f481eb014a16242208d0c85b30b6403580690e520514077885b10c20d6c845858109de0fbc7a58f8f200247dc0d8922689df0514035806900b63d3c8018f91200a09f407291f7036213ba430c06b1faa01ac1f78fd28e5301ac0338e6707de39aa386c54b044111f6349806f017a3d6c23e8583828a21921abc29f065a0d5a23ec06b00ce44cc73342f185e20fac1f6900285e33f9c1f78fea855f03340148019055e198c33083b885b30334827423f8b061272079d1db211502f60378693017a043c7148864817b01bc349803d00d601a4033814905e208fc16c847d017a06a47268e371cce39041f583ef23ee396c73587110e261b5c87390d3116e12f408c801101e6088c386888688fb1a4c037814900d601a4033847d1e96399c7c782a1854247da23ec69300de0524070803d12da1ca216cc23f0d260384037803d00d6019c23e896d05b239340d4892c85b311f44b6869307de0fac16c823f00de0524070803d10c203bc0d48ecc92db15a4662486180d6019c01480191cb639ac36b8f5d01ed11f6178806b1f6237041ac8fd285b308fc349806f0292218a150c0ef05b108fe178869300de0524035801902ea05fc0bb823f1b463afc051825322360094065816b061601ac0348f4b1f1e33b48fb87111fa644e4934920f1ed508fe037817f02ea1a4c0a480e100d601a4033805b00320fac1f78c71047e393471b8d3f1cb639ac05280a3087e1b5c218825301ee39947208ced010e11448fb87110e321f043c081cb054108fe0128175019601bc34983eb07de31c40b6817f029201ac034801901de06a411f8f2d1ae63d047a780a50862336403580691e92021c43086d701ee3c9478f827b245908fe03780cb02ea009434983eb07de31c40b6817702fe0524035847d186e362c6ce8da50dae218407b8d831b2a49a411f8d7a90c300a400c853f08ff13441db447d8d2601bc88d847d19da006405280a30cc6032c012816d0a7e0fac03584310a2e3e0c7f486e70ed215b422a82d5199e3f1c700886088fb33b400c80a50146198c065802502da14fc0b5806b0dce33c4667845508fa114423f8ffd0afe25b2678c085010e3da418d8fd099db01ac012827d05023df49348f58999f06a40a480e1007a016c8774ca58e2201ca638c17702ea0524070806b00d2019c02d8019128a3a247548e1b1d6e02940d4843f0862110475e9267010e114474f91f704fa4302632c71f01290bc606782f10939220e8b791f685e30bc43a2c5871bbd0bc6349806f0292043c3a48863019605d4012806b00de1a4c3a2894502da14ec0bf8d8b05e20dfc6ce83ed1b4a15f436b88828e8b05d400c80a50a8a377a349c06b00ca01bc0338ce3192a03bc6388cb7028606a409b87410eba1d143498d030b0e329406d8c64994b161c2b4806500d6019c64a81a9028607740bf8c659bbe3192349c56900ca01ac0338c95035203bc0a181370e821d743a387f10196009400c80e903ba05d40bf817718ca329405280a302da1a4c33184fd0dce15fc68284550ab51d16032806b00ce32540378ce318e232dc0d480ef028604dc3a0875d12ee340c0748cc503ba05d40bf874518c933162b6889e8e8b03a4032806b00ce32540d480ef028604dc3a2878120e201a4662805b0032028c1298cf1199e33b4134848908fe335c430827d0e5d33c6074806500d6019c64a81a901de050c09b87410eba1cfc88b8069198a032c0128085050207d43d9823d08fa0c2c0ee816b02ee3292676c0190146094c034806b00ca33141348cd704fa039c1514ca182fe328266cc019199b09ac0514ca181b6025a638cc71211601940358ece98e301ac032858f00ce32542c08d050362340c22a859101de31c40f38547019a13cc6508ca5010633348278cd701d644ac67882d524893336032806b00d23314066827d209e335a650c06500d6340c0ba8069198a033402d818918ca1b9c040804101be3bfc67c8f6f209e1c7466b827d0f8131c6035806501963b3c0f445bb805200642a185ba92cf01144b34c6d82fe3362098c5cd0d361352037c0cf026212740374c6989f622d62a4822189561352037c22100de01ac03288b519c633841ee8ce6916b01bc1108c708e4f01ac0328633996a32ec1ee8cb6870301ac03281f919f2340c1f48d0683f331ec68083dd1a2904c6110806f03f20334065806b00ce019402d8569116a0e043938d69026233e465b8c9518fa163c8ec81b11a06446422a8c650102010c06f841b209e335c13e870321fa19ec12b8d090c66333a098cd6900ca04c465a858f23b231ec27b8fcd1a0104c603281310b1e0f7c65f86d70b1a35a462fc6e70aa2220a098c37907ba117c06780cd0196019402d8c6d198632ec0d8911918d2413c66d8c5f0f720f4c2e7813098bf020413e80dd0e651c9e1c0822100de01ac0328ce319c232c41ee858f19cd0e0645a822100de07e4035806503560e046718ce108be0f741bc8ce70b0e33b43938ddf18bd1c9e39380cf00ca016c012808101b6010c39982810932337c6668411012e05d40bc9269194133b6032806b19c6117c06780cd0f720f4c2e785d90ce633b26efc58d0dce033c21e849898e701ac03486bd0c050e06037822103f215440e48d6918e61b842ca865b070135a601280190b0e) (ReplayFast.packedGroup 6 0x2f40328017028607e40fb838108f2163c2c6857d0b0e0b5a1c0c06f017a12a40138017028607dc39385890b221b9c05e806f002e050c0138381095207e47e643c78312029216bccbd196a0f7c62f83c683f3019436b81f908f23d6c1e383df196907de08780cf019607dc27d84ab09aa152c2a481eb092e1c9a00bc027095202f4037801705ae07dc27d42d7821e032c0328025003212ac26a854b0a9214f40f5886302da029464f41f780ca1b5c4bb81f8802f005c27b8886802f009c253806f01de02f4279887922a620bc3ed801707ba114c1e2856900ca21ec2ae8cff0362378200bc4a722a620d43de882d00de13cc43c86a310b603bc05e806900ca016c1f98379008a0e7425f83a110ee21fc32f86ab002e30d46644017a04a07dc00b9071055e1bb2013c06f0b0612a416b86d70c12009c1cb83f30f7a20d48a988d0878b14a425184c0818703bc43e84fb0ae612f42ba80c3055d0b5e01384a9017a01bc16b83c5028a13bc03285010b8a0dfc65d84f300ca422c1ad8cf48a03033c03285011a12127465d45c5828a13bc26886e689df0194014801907760edc77f85c509de167463945c58daa13ec280c58d0b2232ea277c06900ca0f1c27785d519923d6c65644ef92a6044c44e43c780ca34547ad8cbe878b0f1427a84a9078a1b3c16b8027072e01ac033887909ee21f443a852f0aa213c425084c10fb61fcc2ba43c590b60b5c013839700de03bc05e80290032221c35184ef07760edc27d85c5213220d441687bd0d2625fc44083c5078e184c1f9803d0a0206c438745018ad201a402d81370e7e1d1c3f886fb0d523d6c212857d1da23c6478881f70a02156a354c06b00d2019c7a98f1503ee160425084f08d27221c27784fb1dfe16ec16b80270d7a22043098c350dce164478a44ef85ae009c03780ef00d6019c26884cb09e621f43fa882f106e1e3c3fc85730aea15440d882af0dba14cc29384f10e7e218c43d86c10e963b4c4378157228a21ca16bc027072e01bc077810f028606a427785690d2613ec44387f5097a20d409b87bd0e7e434c16b8fc910fe18641f9803d02350b5e277806f02861a4c3fa88370ff220d43de88870d4615a40d48027072e02f40678069092e21dc298856f0aa2117c8b98c731102184c1f982d71ea51a4e277856900de050c0e484a900d6019c01480190d9e1b5443a855109ea13c41db8eff09664a44373847d11961ca2277c06f028621f427b806f028621f40d4839701de02f40148019110e13cc1dd8879026e1d1c3f885c509de426422f855b0cc320bc29484a3118d171635486ad12fe2202277c06f0286221c079d0272131009e037802702862192013c0bd07c60f9403784a9021e009c07984ef22ae1b5c27d85c51f9218ba2e2c0290032176a277c0cb00ca00a400c908b03d6342427783b70772134437385c50cc2029c63544ef86b601942a686e708823182079c027017a0f8c1f284a900ca16ec62e85910d26333c63584ef0882079c0794ccf8dae1b9c662c5c50c5d1a4e2c885bb017a0f8c1f28065005200641dc8cc50d2631aa662c01909de029c0f3866101e53176014801923ea01941f28c5d0862455c36b84790c5e423c6624027817a12a46678cd909e613440148019004e33c48458d090dce172c1dc866323e533c61f291570dae341423c908f1ad1336605e84a9199e134466c8cf11a7e0eb437386d51a1235a61f2862f22ad34fe6788cd9017a12a466784d107ca1b9c6828d0986d2422a682c01900520ee42e4915699e300a400c842f19db19641dc4cd9817a12a42798cce8d2700a43494ccf916e0f9477f80290122333c00c83b7085a37bc8ab859124c5333e77f802900320edc23c80cb199e416c2a684fb03d61b5c8ab4ccf805200641db8eff0891331645b9156991f48cc2ba4c798a2e05b2638c359069130de06780cd0dae0ac407c849d0b0e1d0a496c1a901de24b43a0875d03ba077c0bf834d0562360223fc5690352038400c847f125a1d043ae81dd02ea384c051492d855e31e2465c06f01de20cc070803d20e21c5c03948c78fb6130244fc505118d21862bf86e6818714cc061873e8e53043c0328c9f0336218a37ec7f90f4112a6037810f10ca232c03280bd00ce12a464783e51eb63d52254c06f10ca0514254806500de043c43288cb017a43941ee8f5b19cd1a4e00c92b5077112a6032886500de051408788cb1eb6339c432806f028a043c8e788b7095213cc91f44a9803200a4432806f028a473c2e483b9116e134401384a90cc60872254c06510ca01bc0a2810f11961b9c1b18cde843f010404080ef0352328406d87210e3a1d0437e87c1043e04d223fc0cf240111f60148019087e11fa16cc42509310abe0d88136817b033c0358693017a0b64157910f08f90abe349806b05b202f406782af1f6a0fbc23ed1951f610abe037806700d60b6472680ef0d26051401e82af0e6a11f2157c2d90d26019c0358e4d017a3d6c7d880e5095216047d981b108aa21842c885890e523dd41af82af0dcd1ca603580691e5a016c13e92b089531a4c16c806b00de02f40338e4d028a3d6c7d880e500d23cb402d87291f6606c422a84a91eea09f48fb92b10e2112a616c80bd10c20334254486180d63e6a394c06b05b202f47ad8fb10aa2227c45e447d916e12f408d42d988fa)) (q (ReplayFast.packedGroup 6 0x11e42a8856e981f0a5c1174c05981e301275bc0a70341308e00f8035076d301661185310a4e3012611cc070a56308a754c59d23f53a7e5e6853117b9142e251850a9d1311a420084429d03022404780c92515008e04580231cc139ce164831e9ccb06dc0ce4e6186420c8c04682c89c9b022c046832285930b1c16480369c97022c7ca4e45810e48b2720d0d322e938fe0f7819c8233046486a81dc822b14c408a4e3ba0d603142b34917922e1baa71bd24922a538d648b8c788a1f052c28741818a660602715c6bf0b521a82714c04f0145381e34d86971c0d389e29389e69c3728bc2938a309c330b0444c4e078456181a700d155213137ee1cb84d49bdf015c1dc4de98d464a926f0c6bd0d41377e160833d063d370685283529b4f407c4a9882d0ad6428a6d2c53913d1368e29e84ad00b2015426a4d9d9676149c59e47078e0e1b126cac655101525e64bc8804843f018410f4d8b8ca60e8c5284d8380b20eea6c0c4a314a135ee1d18fdc981f14a429a852f181d35ce35c86a099e305b467883228d5b166435691469ad31afc17e4a518d4e4142393c5410e4d292e81882628843024c42087cf084129265258d69149214c45284d698a6614e46034a4b8a6a14bc29b8a4a9a8701440524bb5976a14e45164d3f83aa46aa69ec14b22f1342625d81690a39341635e85fc99e305b47c24cd985820cfc18f4ccfa0ca16da04fc09f04ed3316232849c99871adc30349d183aa073c4e84cbd829e2902656c6150c322912463c8c7146532860698348824f15241d78126993312242ba4c8f852232260de83468fd319343f44c838296067a63dc4b5006d31e635986ea98e7052c0d04c6d8a9a20bc41b87db0ff238aa635c39710c931861c983870b99317e333860f217131760dd810302d930de30a86808fd3185447246e98fd22dfa358c6b10cce1ba25bfc4a30a1126de01b82c912ff12dc350497d896e04f47de497782261b224b9c0d103dd25b6844915292c3033401b495d80b211324a9cdf1203d24ee0d980d6925b075464749058742494a468c6ab2069232e41786c4918f07444db48bd89121a0a0c0c1d5030122de07590c2913b03944ae44238a72108a44ac6b323d9177635885dc912303944b94887810224ea422c1b11089145623c851491070f9c63d4881835e241243fc53f112121f6306925490f7037c7b748798516499243bc0f524291436293850c90eb193c6d3439b81be0e6a421c063108520fe01d883e8e53150439446a98a7a1aa20e3c1bf038d21ce0df8c7890df010465048658a9a25f2431c60b236521860e2919c90b715047694255820609520f6c1b903d9208e06c88228feb196479d44a9837e12a21ccc1bf07311fc614790368e8b17642c3472982ca147a393c1650a3a1a7c192470b88ee0a4c06b46fb86360dca37cc1e711291aa60b2847e8d2707f4117466183fa08ca302c64d0b690b8617086428bb7038c2c345c586b649122ddc2bb0641161e62486f88b0711dc0e285668ae72dfc193832b1459130630b84c08a2b0f9417845018d7e16742fe44ef957a183c55c44c5956e130630d8aee897f0e8c1d08aae854300ec15044a982161452253c1ff043911fe256851c88fb06fc8af443b8b5200da1f9c6ab0c090e06192834a86ff179c4a842a181b248dc03941f7821614641a241c788de461207cc103219903de32d85ab080e1902067c03d01c601ca061c74d02b102f602980a280df0de422981c70e42019688483ca80b707ac68681e88053194c2da40278ca640d200cc5d912c1005e0338065002e12a405e80f9003200a46448f5b004e32648f491708053033c24e83e707ca019c0618026803303e40338017095202f4037806903ee00f41f083e507ce052400c84110052016c4bb8e3b1cea350c36b80f71942220c722405b8822019c034805b0dca1b8c29f9291054210d42138e351cc634f470c8e5d186e020422c870b1c7d0a862a48067004e22dc73a4029803200a423e843b004d00a6067849d0822052407083e500ce033c065806900b6009c71d84410862499c7368e45010e11641be827d23ee1c443d287c107f206ac27e85671ce500661f383e500ce033c0148019092e009c2ed8e7483f315340d141f780ca005c03380f912ee32644b688bc81f3005c05e806f01f207dc1f0803d0b0e15f42c6858f0ad2019c06786e70e8a0dfc7138e611a7a03840a481ab236231b20fbc0f9002e12a405e8c3506fe131207cc06700ca005c25480bd004e03e464c91710dae331405e8017004e03e40338065193245c42dd86e70b9241f207cc0bd002e009c03384a907ca0f9c061d1e91ce9009e0338cc307c20f9472f4017817a01ac013801707c20f940fb80c301f238142c08c83036207e207cc0c3095202f400b83e107ca0f9c01381f71fe61b5c0348f4300de05140d482a103f23e1c7f880f90aee2182061c4a9017a005c1f083e507ce009c0fb8ff30dae01bc0a2803d0fea20dc3fc88cb018507de7ad80cf03ee127216bc54909a907de0378017028a216c05e83e707c2009c07784a9019a01a42b4858d0afa161c0fb81a901c207e47a282a108fe24b20fcc56900de005c0a280bd07ce0f84077845f055e13cc3a384f710f21fc4443855b0cc2454a0fbc06900b63c047658f030362117c61b8ce91dad005e013806f0952) (q (ReplayFast.packedGroup 6 0x3a6a3a2c4610e894cb606c8076a14f429c80c4dc98d4e14dc4054dc59b8a34ba6dfcdbf1a45096612c86729b8b374c0bc8dc49b7f36fc0bc8dc8a65735940bb8d4ea48f05ec73e487d90fa2bbc57a860b15e51a0e923868290fb21f4576860f15d54ca601783b8a64f00ec04a532581ea04da125c6710496190a105c20b04a14c8e32e8d0ca64311bc28b8942a63f06f418d80489c1738541f28e0aa63b082c83c531b807601d298cc6510c9a2ca28b3c0d3093136be00e916699db00cc00e865b19d932360df816a98eb36bc6468c74a62f02140418d4aa38709fc8e1516780660ee209ac1a9262a459c09a5315828634a2989c65d20450a3e51f855314790816102828f045d4c4615c830100aa0b4a987c00f002a432296ec65925b94c362048c96a6170a5c11a53098226131a983c5a707ae180a982c61526071934980c6a50d8e1a2466752ff825242b297ec46f081d0d4e1978352a5f7196c8c94f6f85723dba97cc40d0a3544768ac911d10c54bde18090aca5eb0cac40548e58d460cac29c88e4a5e71a8c29c832f11c94bc6215849aa5df019c7308103006d4bb62ec85d31f69176e13e85da9cff1acc73f909ea5d706cc0b552e981d646e2871c1b721c54b9e0c6816ca32f01748cb52e5807a03c40bb80e102ae4a9403a52e388b20df41e552e181e2069c0ab420d84a20834320436386c61b9a96fc1b1027536be0a481471b5d4b762cf864288ff14f423f52db81c601da96cc5a51bc94b5e298880aa5ab3e8c2ec8f9aa25f0fd432041db81c2076c8978074a5a70f847f94e018a5e3802923d2470d894b460a28143197d4b3e34e869505f9486690c807685bb0adc16e4de58cba3792966c5f92225060619781809123114c448525782864b32750c5511d4148062a09200894b028425250a38a82428a37cc6f30df121fe32d887e90eb14c443a4c778a7631da861c5412185441e01a9256a1eb0b1c18f4ed980be43d2223c2671db1111622386e50889089e2ec9271220e089a966c1a923b94b2e1f5803f00e91d9e3b3871700e600141124737828e22441f290711066004c0018736a593020c9374d958d4a3652963c56f23321bb2962c6a510150aa615480d6a58714ac41252c180ae421c09652bf80ae0eda6f8cdf10d8915c60ea85330ae14af62a9909ea57747ec15652b98112023c22552b7827a0bf295ac45b0a0a4a8a8bdd15722f53e3634b86990219008e045808d018a031c7c68022a56316841d585cc9b0314a46c04961818e2582646c14902863232952c74b0e2517de2fb86a0a543079c3a45291838a0d1a74fce9f0a5e14d45e8528b88ca125a931c6bf0c0521de0a28876a4ab393c0db81bd033d49160db819aa47f138c87c5237806e05847304395896a0e52792c6c11e49467e10d919ea467061c916c5bb036e3b3a653c2b9240531de2ae9178925f24bc6588ca718ed30ae1d584af09a925fe35e897e9833022c0468324981b30646158531181930662978535183147a604791e8a44f0714190521f82c2047c0d05215962a14bc58c520f8aa245e2900c11f02c60682861c1632185225e2598896a3ff035415551fb850e0a34321487b808621ea8f9c2bb05a547b60de8344a3d30e1c01b51dd81de04da750c45b1d411ba629386e89e9f3e3c410d17b1e9d140e3c788210a060c4a8edc2950461476635188e4a39f0c9c1a951b3864e45127c7c2b9112d3e1e194914499b7336c7c383e11f1d38267048cb0a33f40f48b9919ea3431afc8ab86a0a33f047c1695185807a01d28bfc38522e5404617e81070d41401680290112019137e1f183ef19c5135e26b84df20c545ee360897ea2ef047c01b5173857a0afc01b51578586455a8b8c05323fd456e27384db0d41439625990e4a2af0b1401b515588d2125a458c0171161444e14b82309eab1aac7aa4ce980c233a271fd1131c7d451e19386ed22d20c5289cc32712a544ce36084b7058a1a821f9c55107e544c60508e3ca047151c811511981fe0404350511383720672252c54d094913be2778abaa1cb150428d50d58dae3ea2860c4852181430e25d851ca183193c8984f21866a3c82859c15d064542c632e90a58a8e343272dc6bd0bfd324e72f8c9307ca396a851c1650a41427630c8615157541f61d1907ca113157442d5081860e0dc2426c84d22b141f61d08bd8892b125406b50658d7a1a8421dc5a7087541867158036a0a30594190504f874e135281bc4ab09aa40a602c83b9204f00d410e501d8a5e2b32800c16510b615947674ffda38a17fa7f5c7770f393fa625a92029fcf14bc2a9850b1fa342cc84f47078c2a0a7c3834fcd8f4a1c727e3c0eb0cf609fc8614fbd86120b4a7d9c32d243e49427d5c3a307422f5a7d2c3a307422f427b7c3031edd3e56561852b15b13e4604e81f89f0b052c0ce4f7d8f7e20127bad19f0dd93dbe09482d29ed714bc6ce4f698a5e149c6124f5d821e131a7add1cb07711076242841c926f0a5c49b4f598fba131a7aad02921313d3e25a903c9e9707bc7a4c0d309353d1614f8aa09e83043c3644f3b853e2a8a792c4b50d413c7e2a980f38d5603ca78cc6a3065a2392780c30321593bfe0ec917a9daf0e74241909d07893b4e243848317c53b461cb83c49d9f0c948ad83208d030a7c3404ecd83fa180a765c6e106e93afe40591a09d7b) (ReplayFast.packedGroup 6 0x4b3607293a0a4df021404393cb1a49436e86d93dea2c70f7412e50db92d234cc9eb8d2108a603a439b93a092d325a49d04ca588be436c69749699a5606dc0e081bd1a42347490e896920e220ca4b4c9691a6e34ac0e28d35037a06dc69080e1194a34bc86d8d1f0106000c6918061034a458c39750db88c6116c69c90db1a61458e0018d2301a20a0413e93d0994b34ac0de8d1f010606dc69080e1038a34d40e08d1d194a000c69181a501a2117c674926f1a4e0a049e750db871a0dfa864d1951a4125a64b480e127b125a64b48d2f07ce3b666958ca51db2436c03c4969a7c225a2652c1b7038234840a38d1c92d34f4c69880870006348c9f18d35259a069406580c5194a34e48b1918100e634b401c8005070a411c35e84d90b9e17bc35090c912d20b241408d2724b634928b1c0031a4601840d280d30e221c5c87891cd24da1d7c140827d1a5606dc0e081bd22c6348468e8d1f093a4874282856902b2077c853c327214d4f4e1c680031a461824069914320ea173c9e98d2d007e0fb403b871121ce25c469293d58b4a18f42ff53d381a60b62966c0d327c634d422d8d31259a0fb416c8d2ca59b02cc9f18d3508be34bc966871108b634c41c68077007200fc696842523ea3d229e5c63d1a614b368788d2b036e07040de8d211a3a487441951a581c64e8276cc1a5038206f476c8d1ca2c706dc0e081bd1a42458c68e400380064ea49e940038096000a09cd3a51a55000e68e93d918b2051c0018d3903fa04e276cd21d026d000e62c814701c206949ed93d5234a00040018ed904fe0a0c6958d27279634928d2d3e101c24f548d283d19a3e06f4695413981a208c42f48d37259a34bc11782d50b9e06940258c5907ce4f8c69a845f275234741e8907302714f8e0e28d2aa7c34f640a393df9a3a070469553dd8a8613529edc46108c60f0c69753d99a424f5e0db8d2aa7ab0b549e9c0d10d25458e8b18d1ea7a3349c9e7cd2504ce0ab29e6c2d5045d4f2e85d833f24b5329602e82850ba643243e0800519494f261f293aea78f11441bd83fa8787137469a400b801600341e153c5852a4e8c69153c3810a07d44b453c1851634aa9ded3bd03bd4efe9d48d1ca77b051c9ddc1411a39166e0d881af0356347468f859b1a414ee61f2857d1a654ede13e82811a4e469c6925209a39648229dad10925c54ece1ac8d28a7630ac41b28d28a75f039403b53ad87ca0f7462c90b71a594eae14a8d2aa7530bac69453a787ca11841e853a585ce34a2643c085190d4e8e9ce93a1809631629cfc01500314e76075828507ca1d126c2c6790ba609f49ce800d1b094e7613e8061115103e607c8d289b0b19b4112cd8504494e6e9cc8d2887030a641c05399a73234842e28d2aa733069c12a8d1ea72f17641bc846107a54e561379170a533160427845e58bca4a629c9d0ad248f015409648e9a48e23a29c8c4e309b21a829c7c4e909da081a216c42d0e854e362a68442a49b36ec6704dffa49a37fa706d38d1c1a105c699538d8836104c698538b81de3b629c4c05907794e1e8388136925b0cbc4965385864a06f418f537fa7024dfa1c0c69d0c760e029c1c52f0a6627929c0d38103b207444ef5381954a073c4f4537f9342265c0ea8980a6fb04240b5537b84620bfa131c65704c54de6197832714354dde591853713f14dd6196832f13f14dce1f283dd1a014dc62558de0a6df1e8c8b552b9890e15d2445c8d91115373e32f8dce8987128c08984c29b9f15241d692b891871e8c8e7488b9186373c445536d8cba20ea925c66320752536047808d1299424e34c869d0bf9370e328924a91ab3b840a38e48915b05146f642f18c120f9c178488b91aa222c35d86090606424c36c488b911605f4456488ba6da4dbc9b8888b018e0314185834126e60b446e15373818a07a29b8c2d10112022c0cd80c503de151c725536f8c12424c803536d8c120c146e25369818e03149b4536b8cbe3a027bbc08d01163dda6afc17b1abd37160be8506928b25146e2492d8a6624b29b4c17d068d3abe06480c7011e023475751b582f2077270dc4d3077505f6046808b02f9210e42191b51101325e8a18d9f0891323632f85cc973700cc25c8c97191a146a50fcb9b0a5a14a450f4b9b944214dc5cd4b9f9c362e7c2998a209c3714b42938a229783386c299852d17814d9e9b382431ce54d9e01b81691cc11bee37d8276a6cb47cc02a9348a6c70cc4299880a986f193461b536188e2435a9afd16f104540ce32686c690c740cc431535d81de0aba9adc20526a1494e3269252a36f46dc971535988ca12623d4c7af0f514d5e21c8c56a597039496553558d5e37c28e1c0eb23854d4e35f82fea6a318bc72d534f8d660cac93f534d8cba4d2e2d28642a693091c127821ca68f0c9c81f447d992e11f428d53459fba232a177c6a10c0e081c177534384860c92917c01f245d0bbe14a82ef045d4d061968350a2f745ec01b472988121ca2913c1bf244d38be0d681a7035e38ba99fc0e301ce03ac65d533d81ca038476d533b80ba038c13d872ea55b154c956533982fe010406d80950cae21ba08cc0ef03520462998c051014d4cae15b8310a48f4cc4923932aa66f03f4080851ca66b152c26a5333811a0a4c8a04eb5834e06ac75a533182fe4caa997c17f02ee352274dc0850106)))) (q (q (ReplayFast.packedGroup 6 0x472469981351a421cdc8084135821604d49d88d26826b04ec697822f1a4617640058d350216003c0838d1d026a009401583c303523484025884918b24e74699410b845e348c09d8d2f021604e469c85d91a560a2c1488d271a4a4f144b88d330ed61ee493893971a62410c696410b84660e0468f800b1a6a145c69884fd045e348c09d8d2f0bb246a2007c0250056000c96680d708d234ca005c0310016348c6958295279a002c6918d2b052a041c68e81b1027634bc1c08d1f0216042409a80ed00624b7c3a387b90b8a44ac0428087001e349469883d30b9e08dc31f82f30d41171601885eb0b9e08c2005c00b108a34aa005c5c51a4e04ec69787311a7217649e081071a3a06c409a80ed0bd6002c89548458b8a349c9e0800305aa31c469447318b8a349c0838d1d03620e0468f813501da000c1468f2724de44ac39882d51a4234ac1af834102c207a2398c5c51a4e0a3479381071a3a06c409a80ed0f6644ac98a82d51db234aa2e2c01d0b8a40422fac5d9078517168d281071a3a06c409d8d2f026a0f0c2ec85d51a7234dc93781071a3a04d40d88d2901da1ecc895814705aa3484695835b1d150f0e668930f07a50e061c085f51a7200940158003051a3c9c06b85f51a72041c68e81ad010604ec697805f026a113c238846b0e6634c469987b906fa4eb41e54381820e000c0a58f8d0bea34e439883c305aa34ac015802500660074018838127350f0e39880250056000c1e18d27234a1712421c7611a691cc611985f5845e348c0838d1d035a04ec69781350bb211842fa92c91a5517d609d8d2f045e348c2ec80ed004a00ac00185f50e624b348d280d71a66349c23484651a5634a469a8d3106b236a44214731827634bc230822f1a4617640838d1d035a020c02f81350e621ccc86887b9108d17d609d8d2f08c208bc69185d9020e34740d68083026a0b5487b85eb827634bc0838d1d01da00940158003259a035c699846908ca34d44228d30845f00c46958295274a08ba2e2c1071a3a020c0d680ed026a44aa1e1c44f01ad04ee0838d1d273204ec86d8d231a5234ac2e283c30b9e0b5409a8003259217ac6388d268bd7041c68e8d291a563dc462c83c30b9e04d407691a50bd60d6c6908147270e1d9a2f5c3c30bd617bc2fa81350b8a173c09d8d2b25920b54019801d004a00ac0188003219117ae09a91a50b8a0f0c2e78d2b259234e46c28d37078617ac2f0813b05aa00cc00e8025005600c4001939b936e0d2a964c28b0522349c69291a5190d436e09d82d500624eac11745c5803a40441e1813b05aa041c68e8033003a00940158031000617140a393db1a52348469c85f50bde34ac14c835b219326dc1a045c5816602fc1e185cf020e347409a80ed026e41c43b38d230bf2436a1ffcd2b245234921e1c03307b604ec16a81071a3a04d4076801d089e11cc23684671a6a34c469981b1010e4b346958d290f6601f42e28c59028e348209dc1071a3a04d4076813b089e11cc23684671a6a34c469981b1010e4b34895413b803a40441ff8d27078634cc01984b707b6041c68e80ed09ba34d40d8813b20e24b240a390c8a59346942e781071a3a04d43b38d230bf617e40848d391a3e118c96443c387864b3401983db0b9e12dc0838d1d026a03b40d884552256020c0058d1f1a4604242fd400580ee0014111539983620f0a1ffd3c107fd4506239846d1a6a141469850dba7b634e21ffc0250056000c06b410787fe041c119cd3902730a64695410787fe041c9e08d26820f041c082803121b6348c09c8d2f0bf604f41194139a1b6348c8d28f7118b234a40818d1f020a041c09a803105d604e411950dba34a138469a846321b601840818d1f010604d488691090e6243442728d2f0bb2211e4238018a1b7040c2fbcd1f035e17da423c01507a50ffe015802500060ffc06b45f789c234d21ffc3ff1a56000c9668d330096316407180e11a4e34841af912687ff34ac1ff8d2905d24e621ffc44f0bee348c03081031a3e020c09a801d0e62443439990d122121f1c4238d3907fe11b42328d2f1a6617649cf882b20210ffe0818d1f010604d422785f71a46018439987c7108e0ffa808c07d18b10ffe6988d39089e020c09a80610e661f1c88691090e621fbc3fa83ff0a0a34d423984691a5e34cc2ec837d0cda0f3424283fa87ff113c019801d07fe0ff41bd8411077234b2423c44f08ea11dc2388d2f1a6a34c428288469e4f00940158003259a035c2358d328bef4ea42fb45fb8be617ec3504139850234e423085cf01061af435085e31a6e0f9c9cd86fe826b04d409c813504f217de018822e850317c42fb4135800600ac13c8135004a035a09ac0251a463c9c69982811a4a09f46938d2b050a34e4058827901da000c23b8d3521b60d2c871834705aa0b14690834d06b218ec2b6901105ea04d468e50db850a34e42388d3108ea34bc1be84771a6a0a046928d2b018203b4185831b1a3e141444087510f8e0ffa793c2851a72000c23593b681f306c40d78d1d1a3e03e46954e078586381c7154ed98532000c6384969851a45021e8cd2b27663c9a001d3a11db225a469992cd21b634bc0018d2301a60fac1f78d2d1a6e411426e85e709ca34d469c8d1d194a4f8414292c907a14f3e26e8d2e9db34e844b48d33259a3b629e5c7d70919) (ReplayFast.packedGroup 6 0x11c4323400f81c21cda005c65b0edd00160fe92088007000c00280651a5d000e03c8d25001e0014697806b046e00e4691827d009631648d2805d0006002c88680871a6211b4008400b80f234940028d2f00d6000c0058011a45234aa005c7650096316402e8237234a003c01c8d2304fa0014697846d1a62021c8ba874b08e634d4936877d001634cc23a8d390cf60a941a680d500f234940018d2b0692393c16a830b0636088c68f80112282056203cc00b1a66003c0028d2f046e00e4691827d009631648d2805d00060214643910d0b9e44b403c8d2d070a25441ed8d3901aa470c1a690eb1a5501e601f83eb275d002e0028d2f08ce01ac0258c59046e00e469191a5000604d469592291a4a002c2e790471a5a00fc03c87c5225a1d9403980c3224101e60028d2f08ce002c2e783db06ee04cc698800f23620fea005c1331a6200146978467000601ac09a8d2b2452349401c8d2303ea003c11b827d001625c43b191170f860904185849908220ff427e815300f104d60028d2f08ce003c03582370072348c13e91a5000604d464383fe826b08dc01c8d2304fa46940998d31010e012c62c805d001e1ccc3e380051a5e119c2e7904707b634b41bb803f09ca43bc68e814702763482099cd2b000a34bc233800f00d608dc01c8d23234a000c9148d252286173c9e1806589ca137468e81b11a69003e0028d2f00d6000c9ed8d39001e34d422a845b1a6634c409c90fa801f4f3c002c005017e003a002c00b0006019416a93bb001e34ac0258c59046e00e4691827d000a34cc09a91a50b0e000c0d881a91a6a348469493b92555030e16a800b000604cc9dd4065800a34cc0258c59046e469401c8d2304fa04d403280c31a72161c1f08d2d044e34c414bc46505b104d62ec8296801f003c03382a308b2117c69881351a690a8e0028d33046e00e4691827d234a0f0c2fa82978baa030c69c4135800a34cc234804b18b2000c87d829707c24ee409a4297800a34cc11b80391a4609f40258c59234a1d1469c80c30526175469289710ed6439c3dc8711079e001c96d400f800a34cc11b80391a4609f40258c59234a347469482970b9e0a8c69c80c31116019422f8d35001e16146958e4306b6422a151c2370072348c13e91a505450a5e11b80391a4609f48d282971a720a8e23085f4852f34740028d33046e00e4691827d00963164061846b0baa0f9c46285db20de40546988d35001e161431e8d2512e2439c38887d1026b34b42128496800b0f0411b80391a4609f40258c59234a000c9ce800507ca114c69c85870b9e0a5c692808d0526035c0338d1d0546217409a42a3854634aa14bc0391a46012c62c823704fa114c8d283e50b0e173c9ce8d39078200146958299052e0a8c68e876d011617da151c1b110850a5e01c8d23010a114c0258c5907ca08dc13e91a5026b017439640f987de2aea01cd3ab00d2000c01c8d3321f634c409a80f91a5d04d601c8d3300d2000c23380d7005e222c69b85ed1b3d03e601c8d3300d2000c07c8d3508d2035c44580c3129a49d207cc0391a6608dc0258c590016000c07c83e7018634e409a827f06fa116404391a50096316402e910d22120a5c1e9413b8b1e127c20883fa81f3116404380391a6601a411b91a50096316407c80c31a7209fc09d86ff052f173c93a4135826a06c49dd40f9846e012c62c80031116035c2358d390ba209fc07c906e807300e40258c591a6e0fbc11b82918cfa2aea01cc237129634bc93a85cf0bd234e413f867b052246940258c59279200e4003803f105634b43db85c903fa1e0410e825305450a460258c590e221ebc9d3423787a2349a119c499018212743318d0c845f0a1c6c9420781aa0ac2085c207046101961f38586800b34bc691827d00c64b3422793a31a7211c423b8d311a6a021c1be93ad000a019488640058016000c0d88d1d0096316497187b70f72434438d810b000904ee2cd813583624efa00cd0e70f5e006400a91f882170b540a040c388d634dc00181350186349c13e8d371a52042c69091a508d61b5c24e862d0afa173c2f38d351a5e32940d583c2826b348c14b85e91141042e2359194820f0e141bf40c388d60a3424c80c11a520ac43a186630559030624c8545093901e61a28d1e804b06ac936400f9a423164012800f1a4e01ac69784591a6234a4066844f055a09c49338579084e126a012c0790006009414691ba80f3002c016801b005e023c4458d311a6e116469785e712b1003e09c8147016602fc005800300d201ac6918d2f0ed2116400b82d51a5634c403c88610e2e0d34007834b0ebe487468f830b277a15a406140259a4e34ac6908c59004a348c09c857d0182071c69884591a5e17e49c782308183000c09c921d1a3e030c18593a50695009609c8147016602fc060800b00061da469482d51a5621841a5834d06ba0c2c012921d1a3e030c2b493bd0ec21d7c2e78766818702fc2c184fd018620ca012c00b0632003c69884591a5e00942c184e909da144c35086310dcd0096950876107323952007c1c7254221ca005c00300560094019813b1a5e0e0468f800b089e118422f845908a634e469a8d311a66145c20781c702721252005c0250056000c0058d350216003c82e8d38801f002c69a810b001e0e0468f813b1a5e041c68e801d004a)) (q (ReplayFast.packedGroup 6 0x66c0d1854123d9032e8f990ad0685005e0258016807311ec7bc90ad217a3cc416982bf23e6014404480391dd20dd407386e10dc61bc40ce8ce523da06f47af834b03ea033414c91731f86032c129821720f618bc7e040cb80a209cc05383a9080a4e32039d37d21a2032c29f8b9b22e5019e01e80e1029201ca00bcce700ce42b412a801680cf37cc673803d215a05d48f98e51078603bc01c81170e761c5c0338f3123ee3e7c91e8f7880cf42f47cf403985a60afc85681e10282394401c804b19cd00e66f980ef215a05d401e81170e761c5c7cf835f1ef247dc85e8f30802f0b4c15f90ad1be6457485691f3250a019c6f98ead01e2020c01e805d05a60afc1008175022e1cd400b80d901c6363c7bc805104de00e492d80371e623d7c1bb86f6802f37cc01e81751d5a03c408b873b0e2e42b494282d300ea005c0a88fa907c213947d8415184020164035821d1f6217241f38fc0823b25940b940cf81de037402081170e721c8404a82571ebe4c747cf4017842a005c03e8ce6802f005c1698215215a47cc942917306ee0afc8a0820f019e12f410b8df3007a13947d883e11f5247a41da8fb9082204d42c58ead023a37cc078817702a2045c7df87350f4a1df28a0cdf300964504673515d82920472067cdf300fa339c067914182920f0c08ec141036a3ba2067c07d19ce00f4067811d023605d407780f11ca2162c75640cf84a601f4673803d0e721cec390871722823ba40678d8f01b202540ba817b25d63ab2067c07d19ce09bc0678f78a2831cec38b807d19ce00f40708072a277021413d910c817b112405e8442a26319543298a68a24310240054e958aa63a52888c2390629425684a850ca20f455c01b85ad113143fe00d93289e2f037c78b492d891224b287ec239269943de09e810ca1df19c43b750ed80b217248c743c981b20f2278bc41508a243f269fc5331a7d1a36414911f22521a347444edf83b2473a718cdd925a238c276dcedf1db619e478b4edf8cfa19dc76f50eb958a193456450e79bda3b840a18e48939b273432689cea1c718fc35042e385c60d0a7b6c14b1ed9436e30a861b171e0cac52050d1821205c26f4c1a71bd11a0632886809a57194c69544c38a52130a864c1d91a7142a613e921291cb069c47250a187c64dca5cdc4051735425e042933aa117115c974508188b24a8a837c45322c541863319096a0bb09a492f504f84d6428281cc549209d092e2d4824aa063038c99e501581b24c6a808c03b26593f1e14590e29f571af49834f8d88ca4bc27b8c17725c1008e01780229c3b14f470e4f6b83261cc23a3c1870e8d3d3e32c92389e4f020498b4173837605ca76cc02f220d208615c882080df0f740374ed788ae3f1a10fc143043d3a562978ed68047006c0114e89864e0c4a20fc531083d39762b48f6a9c5714fc744450b8a52142a161c2c31c550e3e1c2838f09a936e66dc91dc9c3701548544de981b646d26f0c1ad264936a612b93269b2706f49144d1f850a347a6c2d20d1f6135ee29883a3268925b64b690b49a73473c8ae8e6e9a6f14c495c4d339a6615d269ac3431f4134ce87f87f6813f198c18e809f059134c621a87429a5f154c9634d2da4921b12695c5351af534a619886511049349e15b928e9a4b0cbc41247dd8fba473a691c4ad1b4648aa46ac8d519bd348638a81409a3f11842ec91109a3b0cc4049853920620992668c54102ca3ada666c6a50d4e2f7a653c65726c511f6204847d097604b402b804f10fd32963238641052619ca643c085227531ee02b8e1a98e316746f0429585f60bf414a810a98b33b247198147198131461028dab064a0a54525c1bd0691286636986e693eb1b44373497185723d3a476c5970d1223b4321494d82a61a6c98648c39bd239bc07988390ad6230a4a5cfab17c60e7c605473788a61cda482c1a903b923960a492e49143167c0a9887f00a23332439c6f1210121862f4930a90bb21244fb832713e921261968329143101ae035917e877f1a9c1df484799fa105467d482b830a397225fc4bf10562b12422c0df007631448cd4843803e00c4096482ba4ee12fc1ce8ab68fa3049408f843a8f8f015c3bf44bf897e49da059c7b10e260f2c05980748f6f1194207477d88b649023b6d3c908a640e23b4c19f009e06723b3c05500a206823b2c10118f51d8e15c8ca720c11d4607e816c8e8f03f40d9816c8e63013c052472d897612e481e4723a2e61a8237fc6ff0c16184455b46ff9572185c57545f98cb64a322fbc64d120917d601a8251052603da2f5c5ad02a5176e018801d0439171632788e48b37073c9aa4587874600a22c2c3af05ad144e0e788a289db1a2c29b8e9489d314e4327882488430ae4180836f238e0be21ffc32f064e28821fec29f26810f4629b8a3c879f023c2379260878739446f9814519cd0e660d981ea80d3198c24c400580d200121c0c3310cae1082179c3310cae024c29c8a4a85b3199496e42a58cba1902151c69702520a2699a8241872e16e211bc6190b71089e1968d948447007408f8eb682b31974123864682a71024334413b806e406c1d3933482731b8c37080a3089504d6331913082670a6493240c381fa4b9a03cc45501be105428281570ea243b43e3872307f2001c04b4065837a491201cc28921764bdc15540118ce6) (q (ReplayFast.packedGroup 6 0x41925e7c52d0a722f3a7dccc03138e166c5b34fa7941a14cc5b04bd1941a14b45af4a3f96f62ff45d68a411386166c5b144b1896214e42998bd0896328fc2988a38895f135425884af18db0854107803696f74de46368b7a8bbf177c44c4f8981a607a26c7d1a5241a2f4a6c4cf6b24f21c32633cd8f18ce10542098d8898cf3e9c20d8d8c908f211c7c484130836319a6c7cd8f1f72105c7d44e4b8a9602840d081611c960854107813aa4cb454c41787ff05760a8c468859709561a82930c12923e5497e35286ad0fd22f542958beaa4932fcc2938beaa48b070427851b1a3622dec1968b04a4830b2c139523d825248f28f6d1ed172939960de8e64a47b1a7c7de4e718bb605b2458c8b11ce105464588150898b22c42624c65916231924b3c8b112cd35064588d40a20f22c48834e1b9162386a6c9c8b11b25027e458809e8e5b22c439643cf91620f3a3b2c8b10ec910ee458843aa0cb22c483247d191621f42391c8b10e451d8e4588762a1f722c487d520991624822099c8b1026504ee458813aa47322c49b351a1916246822d1c8b10b4526de45889b6a46f22c49994e73916239ca154c8b1055148a64589236a3d322c48f44821916220828cfc8b1233d25c645889709e4322c47905173916245ca24ac8b10929455e4589156859322c41644e61916239828d3c8b1234d3b664588ed8928322c44a04879916221e265cc8b11971078e45881e29c8722c4721503d916240f2820c8b12081035e45880d6806f22c401b501b9162406a810c8b1204148765ec865322f6294290bc30f1bc9484e18491f2a41b194c3268bd696234dd45148331162147ee32a864d165935ee2948535179d31b6193832b145125e629b853514711a2e24e908c894314dc2978a3e8093012428f4401814214fc4178c6d1fba12841cb851b10ca100424e46058c2a1b741d188cb0d121a2c4bc8604805314d41d18d7b0d121a2c4bc8028919734ac465450f814212940d083f50a1d0f4629483d0a3f3153497d51f78472190a8f6cb8f0c2a2e4a8eacb670c2a2da28e4cbb10c2a2eca8e3c5290fd1470e35786c6a37707648d551b5821e42b2769ced317b9238669588e0a3630ca41938b109fdf3fdc7f785051d754696327865317f50b1e163824f063d466e8fd82aaa31311dc8ea517f8cb610240a986450b4a1d82668cf0d0e521a6c8bf470b9162368c256816502521c2c9868cd09d6f150445881651d6e3c140928e70a2ff14fc2048153263e147a8bdcbe520fa2ff28bbc8b112ce4be401b4eb78576059439487671f2e3ada8b1c30f0d4145760ea89c0861f22c4187481587ea20528a7c29f14cd450610a914085b308e416c50aba15615d28a0c8b10e4e3c141218966a22b0c6c0b750a9a31242a2631c8b1024a45da4b4c8b10cba07d412381590c8a1a749c28968908f211c631510b86f20e92868c64d1b91428629b9304a127197c81650838de6445283dc6b31ee93ffe1ae86e69fcb0f847834fd98a7a3f627ebc45307953f1e27e840e9f7f1c443d7825c9e7f3f9479f85d51fad3de632e86e68dfb1bf41aa40af815e01d26bdc6531af53dc60d581dc9ebf0aec82841118252044499a4f11a69236aa75ed14f1e113a1629692f49cef17e434d8f0c8c17166430585b48e1705947388f970e16428a738c69f2106259a736c2471f2e0c8c34e82c1038a46746f2431d8d420c7410545158a2a34549699002926f1a7434c869f0c0624dc849427380b209ca728c329065627e2717c6410c8e0a4c105434b81aa0d2a28ac5152142341a098c65f075a152409843f78c9e0fda70fc4151045003e7508d0f20163ffc788800f1ce124ee7818ebb02ee380a262c08b1275115e22b91c28983130484e84c515d9130657a84c1157937ce7a793489aab02040438d549b0f3b746c381791d4d369619789ee9a833c948bd4ce580c611848854c658d42259e25d84b9006d20ae7318e751a8a387c6de8e7712ce39c20c2c1851056350420d8e6c835304bc0d48e2f03623a12629c32f23552e6e57a8a77053e2ab23d8cc650f6122b622b867b092521262cf90ef19491cee0ac84711bc91c2e20682c88def14c46d2447b9ee24a94033427b8cba16b41228642840322b466f41f5848e45920a8c08d0e1504260de831926f90376069849c819f423475e8f0c814b12fc7d640958a7214d451d40739f8a4bb479a4039a31a050200bc2d3057e005c8568f9f0382050200bcdf3002e033c7bc90ad00e6094c1358f5f237a339c1e1827b1f3e42f479881f523ee485c38840179be6363c02080391ca203bc00b91f3014a094c16982bf25d63ab40bd80cf1ef2037404a40cf807247cc06740a5807247cc0528f79019f3f1c7cf40a58072005c8f9829b014a07fc92c907901a207a40f586f306dd02966c78df30072005c8f98f5f014a05ec75692eb02120b4a066c5a52721029612b80dd1be6010472880ef012b02543908739022e012c1e14073802e014405140399be639447748143002e47cc169869f0d3200e46c7808900a202940398ead02ee260201cc1a9028603bc629804102fe036c08b90d90e720d34390875d012a025c99c81dd04a6212429880cf207d005e8f9801705a60afc01c80cd1f3d00e68de8038823b04740cd40399f3e005c7748df319ce052416982bf23e6033401c80ca819b) (ReplayFast.packedGroup 6 0x2ec4387864d0aa2476423f84ff175522562608b6322a61c3c417882d0aa213cc3c7902517e2451495e814b08fe2fa2144c289112a39441958a45148232b462f90b91486199440a4895851247b404a8b7b22a620dc3fc8a1b06622c144d98b93112a2e3485a81d10aa6154469b8b8b09563c345c348958a864c8a40ad34d0b4a4d6a2d8c2051cb50c5e379914a851302542d886db062e2a341948abb0252185462f9153217220bc41686650ffe40941518895102a12b41444815964a20545f54895a57a13cc5938bf3102b4d342d28205226d0c5e95781290a962fec5c78329165212bc1cb8c5f09e62fc480f8f55112a20bc33285510aa61e3c3e58be9062e205470e45b18db602545b188f916a247542d883290a962be409484af072e454c41787ff0b71130e102866526a1100662f90b90cca1a2a188d28d23b102566668311080202545f28bfd18062da45ca864d0d6624c43cb91452656052c11c84c3148e14dc9a786650cce30042d2894d0c924d3483e8bd907ea0e0459744c397ca193435989310f2e1504261493190b21b7c37591590a6a1994600912117b1130e35991452656052c11c84c30a6a25345ec44c38c9a483c88f40958982130c2008311199a24c48a9882f0f1e2d844bc8b5d17c628ec995864d18be4bd411c8be1012a16940a98bcc92f3454c417878f0d56232c51c91452656052c11c8979129a2f5a4bcd0b90cca454c417864d18be47646e48a43224225e25b0c78f17be2d8c5209145265637240a58239129a363a51ccb6721a22832498cb8f17122e4c50d864d0a6e4762261c4c109851c063328ba68a0714d48ec44c389860c4420085030e0228e42a09153105e20b43c7902512622d845ae4931a2a620b4812882f0f1e19348ec86ab0a82232c297893116c3451484f814b241d24c65b08b9116b51c065ef8bfb1262317c32890b917f2476433285350b4a17e45e9450389860c4420085030e0228e65f18b670d56454c465882f17ae24ae3c7914526561fa60a5823912991c0635591532172317c417882d107219943c787830f461c044658b5d251e2f8487e932a8e031aac5d3868b26560d4416e829f10351a2e5b2912116b5140e5fd8bad22a624c441c829f26dd130e1888b8f17122e4c8f68b510d66232c3f48b86880310042618b950656291a261c4010e0210042d8831109860cac1948a3b148a2904359915318be232c85c870f105e28e433285510f1e14fc18b44c396f61b7436d8b8f17122e4c50d86050662454c5c38b05105e20dc8308fdd0ff21bcc1cb868a88030c442008b9506522cbc1938bb30a824c8c27d440189820c4428183290a82454c417878f126210044958b5d17c62c8c15b8c5f21721c3c5ed8be08803454c41786ab06520c9c36e86db11963f741cb84c30e1e15445f78bb1165a2f5c92586630de610045fa4bef8e1e154485c866522a620bc35588cb0f1e0ca42a08c5f062f39dc15b8b2117aa4d3411c8d3d062d2e9e5d39121175d130e93b84c315f124c68a9882f0f1e15044988bfb16c62ca415b8c5f21721c3c5fc8bdb8cca15449a6827b218608e48bb8317013604946394503971e2e245a886af0dba1b6c8a988cb105e20dc5c38fdd0ff20e5c2818b910d172e34067c6dd211a033c345869b08d617e25c8c6f312451fa685c8c5f0cca44845c84503a362130e050887e86230c442618b95148e0cac69344c38982130c18883d1199a1fa43578bdb056e1b1c8a9882f0f1e451465e864d17c6140c5f64bdb971e40cc5c944c38622130c380d1ed21b60cac52244c3862216c435792a509863944195870f1476290414788cb0de640bc51c44c3862216c435786c5105e1f6c5c48a1b1716130c4d945b196a20cac50643118982333485885b117ca2ff46018b69172a2fbc359864d056e128c29488290e02409489485970dd60c4433282390c86196c90e45b1a16216c2281c5030e1d1fa65b38b63251a4c0a2d8cccd22f61abc362926f238e1abc362882f0f1e33348a285b117c62f6c44a84ff0fd116c615b86af0d8a20bc3c783110472333485c88950cca35ec2818bed18be2fac2d292208a071b1441787db078a14a428185b123b1471e5c48b93238e2e2a937c82f0fce1f6c5ef8be90a52128c78483c523b235ec08783970a1e47ea8bdcccd16ce2d8c94687e8a1634a949378b69172a2fbc1948b2f216245ec42850b1a57a42c45fb517b97ca128c5fe86dd0db61f6c3f38fdd1e120e5c8bd810f0a1d49be9529153105a4094937882f25724b1c559832922a620b481292c916464af48588bdca593454c41783290fb61b7436d8fdd09463c241cb810f097e20b4812882f0fce153428792bd0cb64b22287c54d0a1d4b266868b26a58f2e245c58d2b257a2e1c5c6865b0de640ea95cc7e70fb61b7436d8b5d16a22d7c93b8fdd0652128c784854d072e2be4087850ea4df2e3c5b18be906524af459490b117e132f665e8be887a30f449378a3a9a4f33345f28bfd18062da45ca8bef148e0f443268d26a5572d9c5e89302a54b0d0c951c4c10c5e4a561848fa0a51f2f8c5d48b23053e0d42946cb5d0a522d7a6bdc831105e33346c7880b1af62f6c9618bcca4ef2d745b3860516b547ee8fd931917f549c65b488a316a549be29b852d17b549b6337867101ad499e3529294a41b14cc36351a58956)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x189419583311605205601a802104391c3625584f08e1714a429a8ac08e0314bc29a8ac28df312b4350468ba0364682341c33d067e035a337c0211db10ff609583fc8c4b0cbc42e460598c6068a2cdc69b0be613c22c3ce1b09a9150e8f98a9889431b0c26044958cae34721fec123006d0cde29b852914ad0c8e1159262862f14c42978c08849b0ae40f1c5a526e104e61978dc88017130400540cf896a419204fc0fd0259002e8a988370ff220bc04f91fb156e02540058139019e2f8c15d86ab0d5a40d45ff859726e1033e35588cb17ae196c8168bf50a5e1b1c78f8fdd17da0e5c0674139812a454c04f91fb156e002c0f18317064609348ec865b220212ac19b812b09a604e44f084090a5a2aca19bd1f30b0a0d742538daa849b20bc36e824c866b101c09c4323956e027c8a9882f0016078c32d902d062e0934250859b14750c5e04a800b03c6196c816809f23f62adc93284fa83c7027c8fd8ab7012a078c8ec831707fa12c218bc09f23f6078c8ec809522a62adc005831713c214e45574317a3f605f441787ff217219943178317054604a438592a124be01442d28ffc862f42246bd41e3a2a620bc04f8ab70dba093404f91fb156e025493281e309f50c467698bcc83c702540f18ab6849b299c29e89e083c70aec31790b90cca199c27983110b4a4e4468241c5881a056204fcabb03c6454c4178ab7012a002c351864d038a202c29288350e121974431824d013e290c686853317e5093632e85251a1a12c20e2cab70c9a078c8a9882d204a20d4384882f0ffe0254005865d048e218c0e2824d013e18945218bf3062e0aec6d59101270a27140f5835d03a23bb204fc2470cba4b649b686650cde19c47078c371e42101c14d831f013e0c8a18bc2470cba1b745f98be1057636ac78f8fdd270a0cd44a08beb072e38ac668424d812a2adc0f19153106a1c2412692d90cca30dc14d8d4303e9093655b915310c62ae20e2c6f3205e19746868543048e19740e2915911da2f842c38bd483c7025418b809500162adc8a9882f049a1a8c326880b066e14940f183fda4ca3a7a0f1c65d1d02078a19bc52526450c5e49a81e2849b025455b86db24ca2adc0058095062e1b6c356824d17fd0c5e04a800b156e454c41788350e1220b4812831709f509369b6824c862f1b6c35592a7066e0c5c14d8c370d06199c23c824d0dba1b6c5f0831118d63f7219bd2a7066e0cd438791590aa21be424a824d06232f843028bd4849b091c96c866f0ce23c8485980d6838b071496c41e38802071633290b88017002c04a81e3175a47245d8864d1452071458891d90a7214b45d59153105a409485c91590e01078e26080950016078c8a988390f4609345228353039e271a126d15310721e8c387855121721994418882f0d46193433383110dba14941a8829f07fa09346848e1d0d1627e429c840916411a2e6d1817d242d093612689f90a5a2c92126c24d0a5a4b645f543fd8dba4ddc1268dc915610c466e18d2513f2093696c8a4283c72fec520832f0982454c85c88390cca199c3d18bf906a24b6414f8b28838b454c41690252172456433292d9175d04660a181188017025401182bb001605940e2400b8982002c0948ab706221abc0f18bed24a60e5c91e933483c7454c4169025257a078c2798bf483c704a43579253072e1c32005c4c1012a2adc18886af00162eac5d48f412425002e8a9882d204a008c63c866500162fb45f18529080247ec78c8b2c801720b48128c790cca20e43d1915900162fac96c83fd1649002e416902522b2193463c8665105e1f9c3ff8023257a002c8e185291561002e15d832d08022c8c5938b2b0a8e169435e85b90d420e8c25a8b210cb6002c32183f5080609341278cf303c6318c7c24401857608547cb8161242d07167af8ecf038a3ada188c09516ce2d8c8ea864d06222d4c506832f22a6476441a8bd10a721c2440a8af90d021994333868a86232d8c8ea8b67012a0c44200850385764002200cb5f0c9a2254355812923b214ac9298b5b072e48f416b431196c647545b3809506222d7432688950a06100247cc16505763d7c8a081c51d9d0c4604a8b6716c647543268311112b2d4c1968af9102b42e4332866725b22d922e2c1b703d5166e250853317b914f61988d9489ff10343204289814215340cf4095812a2af20a7cdc10f1a15440a5847e812b130429e8815151a0a2404a859b0b8a13fc52291530e1e20bc2a8878f228a052c0a7889489ff193435786c50e1e1b1c41785510a4a1e3c8a2814b09fe11fc51e8bcf0a66196c6868be68b8b2fec52091530e1e1714417855117a612ac3c78f0d197a45122cdc53d102a2a341448095147e166c5228fb91761166e32691530e1e476441785510f1e45140a584ff08fe28f45d5859b137d14f640a8289012a2d8c8ea88f916ce19343558a0d25561b1c29e85391f4e343432d8b5a91f328348ea8b53135e073c9384815898229ec04a8a8d051223e440a91530e1e20bc41685510f1e4094279914517ea052c95e889588fe2fb240ac6af112a04a42a5864d0d8a1b1c417878f18be42e43879145265619942a8814b047206840ce847f03ce49242d288150c86196c6c448f994f602541448a8d112a04a447c49318dea40ea47cc6af0a961b14417878f228a052c0ce81c912a6) (ReplayFast.packedGroup 6 0x41526dfc46709392fde6018bd9090e2fda6ddc54b0a9a0ed2649d2d1193531fe5578a67157a278429c8bfd866247624e3c9c71376121c4e04b2f8b561a8249dce7507d6398a43bce631a02380c75d893b10ed274e0058b2f17fa2f6452386a505e5273e02c808f070e30da4e5c9cf13a612144e54861840a218496e498b93163302514cc93145231fa6d8c00b157936a60be80089b4f206493d836e9b3b41fc69e4c7f98fe325261bd173186d273e2418489139d363e41380949b13027c19245d59b12174c2ea8fb69b133cb42e88f369b0b36c46dd498d8de2330c17790c706dd262e79683e51e6112564f08ab114ce2abc3538494802300443214989a1722b2a4c2c9a9132a26044ce89a713460cac8504251852609422fbc98d1316263c4c289890d5e17da6bdcd5f209a00442d5906a9abf190c322808f061d355617880949a7b0c1c37883749a4f015c51e4d2580ae0eea68ec26b0649109e213928a9a0b015483186a11c36168410e4ce781b203846b24c0b98163ba2656ccad06d9338681383ba99af42ec85e836e99ab42ec85e91d0997b00cc010812c995b304c24e4c9f82fa0aec6324c73a31a07aa635c35f16dd309601e803b0005145666a83dd19ad0bc6178851494530fac1f08e66914f0c040be88a68d2f1a6c34b8a28904f209c61283ef07d23382612cceb07d63eb226fc4df18d525566c28c2512aa339a5f6c4d3074e2fb2449c0d520ee224a635cceb1f820f947da45a78d3a169c2d48c3787fa0b4a617c61115e5309e331805a9843120c6104c25a21e0f746704c1381aa4492605c3eb1dc530261698bbb80aa415a5d7c5f305f90d2e1a5849c972f015c63d803302592e1637385c70c512e0e83b849c904f3f0467383ed1f5116d6353882710060e842da868f14a12dbe1ba90cb06e12cce24f801694ab309c2968a54936726cc5264a5393fa14e45984a21944214e429589fe944327ec2968b32943b287429c852b144128765cb852d143928ae5c28bb70a5a28aa4f2c9e70a522792516ca2d0a5a2eea19bc337184a14b45294b2593d214b456c4affa40610ec8d044ed89da1b1a507cb25141e14ac5084afb95f614bc57f4a13942614b45b749f393e62e0a4e8c9d1175d3006046808925252ffe0b483248a1f3c241e2810f0a1d2fe68de8cc097eb14dc5fa4b858a7214ac5174b35970a3da42948c2e8ae314d459a41818ae23db40c04bf58a5228ba5f9c325270a1d421d4c3a922e52fbe51f903c97db16141694beb96ea0b4a5f4cbe304e52f9e11c932a9633074458c4be58b3a4dc25f1c111255e0eac8cf4be1841e2d7a5efc3ab22e5144e197851290cb42f41028daa826b21948f4813484e704a4139811097bb448c5e2c3e119d528ce8818cb894130cbc19689fc93e70cbc1938a0893a30cbc19689f2918f28cc4e888c71789161634f858480171b0c005440182fa10025edc1291c95166e34a859a97af1b0c04a4bd184764502456c0eb11592f3e06c8da88e6f038439b4b2ba55e2caa5e6c1bd2229182e326860a947f168451f4bbd81063552342c05d243111f629f847c870314e41c044ed8d0a13b2410c69b10411db61f2876c908b10544224079835e01e23a2c2850e892ed672692ee9763393491c4a5b9c9a39ca519ca331316076452d4baf94160cc457b4b83969e0cac5054a3194620cac5c14b15962a0cc45164bad975a28ac1988b12975b0cb419789fa96fb2eb45be832b14552eb6197832714392e9e35e869d174e45ca5d5c2151eb509061208110975305f415d91f3024646925d3c3d70c0d2e5694384b320c92e461688dfb0b712e3e24e844496eb1a7c81c858496db2db42978b748b0b0af41fe858522e52e167b48c288a1f0e5c2874a25971e28941978b84971f0c9c1958a32965704a499a821b16552e2e23191ac971314b45b94b7b9e8a29aa57ccaf9181614e452a4b6b837a46725b4cdab270a0d225b2c6c30611059e0b38b650a3e1a7c9134b6582ce14825b1d2271d9d2c766df932f1abe39e252bcbc50a5e2ef251aca5713be0cb44ec4a05963a28141968a34963b0cbc1988b1c96c304240de915f05a52d7e631917305a52d765da85370a6a28aa5a9c6dd1b4d1bde37b8ac30a66278a5a8c2d30bb6491a514cecd2041286e514853714352bc65789383159d2d0652f853918352c460498b1082430eb40904b2b8426406a594c6632201220e4418a4f0a562962441c5390a5a304a178c2f1110633e41f48d0289bf137c67383e71f612c9629c852d16d52c8e35586ea9623044c0014b0593de0cc453a4af98a6e14d45274af18a6e14bc4f44a5786620cbc5324a45873a3072521c93707ae45ca520ce5d1b3a14a45a04a3f8752323251ed119025928ee028805503451a2e196832714c5161e1d5868a82630eb464641218a96182432f81310242161a51cc59d12e128a655f853913c9286e29a89e2941b128444589789407280c36184ee9407186c3098af093f3319c557468b8b3a0ecc34549c5875a13ea4d9c52d0a7230424d7c3fd09a9161e30492b11116173434d86950b0d25164a283e707c6327c64049799282167c89947018e0214bc2988abe8e031c0456749539a8609da49ac69d126925364cc8613134924d634a8934928340f42d08970926b0bf440c82fa912b0cb41978a0290bb194c96b462590ba)) (q (ReplayFast.packedGroup 6 0xc1838301001e13ec0f385470de601c42ca84dd0c5e398a038c3070006003c27d8c350006197416893312541003e25592a8800701c41838003001e087c13e811b211e03b208dc00300e20d9c183811b00e2000c007827d03520d641b288a7060e0b2c16880590bb608742538ce1234a080c26b8dab10fa456c70e8171105605ba13ec42f0859087e21b8d30823740bc331910109f5003e001830705a21d5c634400384fa085c1ad835d04fa06a4038835906ca0a6c45383070602217c16590bb0436084c2e585c31b661d0c9c8915b0a4a134484384fb076e223c61a853b0aee0ddc001800f02e22514277400f9b5608e424a811b001e25344d4411b93da184c4f8400f801e1a8c3098a7305e62b1a007cad714ee2c44565400393a64014750800f000626444cd89a902362602001c70d000618dc20a8c85199632fc10f8c9a86bb134c960435b84fa085c13e8071114e0b2c10d82131b660d7427190f906b50d7603881a904fa084c45382cb043636cc183819905e236d213ec07106ce09f41da84d10dce09c4814407981e201e213ec1a900e20d64183830104fa0b2c85d835d04e2099c6d5809505e2138c87c8dd306e7450c4a8864486bb01c418090bb059606a413e881506ba0bc48d18dd307b50d7618083071b6109f613e849f0cba30d21add1a307b509f60cc80708237195c5fe40ab8bc24e42038c30700e202ac3ab836906b501c605582d1060e01c47e480eda12613ea038c1a901560b4416588a7060e0c041a6835d06e61b8437186f3098231a427d8059074e12f425580710df6083c01b80ed113e095427284e709c22ed43508095200a24ec2248ea1209e3a6c13e86930cc209e42e788fb00ba40c47058985007a052475a8e41023523ee65588fb0e6b1414687427d99ee01748188e0b007a26140a48eb50236436439a81770f823a9c13e8e8c930b3c541f28f0a927710c431f8276913f0c1c1ae83730de602ac1688c69113e1bea47dcd072352343a44fc2cb114e0b4418384c1035233dc31b820f00b217dc4c446fb86ba0dcc379830709f612ac05582d118d2016426081a90596229c2ed821d234a418c273882b19ed01c61ae83730de60c1c27d84ab01560b4463483a700b2130437081a90596229c180834d26ae109437d8253041e09dc44f825509ce13845da86a1012a33dc10285f70c7626245de80711df201740a48eb51c2e37ac7088de32189227e453830706ba0dcc37980ab05a231a402c82cb03521b8421286fb041e130467b85f71057262431bc6371c611bee10e84a70406191a1aec0ab0eae0d7231bc149028e36f20b7c16f1a310d761ae80ab060e0d6e72884fa82df321444f8cbe81570d6c10b8213043606a40b780ab0596229c1838db30b1e162468685cb0b8236d49c882f086b70b440b784f3076a06a405582cb060e0c0437d8db105e216249c88d0d0cba13041da85db23e221dc1ad863711f633dc26083b5097e26140a28e028df705bc2c780aa83533204109821b0596229c37d40ab85a205bc37982cb114e0c1c1b981a90436084c10b8db3105602aa43bc93b19351d866178af4815702ac279859f0cb23d3c4479087076e0d3c3fa814d219a0e143328bcd186a1d846da8877128b280c4a289f090ef401400788771313269c4d48c5f134921de3868003082a2622001c00325a23512415c8a7059606a410d82130df736cc37d44af895e28a20d4cc8102de13cc1da83010de60dcc16588a7060e06a410782150cba36c42fb8c3505e24e448a1839112a20f6c3228df3182517de2d28ae883533204168816f09e60ed418086f306e642f416583070bb6205405490cd0982374c6d8887705e213748a183db069e034c227816d177a20ac0d48dfd0bee2c746c38ce918dd37f63868dfb25a20fac6424877860205bc379837319020c1c16885db219a459c279849908ca304c1a7830b02da0ed426084bf10ed374e35e85a50c074e443014dd1842636ce2ce8ae8926740a440a83db1ccd12be2578633028624ca640c3070c5d05be183816f09f52ba64bf80cf006d05be16581e302de167c32c8c811e9e2ba41b49077251236ca574c2cb03c605bc32c8c812562350c10b830715d236d655e8a0313a5350e8a189510fe92ba60b7865919023d3c16581e3060e13447ff849f1a86127c7158e4b14060f9c57489f1135207447834db3928632926a1ce2b19e9320616581e30df70c1c31644af828a12bc37d4c7f87d60f947c14933926632025d5ce0d1bfe37f24e9ca6718fe195c55746fb9ba20f846e944af8292051c6d983e11b6905be18082cb03c612ac16888a7060e39cc34a85ab13a6085432e8bab061e12bc7ec86e31cce13941ed810d01a641dc0b78d430df5274e2d582030d2a21f431585db205240dc691821d0dca014424f8e6709ca412c1ed895101a641dc322816d0472274c7158e150e1a3c5494189809ce70c1c16581e310fa18ac1808e730cba127c6f280952722399c2688fff1c95379610a8de51e221cec86b4e7383c640a49c88e678c56127c731489f9956343c44f8c9a9cc70bc46d8444b998a112a72ec0330775394632d91009c9b18bc2608e4b9fc638ae715848309122b22715cae7090a2b0a386cd1521223c522c1c699174e0f5c2c1870c9bf73c0c68081471cc504469578bed022137262a691e706d2) (ReplayFast.packedGroup 6 0x4fc1e0881524b60ad414d800900061824317837f24461374272854112ca464c8bc81c906be052c0cc91f904e63e62156c5b91fba1ff43f991291a6e2cb45b38f8717250a3619487731f0d09ce119827307462fc413ecbfb1386121c1e1427393760804724423386220f0c4de41998c96196c0cc821f0f761efc3ff878f103a16e411988bd049b2d345bc8f87174908ce5d18b4706520c4a10fce2b07e106660a08199062e087c2448d32843f2914616419998520e7460a4141929601ac1cf83a109120f0c4e4413f800604fc317862923fa330a09fc81f1aa904ee004800304e501ae1cf83a1180d002600486f3000601ac97b931102760dd436082b909e64e4c60484b72532042414a413b80d60024001813f03ca04ea09fc06b00121bcc0018371067604ee27986c105724c4497b9393147a302401582fd24f616742cd813f0ac20aa2060c2bf028101ae00486f3000613dc060902f042e18bc26084f300d5030600486f3000613dc6d4813b06de0dd40f280ed018247cc1698b610d3e1a6434e8c7725324c7408d8cd7182604cc91181992126086c0548499043d06663798c1319ae20541ed84f7182604cc9a8413b800600243798c6b1b52030400182d3057e1a7434c869f23e6496c004911b21761bcc27b837103ca4bac15680ed18ee0a3494c811b244604ec849821b0332087e5d3862d104e27e209dd351043d03066d4800900060b3c02a84f316a2424c6e884f70c5a4b047a740a58c5e1304035c3b50149005e09d8d3c8013000c00486f1002e085c03540178006002400b86b9102d005e001800909ea005c119866301820b4c42182150351030600b8009000608cc10a86b90d3a08cc331881f0c4613d451e824d005e0eec060424da2e61bc420384471b3908ce378806b80d641fc5b74009801213ea060c08901823a020d4c83b0bed0026004801705724c4497b85491132048c0d441e78112023c0648b8e8183023c06480c1088906a632d8e81061d04fe15c8b508073468c24e400989f6005c00185490072002409f862d03520b4c08d88b4835304fc8a185490256048c5f781a907b625646cf820f017a1b8444941a98a920e9c40a83d50466196c221413f87ae06a2004c17d027e00220d4c5a70b0a4dc201cc017000637145f58003002e00e46e2862d02462fbc0018017007236c426081230c5a06a406e814117da2e0c31689891b0a33aa0d4cbed05e100e62a484ab0d7a418c01c862f126e0b4c9b8812b0b4e087409fc6631d0100e67e482cf17c9005e001801725ee4c4415c86c100721bc427a8305147a302417e85e31b4d042615c8a3d18122eba01cc4fb002e00e497b86c10572000c255889902460a54831813f021223644a0410983d64c4410e92f702461b0415c800302120ccc19c81a903ce0c3a0d4c21d24b609c46bd410985f249ec1b64039802e093427d40178006005c35c84f5103e00e426c84dd035218a48a1821b0b7e171c51e86a1232647cc15f854f0a460424975887283531bc435c881f01560f5c2f382bb035217141b7925b269a01aa0d4c2bb0de234f44398b6f23c20854062917282e3127c25f8e2b21a901ae6398b6e8073005c37880031b3a1ae440f84f500720aec8f98055147a04b42df80fd1f2e176a01cc6b909ea00e413882152326153c259806b09e215ec2b2813ba3c221ca035c4b304aa4a142708c090a4610348b940398d72207c27a928100d618a410d90410b7e171c2e486a123260afc8b9854f072a144401c84f080d71bc466b86b9103e13d43118b510d3a47f4303401789f6127c001806b0c5a005c8f982d30a0e0afc13e80950276046c413413b8006005c8f9806b0a0e18b416982bf04fa05c404a401780d6005c09581230352085c94085a3059e085c940813a83530b3c00b812b024601ac0d4821f041e48fc4ac421fa34620541ed41a980d60d74733406b8006005c85d81a905a60afc10f893700d6085c940827c80d70b4c8f9849f012a209c02c90ff00d5087e169862f042e086c94091fd174d06a6001849f0256048c5d482cf234a2f9487f862f1b1d05c624f84de802f13ec0018017019241dc1b68c13057647cc02a8ba902e2085c10783fd07aa134c7334171824603242558170802f127c00181a923e6087c10b80951c56005a10fc00305a60afc6d4821f0c5a24cc13ed03d25621b94615421f80060b4c15f91f3093e087c49b83d7023640f46c7421f85a60afc255862f0b92086c81e84d51fb21b8c8e88cd50b0647c41ba41a9859e048c09580030352085c10781e7234a0ff4269923f1ccd079e04680c512a607ac76541a9824604ac2558da9234a05c6682869502774e44316813b207a1964958413ba052399a093c6bd0876181a08dc05900d503b690391ea80e326fc2a989c0800701c43ab807100060c1c07689c5023503b60018071114e0c1c07684fb232212ac0938dc90bb6129c09d82030cb6000c038903b06d207e4218864682df003c27d411b965613ea076c003001e03b2038c00300e205bc08d807100060c1c16882170b9613ec2a5874f06d249e40d1411b80e2000c08d816f8cb2429208dc00300e22cac076c30709f501c6180830701da025400180711b760ed4279849f023619747ff8e4c823740a403840ed80e20ed46d7922f114e0aec81480592412469434a8de480e3))) (q (q (ReplayFast.packedGroup 6 0x9fc23188a88df3305c2998a4c8d8f294c29a853713f508ee2a0823a8c931964324401b8b56006a08ac64f02291a36193868c819f00bc067469f8b3a24d234cc17d11f11a5619388c28c6f18dc8bb464981aa212231dc1590e76103a31bc08b011e147a319d29d095a4682318c70908390a5609e82948abf157c2058e1c8c272dec56a441d87ee10742fbc665225d17d606a878a8bc31a8c355927e809310242fc853f02b2329423b80d3009117169af83c887ab0f5450740bd881217e4652846b017916d60d88db88b2b29bc2978a6a8b0b472c9c442818502444a2c1c9f11596024c53b457b934e121c4cd4565865e34fa2b0caf515e6184455e454f8806035a291c2bb064a4e1473842238a82058c1114515841e08541658c648a2314c42978b3089af135c7ca402980522a9a283c3270f1900a654f8aa500522a82088c3090221138e2718aed0c9e43aa27fc6510c9a29c2273c215041e30da271c65321d5125624a8a750cae2b2226bc5270a622b02268c9e50a5a14dc5664395872a2f0436344b58c123d3a24ac6510c9e29a2224c6170b69111e8129158888b336c63f85148887091c5f9443b9f6a2f747d6442f83b20c9c855442da12224a2214cba7035106660e78198884331d46e58caf028a38821f8c9cb138d0eae1d583fc87ab287480c8a2a851b0c3c14680368753357c046830f09fe00da1bbc1d907510db650691d886734a741bb427d8c4a09f419c836d14aa14dc2948a5886730ce429b852d16750f0e5c48a1687630ec43268655161d0ece8d987e920310ec6586865117490ce64fe852913fd05060be812b07fa196c0a043118622075419c43a9839e28021cac3950ca219545e54395963e193458d437583b242aa119c23306ea076452e438f996605147124377861e1be21bac9b9046628da1b8cbb318a6291a1b7c6331c0a0fac7f2436d8ca20a7c405916b143d0dae2a883698cca39da190c2551d9e070419043678a6a362a0c2cbab108e05140c24365828e39621aec4d3172d0d6e8a191af0c810d6661a857d0852146a0f0c1e1131d0d2e31b8c9319090cee67b8ef9029237e219cc6550c9a2d2201ac5ad00690cd627c8b9686670ecc5ef43178b4a43bc92c864686270ec41d443118c9a19545034035861e00d40468d5e847708ec4b3851c832b32c40ca8ee2860b05942a084b9081a148215ec0d519410ad625a8d72855b174c2e88f38855316ac146c5f5003500d6187863b0c62031c01a427d97ea28b2128c65b0cd209443204273a0262fda138c53b1a1109365048b14846707440e78bc8843f193442641e193aa07544dc4199939a193c32989d6832b0f847724171a2ba26d2076c2bb22e617d4076416f8d4a333a0a0c3a7027f0cd48804127981632c2076c69d003645ca035c47508da192201cceaf1a8100d62d58d5f20d619ca00dc4070cd1005e6758eed028e394a004c0090ca2193c3268b36801300245a686571839002632986551671000e02580030012006c00b86c10012000c97f82b9262200d410b877f007205bc182936d0c5100e600b82b90012000c97f8035042e04ec7f48629060a13ea01ac009002e4bdc08f86c100064bfc01a8941250213ec37883051a7a10842e3819506c500d600b9311006a00b410e4035802e4c4415c86c10012000c97b811f1a0a4714010c69b22b60bf200bc009002e000c00dd083214a09c484190cb1e1d005e01c82170006006c00480390de2492c24f84f5076a005c01a8021027d00d6047808918ce249a010c3b502e1005e004801b09ea00e4378924b076a000c09f86b9027600d40198021096a18a4832843b07ae0aec4c6839508e2005c0f0813305520dba00bc6b910e6005c721924480370024035801b005e4abc1dd816e80d70024001806b24c213ea035c0950006002401c813b00d618bc09380ec8277083c10a8b5e824f000c00481e1012a00e401a80330042049c4368135246e03da093c62f093e13ec2a58129071e137a076c009000632b40b7805917c20e1426f406b80720024076836b00d503b627d82710e9d01ae27d854b0252454201cc0391b520024001919f0b4241045f1806b05761a8435c84fa80d700e46d480090006467c01a806b0de204fc31180ed06de41e460990d725b903b6004803900d6000c09f8da9233e16842e392ba80d70024001803917c613ea01cc009000601ac169812901da0024001806b05a6049408f80391b5218bc37886b91a7a078409d8e1b0c52335c26c926d024d04ee25a8b2e80d7000c09d806b01db04fc27d406b82760af415d869d0d321a7c01c8da90012000c304862f0c521bc469e836f03920784076931d217a0d2c6098133174e263409283c1004247e417086430a82192c3b3814b00d6333474f82330282066413e8bd2833306642dc82ad0ffa2c845c38b5b22523e1a0ccc3a316422e1c1468b5a82832e345f88b271f4a0ca4833406b80d6050418b84bf043e1eec3de878f0fee3264126414182820662035cae300d606662dc8f7d043d00e66d4813b21760024001803905a6047c092821d040613ec09f93910c5247f4093413f8d72207a01cc199027600e4167924121761a6434e82bb027e205492d800309f6207c1bf864883331a6416792410012000c0cc881f02dd066685d86990d3a0aec167813b0072490415e821d00a2) (ReplayFast.packedGroup 6 0x16bc77683c107ce006416a850124f63b2400a8d1e80333bb400c804b196100662e883e70032187c33c86771daa3ba485d93951d92339c3a240198ba21184404880d0f5e1c6c1e6800700323b2402590bb19624b6c76a4229a16e3d3a00ac5af050a3bb450682d50ba200541bc82291dc61dac4068621216e32c2310c3e70c412176228841310950c6618c921a909b25244b986729093073c4cc48479dfa0f9c65a481d8566207415848438ada2702383c1a30e0e068241dc72b093d20ae8be81ee903b035403448178dde40ba3fbc01d1cb9103e47a840e8fd30c7c1458b688f7f260429b899c8f7b1a943538ad08f77252424e47a99bae32ec0a28e2c8f1b11ac339445f9e5a117c799478b941a42e214ad0ad00aa084c14a89708ee718a436c476994e20a7c57647679db63c5478d867b1db91d5e4d38991053e265a237c46f0acd1cee93e91db063d0a5634d85a10d82455c14a80368df31be48044707836607ba37cd09b1e111136360844c89870b1426146c78d761bbc36c46b18cbe167c05e468f95ea194453b453b8966167c29d4637872e3d3a313c59f0bf115be2b791990d61110e7688f4e838b16ac0e284428bd31a9442e45e38bc62b3c2948ad88bc7149c80e45e194a21a3c9334573978e14bc5df444b8896127a226c2c5256d0946154865b0812007c04e825110fe38f434d844d20a63c32224c64d0891060629f81808ae3199c94b453b881238ba288c5110ae22cf2139c27318623084601452390fe413c0a9450b8f52442a261c4b721ed090e12190f485df1afc15c9393181204046b482fb0bd217b42f182ee889b0eec6928f90880f153404e895c8223000c00486c30222130c32d8009089a101c2c8903a889b130c32d844d0011101e36180030612130c00485af001618bc025840709be209c04e918e889b163481d44078cb6153482d844d0e92101c69245098cb619040a886688987000c32d80090d8624c21ffc407006d0fce12381f5003621e452d43d5a2de40421b5c3b10d360daa1e1c541218618da1d8c40921450dae2a684090bf21ca40b2816723110c460b688d0857f05942a08f050ed222c213ec5e12451072e431889a833342e41b5870e801342743618003001216bc18881990576072c29186c30b4a1be40a9419980060c442d286c30012196c8a9882f105a1f9c81284c304fa1bd415f86e7165214941ea819907fe15cc51886c706562e0425185088333454c41787e70fb647640cc864d0a162b9a15fc27d0986000c18885a5001216bc31283f303322e7c1d891d884fb09f418885a50d8616bc29d427d8986454c41c87a3105e000c18885a500121a942d78625057e06641d891d909e609f215fc0030c4a130c8a9882f0d560afc3ab83c30e0e2982261c3110b4a130c00443d5800627cc1ea431180060c4436180090c4e0aec271873a8eaf1a945aa8b59169e282c3268e84872b15fc7864311800628d400480030d861d5c37a92110a4a0afc49186ab0b5e0e548ec831126a90afe00189d1057d0fce1f982be8eaf1b0c00185af0eae148c313c6c3000616bc313834325291d5e7fd800887ff27cc197832707fe4af4511473b88863ef2291c5230df30c249b245d99faa176479e46f7876617e43cb86650e751b1e51792bd141518ee63c836b213d18361238b688bc3093c52d453ba17219949ad934c8a134ab42fb850887e7284c29983f28a171aac5d08a27173a154c784850b02ee38021ead1d90c9a0f52271c2471b6e45fc66844c38966074a250cb250a66389a1f9c52714210f565b98a1716ee154c4b689b0857f454c4178d9523b21934580424d895a074e2fc8f0d0cca0fca0ccd153105e1e3c85c932b0cca08e491040098b5e06642f086a50b5e06640049153105e074c36d86ab206a20b4812816d0dba1ab4126865d098500262d781d3033200241ea86ab057e1974261903487ab16bc27141d38b5e06642f085af033200240e942bfa3b21ab437c41d393c61bdc534913117f9066625081988397091c96c867116d106660cc86530d56454c013882f105a1ffc81285b902da0e7c5eb41998332002400186530d5a1bdc9808625140a0aec0f141998012000c3298a49260206643558653004e1b14417882d0ffe40942dc83a302da15ca0ccc00303a505b632e824711d900260e585e10006072c004865d0d56454c15f882f105a20e485c878f204a1e8c332819902da1ab481a89b311da4b6411c83d48333072c3268a4f177206641a942bf8012083c10a80030a76197436190b90e1e19942a883a9057e4cdc7de416d8d56476481a8b7d0b2e05b22afc3a107890026004800303962eb498085250d56454c41787ff0c1a157c5158a210e0e220a2afc5b9072e2054361855f095a348c7ec8b9120ea002c317843a8c1b2d74363870715f1130e8a9882d204a165c36190b9098623b2126ca4d25ea2e620e5c6530006093430a860d03963694555424d8ca6454c41787ff0b720e7c00541d38ca6454c41787ff0b720e8c12681d282db0aec1238f970c764e14019816c819f00cc067474fa3e64d9415d8bf28e87046416f43f587ea08e4323473b90b231e20e9ca1b03a51c3627e904a8df708e480b45e18c2a2b220e5c5e103962aaa2f0c53913dd072e4f788cd1192072a0e9c65323b1072e3518c53207e072c0e985e1215e)) (q (ReplayFast.packedGroup 6 0xfbc9d787130e3e490c5e78f2f1e3a0e1c0d2c1ff16bd03e626990ed198235c479685c918f618a41c385cf108a3cba049c16b1e5642dc6608f23012619f479a80f91c6605146ee85c906b903e60178ec9036a000c0f44093805e3b248eb8f3308aa03e479a816b1e5642dc660805d1e4635c406f808108f2024c4c581071e6e09fc0d285690ff63b5c38182530822172481441a583d607c40d2834d08ad024e01d80df275e278438c871b0f021f5c2478093092503e60b58f2b216e03e466040938ad2024c0f8834d054d136e0f583bd836e3ca20e8c03b275e1c4c38f80df012e22740ba856903d505ae0e883eb02d507460e8828f805e3b248ef8f2883a3012c6608f231ae21bb420d87210f8a1f4c411908b04ae3cdc78e863d278e3cba017c02f02d7012c660406da37a35c2017c1c900da3164272806d0392316401781c11e5100be0b5806d039218ec22f880d1e6606ac0a48ddd18b203ec070805d0a221b0426d915b005e35c4044804f0b4602247969063209e48ac13792091e3a3c8c7958801101e44ea017c0fb22b6136c3608e871e6603840e4803b02f207440488e87024a4bfc147819f005e023c445854d1e5e3cd430f85bf077a3caa147d0631c3648241c98f2b0c3e3cba0e8c06d03a2302479984d309e6200414741d188fe30220b5c06d039218ec22f880d1e6606ac0a48ddd18b203ec070805d011606ec12a8d210ac635c404087b102ea074462e816b24d213f43418f1d235a156c14187ed1e6e1f543ba84711e62262c79784150919158e04588f1031a030c34185630e611ec626d825501f601b401d86c101163cb48318055128248249158f2b1002094c3d8825c901f442412e480d82920b3c6ee480980ba06ac22a913b225a460a3fdc1b10fd31394719477da16e3302380c4dd0e023cb2393ce8726423cba380c4e10e6e38ca37bc4d9109d1bb689690108d6b05fc87092568d33129c78e463b89c231622f1c4dd1e65165618d8f1c8ae7138471945119d92330462c814921be3772202c1fd181d0a9635986eb0cca0a921d9c69906d32f442a88594851b1aec18182b9215a0154259916284a31ad43338916829b1c040a685250bc64a1c578836904a60dac3be82510519053657885e306d2094c1b5840902990da60018368851b0a340ff85ea86d310141b48511076630146068af10e1e42e42a8866504f608541e1452f82ca091c3934511880a0da4331893115e10a6e8a988a3105e20e40e4878f0f460a241a8829b0296444443643b395e20ecc606866312610ece1d9821714ae18542b943b3941a0ecc602821702222cd21d9c701141a085c0888af106d62db45a9863b174621443c783b286d310142978af1148214441b587e9242a1bb42a886f715f60da43c546f79e1a1a6c37b46ed880a14bc3558af1148214441b587e9242a1bb4428878f0b2a0ecc57d4595941a1c3a297cb3f0a5e2d2a202c4050b291df60b184bb261910162f187fb15e21c042929287080a1a64404852f0efa2a4a404caf10e02149494384050d321fec547877d81424804331877d042a083c33283a88ff72bc43808525250e101453e852f1501101605092010d760ae4181820f241204ec20284a48fd32c1c2978b0a8efb1acc36e86eb125621423b9c6bb06061dca393ce6d0e4d1dae15d81611a3a487a3a2cbe725b91ca60b48bee8bef154c5bf85f71d7d1bee3068dc705321002378c14b0a0d1a7607091048d230aec5b4463185761fa2310c51725f9187e1bd84170efa3f3404b461d8d361a7408645d190ee174464585d3193917461f783ed1cbd16ce36b8e6a8997132c1dd45b1810a4582230c4610b620f9c1f18cba8b633c1c1f78cb68af305e46c84509a3de0b0460c830112f24d920d4cf4f00b219641098a430351138e10292dc88fb138c23e450186863ca210cc24719e1084610c8211006d12fe612807488c3261465f43d580060c221e6c063010e116488643c1941a4c0205ec84707be0fb465b40498a7e196c02480bc87631a4437d88ec82cf150420483b10e52059c34d850886b71f34318414d829a192492c4275a66209d42bc422980a2384c10e4019803208a43178003042e0f02114c019157a3bb426080150cca3d5200cc4f7156a00644f082291dda31144cc86b909ea207c5588a9d02260f046e68cbd042e31ec55b8ee30b66159219ac4f51561006627b8229200e1bc400c83c10822094c8f380a12246359465883d5104508a61ad83cd0dde13e44cc8ab1045227840898dcd066a3b8c00184bf205e0f02114c3cd262608a41a683c0879b2ad427a8003079a043c8f990ad06863b821e6c6d100062a741ad8c451b9a0f3477183b5172e492c1e043cd95621be4559852f156e12fc8308a670caa3eca1e0ca9d07822aea00ccab500322aea1e0c2b314ce0a7c76a435b8b8e16fc36686d1116613d4558804b13320d6c6e6892f0226278410d91f3042e40ec053811c86b7446481e82cf056908a60018a9c80332abc24f84871dd100567a785af1dda3bbc1ad8ee508c2174400c8a0d045232c400a83e71daa09fc33c866d079a18721adcf4f0fea4b740ff80590b3e3bb444583c11e9e4b7432c859f0b620d6a1e6c7fb101d00567a787f525ba07fc02c86590b3e3bb444580151dca0f0485d835b0b3e396a1e0c387226600da00aceef1e9e) (q (ReplayFast.packedGroup 6 0x10f461a4155808635c40c98ec9031a3a1c0d38175000e055421c925d0efa15a401780e103ba1d7c8b88439272a09ac13a8f231e3a117c84b4155808635c40c98ec9031a3a1c0d38175000e15a40178f3101d207743ae912d02aa448c660898b230505563be80431ae2064c764818d1d0e069c0038569005e05d479880e903ba1d7489691831e6203e61f78f3509a643b2021c00702ea15a40218f2b2246330407c8ec902aa3a1c04581eb1e6205c44c58385233e31ea0b8c0d9005e40540b887171e661d7c7b841eb8086076e795800709a630d421b86590769055607c8091000e151c64140f9a246330401d80431e56015c0ba8007005e061c74381551c66481c2c780f9034a06dc20891f482ab163c07a81ad005e48947988cc10076036438e9243012e3cbc208838723e902760d6802f21e247343e090e902aa09e416a830b06823ca2021c04301b20272021c00703d638cc8918043072e05d42b4802f19820e6c798858f1d92076c48241eb80860e5c00381750ad200bc2708f33102633041cd8f310b1e3b240d581dd03b71d743ad912d0e3e405404b8801082249720dbd01501b20e0a0b8c0e9005e00ec80a87130e2e1c7c3af8097248637a42088726826f20446f0412d998200bc90240778822106c3988d70800f00bc0038f2b224633040b88ec900ee3cc496587110f5e43c48378f2d09ca38cc6f081371d0d01de09681711d92001c7959123198200fc6df8f2d00ee1c443d7825d20a6117a03bc02f00ed04b6891812c82e3448c096802f036e000c0b88986836f448c66080071e5600bc0ba81eb1e6206dc1cd8d70836f06dc0ba804f031a3a1c04181a7157601f4074802f1982017401f92cb03b61c4438b834d0ebe077424087c104f20a741588f2283d7448c66080e1054e3a1c0f5838b0e221e94824849f093a3e3479984671e5e3cb420892b48717001c7959123198200fc017812d00e907ae0038f2b2246330401f8175005e07aa153c0071e56448c660803f02ea00bc0c681eb9ae207ac04b8721225a04b480a41eb8822105c7a4913d21f63cba096c0071e5606dc4008dbf1e61016e31784c11e69001e8918007005e127c1f88f30800f0a9c0f58f2d00b600bc66080071e6210e421284371ae23cbc04983e71e6a13ec02b86d10bad001e0f58f2d005e0f940038ec90e02210c7994007805e07ac796889120e203941f28453054e015c02d8007025a1ee40c9871b202a35c2003c41103d63cb402b805b005e4b8c1e58f2f000e433c03a8d710e2604dc38f8e87012e37840ba90571c650a9e02d87f703d63cb427d802f0d72448c88c8cc10b7a3cd41f3899883d7015c02d918f03d6079407f82a706c716744bf42a7870a350a0f2d29f00ae07948c741eb80b6015c1c283b7231e15349b5805b00ae463c1c2919e83cb0e1481e4137830e0e62038d06f0086106c285405b80b63cc409b841100e104de02d8f3109a63cac0db84bd005e27048918cc1007e4b2c388871321e21eac88583a51e5a004c26e84e51e66155c09b8e32836f0fac04ed123198101c62698f2b083635c4094873080b700bc02d84d3013a48d48aa8f331c3a448c4008070813b016c9454093a36e405202dc411097a00bc89184d319823cac01f805b1b7e3cb4400910b0f5a1c6c03bd01500ea35c40718f511e45016e795912319823b2402d8dbf1001016e070803f005e01d4388871321e21eac88583a51e5a004c27288331c6500be0178ec900b63cc42c7816b005e3b2402d8f310b1e01dc6b8804b198200ec06c8175093a127c227846708ca10447968f2f012e0df438e87a507f501de03b8093013a06dc0e8c07d198106de02d8f31012610f40178ec900ee064c6ee8197028a38cc0d7905e8127024c02d849f1e61024e0178ec900b6163c798407780b63cc40178ec9237e00bc1de8ec880b7024c5fc805b00ee00bc76481b70b1207aa0dbc05b00ee024c0178ec9036e06d40f28e3303e205148e887a71bb9016e03b802f1d9207440f2805b03d1079604991bd005e3b240da8e33012633040a285911bba3dac81790be80b707442b4807700b63cb4229809308f200bc76481e5054e33044c580e506c602a4051841100a61234795880f0fa50d8e04981d10de6384a153c047184e43ca0e8c02f1d92136c03bc05b1e5a024c0178ec90326065c6ee81d11982051471981b500ee07bc1478f2b06f200f43b6428fa38206be1b18f2880ef024c0178ec9032e1644373807723823caa03bc093005e3b240c48e87032637740e88cc10b023ccc0d78569028a38cc0da803d00b611e44c580f101063cb41bc80e508a601dc8cb889d0d0a1c6c13c841318921f5c65c8f2f092611c43358f3683a346f4049405b812646f402d416b800607c202dc093005e3b240e88ddd1ed642fc3318193198205ac23c828f08660ef402d428fa17e064c7b591e5223620f20e8c1d1198105ae049802f1d9205ac6ee81d1828a1fa20b5c385217e134c10b8d2481270a3c04940f987120e2c7c7409382d63cac85b847901f238cc04981a589ca262a049c09302ea35c40b58f2b216e3304791805903a23cbc047838720221c4c38f8bcf034a3c720e8c02f1d9203e471981b51ae205ac79590b71982105422881d081f3024c0ba8d7102d63cac85b8cc100763c8c06f81451bba015c07c8f351116) (ReplayFast.packedGroup 6 0x19e8388717000e019c6ee4025800e37740128e3324ae41c438b90b700ce3302012c02501fe004c797809108b606ac043802f216e330402e80e102f23a1c0dd817b1e6a139408e8f2d09fa0df462e817301161a741e6856922120f4c2e7862d0da220ea045c08b04f2035c2358f3705061654794411d89ca3cb485b81791d0e072408e80131e5e42dc66080e100ba03fc048845b0356021c017869d22ea15a43e190810822127a08ec1030376022c003827901ae11ac79b827f05063c8c7948f1d063649a482e811c82f70f9c2728f2c82f333040038ddd00263cbc048850508f500960bc8e87011605ec0dd877d00263cbc04880071bba00bc02e803d01c201d438887af004a09e406b846725c63cb20bdc0071bba00bc71990b7198200f407080750e2243c492b41798122004c79780071bba1414472877c81ff001c6ee817502fe4d5c6b840919e66137404880ff017e01b44c540ff9e66036e234896a8123024479940bf800e37740bf80f0812f036c0708bf91ae1024626e8f2d00263cbc0038ddd09c24b8c07f8e32809f11cc4b540138026013c2f14013812e35c40488ec9000e37740bf80f100263cac022802f26b210440258cc1100206da027c0911d9206ac04b8d71000e37740bf80f108ca036c01784e502aa38cc39f86b50e3e15a40278496812f025c2158f3100263cac01780bf0e224b2c5fc4097a6b23cc40488ec900263cac0038ddd012e13742708f2d1c66114c1ee825d01ff41cc92b409781223b249ac8f3101d2004c795802f1e6606ac2b6809703ba05d40238cc1259602fc3884097817e1d62048c0911ae2025c232842b01fd025e04b8f30825b3ca479a8f31005e0a6479b8677134d025e0098f2b005e02fc38892cb012e330205fc0131e561ebc878906f1e5a13740aa8f32812f01b4048c04b012202040098f2b000e37740178cc101b2025c0bd8e87017e11b41c684dd09ca13147998e3304f2055407781b120e21ecc38b846323023cdc1bf8f34817f33040098f2b000e37740178f2d100212fc38887af21e2097405f845f23ba15ca04bccc101b2001c6ee80131e56011401780f108ca163c04b8801036e104424d409781e2001c6ee80131e56011492e84dd08223ccc04b881102a9004e09680131ae105c68db8074822f3d9c74340f19e6205e466080f11e46045c79a83ef0521045e0788f2302f2330408b8059000e37740c980ef1c6600bc2e481a5107e094c12b869881e305e40038ddd032603bc71981a502f2069c1298cc1022e001c6ee819301e23a1c7988041005e06dc20884151e5e0e1c3108f3302e23b243b88f28834f33040038ddd032603bc719802f034a20fa0c9cf3101be001c6ee8041005e05e466081931e5e331c92141938026045a0bcd0b7022f3cc4795887b0e421ce4884802f000e37740208117000e37740778e3309ca41bc7964155800e377401784e526ba38ca096c43118ae023c1c3813b24f1004e0038ddd005e004c09684dd09ca3ccc71981b123ba41c438b90150ef9004e0c9877d01be05547968453000e37740208387005e01d4388871b0f5e1f5c1e5801302f238cc2708f3302e2069c7644171800e37740bf856d02e1069e1c38f2d02aa037c01780071bba010403a871b0fae114c38887af0796004c0bc8e3309c23ccc04781a708e204cc79441a79e5a114c0318f371e5200bc0038ddd0082037c03a871b0fae44b48ef8f23115a155c4434179805e22448388453011e1cdc6f082af1d923a1c7948f33079e1884721828b08223cdc8dc8f2282ab11e485b898a825b13747998155216e04b20aac46d02aa412c27e817903270a5c7984179800e3774017845509ca38cc2da848b0ada120c09b8ec91ae2062462b415588da104421284311e6235c406f8455026e38cc85b81a4826f02040038ddd005e03bc0d887b323ba09e439f84c50e3e21bc764412d998213740038ddd007a00bc743812d082210942188f31034a35c406f8e3302f604dc04b412d870e412c23f8059076d03fe2c7849a80ef001c6ee80ef02fe01040178c3924ad013e0038ddd082210ac4378d708087141449f403f882210541db80531ae100ee965918b10b9001e0218007007e01dc01d8f2b00ae134c1c281e5231e4afc07f85450cbe0d8c64b403b800e448c66080771ae200ec06c802f009e3cc42c7857d1d923ccc0968f2f08b60dec20b81551d0e064c0bc87c483273cbc02183f909fa1d440de8f2882f344b41e4415582f2187a096c03f2246330400180f907da3cd437b82bb0572140207cc02f1331013e01f91231982013c22a85e280ef001c02187310a8a38a4331803f22463304017911b04d605547098f231e3a30d47998591267e3cc422a8ec9009e202407c8f2a807f001c8918cc10ad23cb401f8f311316114c072804f1e56134c03b8411091a04b43e941558aee15fc7094077809e3cac0728043000e15a40178c57257e35c41c390151e5e1c6c20a93ca807f076c003858f1d9215f48918cc101c2117c796802f07c200fc7df8074809f010c0038569005e01dc965918b1095010e0038569005e05d40218d71009e064c0c68ec91d0e069c0aa8f2b03d63cc407481dd0eba44b496581d083d7055479580431ae2064c764818d1d0e069c00381750ad200bc8918cc1007e03840ee875d225a01d440084670932))))) (q (q (q (ReplayFast.packedGroup 6 0x16c05280b118a20c8405f9247013e32f40808ecf1cc248b4069807b018a18b41ed90d700e6005455489ed039e269203dc62f0982413c03d80171301031615d8c70817f016c0ff8055057605f461b80cf00b6015431684d31be502c602d80b101f602fa058c05b03fe015405880a500b607fc02a9123015e0aec0be873b0b9e1afc33782fb07fa2f341778109147a16742f884c1209e1dfc7e28f7b19d636447298fad1f6a10ec758827f01c602041bc81ad19c9029602d811f017e0292058c2bb02fa02c205fc17d12824d92059c2bb1fd21cea058d2cf1a81029602d81ff02fa01545af811f02ea448c15d800324660c84052862f098208748278ceb1b22005c12982a0814b000c15d80a5057a05f42d18659019e18b46308ca4814b0aec067862d1f42280c2b0405b80aa448c05782bb000636ac9c2832517e6030c3a380fd02ea04a4052805b06422da414c92dd0c5e130400b8ceb1b22096c150405b815e05f418582d5128218bc26091c51ec23dec6c890a900b50296057821710da0292057c2bb02fa000c159820704ce0c7c34186308147081c8be82b1234e377a03bc33100ed027635d82b9249d025e30584470ff9024e333860f1c6d02460c48a3281173c2c78183e1197d0226242839f084501f60a18c9480f73ac42bc8eec80ef14e432b882480eb09246ef40738baa01ca036c5a523ed019e56b814d0bc1018e93692d880bb39bc7aa882f0cca1e3c3a240538d36170c26a404f8946143a022c11313d5010e1178630807b099c318403b99ee0d9477c402f829a40fa012c0c5037e187401b40139322265c6e189a6800f012c660803b004a3b240038f2b01f20fac79884672329001e0038ddd0096330402e803b004a3b240098f2f005e00f40838f3708ba010c79880e509ba13947998e3302aa03bc0d8873f0e8239142d8871f04f209fc7948f1d1e460d7c155825304d2387c6b840438076119c24c803b08ce00947648437047d00f60258cc10076004c79780071bba00f47988467008a38cc0298d7101b2013c92e8f330822116c0d88155026e1cfc743874b0085014e21c925c808b00ec8238f291e6a222c3ba803f8b4a396a01ec03b0fd200bc0258cc11e6a0fbc0038ddd007a039403a871121e211e401d80251d9247746f081b11d0e3ccc239812d098900ee0258045004a3b2401d81b5198200fc400912700a610d421b81ae80a700947648f13008900fe0038ddd007a00fc0ba80131e5e3cb41be80251d9200bc04980b31ae2434c0c48116808b011401f80251d9205d40788d71032e06244c5870500f9011601f817501e235c4798803b00a60394022405380263cbc79692e30f721c6c01f817501e235c401d80071bba00bc8c2804580f6330201fc03b007e009476481b5000e47aa01fc0251d9200ec0da81e9000e4bda01dc04b1c663cb40098f2f000e37740178cc1007a00ec01f92e28077001c6ee803b1c6603bc0098f2f1e5a0df422c802f1316036c79982af187a1cfa01fc7b50f7241c438d80af23b900ee719803b1e6210440128f131d9100ee20880131e5e00947648415082635c4795805318ae49e41e38175032e3a1c01d80e50ef900ee0d680071bba03bc79680251d92004c797803b0e7e1d043a583cd02ae09e42828f33037232e423b8f3704fe0a0c79182691e3900ee23c80071bba03bc0098f2f1e5a116403180251d92021c01782af1e6606e485b8cc1131600f403a828f013a1c42012c02f012206ac0128f31017e03a42b68d7100763cac022841118ae05d40ee875d012e02440128f310ada03a405f8d7100763cac022841118ae05d402980a7011207240098f2f000e37741c2803f077212f42a5819d00ce38cc08c803d17f1019e0818210808b009405f8d71008a01745fc404581220094798856d01d2004c797845b0356021c0038ddd005e01148869175220a445c0ba81771d0e025c012803b1e563cc407480131e5e024422d81ab010e001c6ee802f070a019c0368e3280cf009405f8d7100763cac02980a304a602240818c5d0b1600dc5d8830b063607cc11e8f1c808b009405f8d7100763cac0298089008a38cc03b809701163cdc13f80671e45025e01280bf1ae23cb404b91bd1315025e0098f2f06fa44240128fd71e61022e1c291af0d7a17bc275872280ef009405f8d7100763cac02980911e6215b407481ab00263cbc017875d0fa607740ef905902ea0a74051826f1e45011613c802501223cc42b680e9035600bc0228f2300ee1d043ae90dd03bd01de00392571bb9019e13c8025017e35c401d8f2b00a60a0c7948f1d24d609a4220843f06c101160038ddd01220094798856d01d2004c797845b008a12443e9874124ad01160038ddd01de02440128f310ada03a40d5802f053a077c3ae8741055d00ee01280bf1ae20244798856d00263cbc017803b17f100960128f2b0122004c79780071bba01146b8841710de1c8438f874100ee05547964045804a0114796808b237a2002022c04500263cbc048845b0356021c27281551c6641c402f80670e5d022e02280910356004c7978097276a0f3203bc04500263cbc048845b0356021c031809722e901b607787b280cf03845fc40458162001c6ee80251e5601140098f2f005e019c719804b19821394796880102e1019e0038ddd24ae019c660807700d9) (ReplayFast.packedGroup 6 0xc8a079c1bd0631038e2a2835880bb194413040358b4a00d200cc9a7003213dc02e405b80ba269a00cc01909ee2bd200cc0e300322b544d380031556016c54391b50ad223344648a0d01c220bc3c7914d15be31dc844814b1532452419388a301e61e2c14181d7039a2e2a00cc0e300062aac4d3801925fe2a1a071c0e3150e000c55580f18032269a071c0f101c613cc56a830315ea283407c852903322b7a07cc0e1105e000c5558a75119e089c4bc8aec81e3000c55580e314ea0cb42798ad51592125429a830306da2bd2071c21706062bd450684f315aa2bb407188e11591038e1818af50142151c0018aab119e3de4168821523ce07242c98d3910e20fcc54c405d95ea27bc35580f115aa044c29b897701c639bc56f882f0fb64c241cb805d15da14f41d18a7508fa2b22078caf501f22bb400482b901e2048c09588cf09561b048b140f995ea03e4058915281f3085c53a821304361a8c4f788cf106201dc564865f075a04fc06240f18d5627bc5768009141a4bdc55581cf065e37c2071c6ab13de044c29b89771cde2b7c41787db26120e5c02e8aed0012283497b8513155501764f78537042e12d458284ed1142125200cc01903b22b9c078805b8032076457381cf13de0d3435982d509ee072457a830901e6154402d804b19be23540a482550d9231dc56f405b919e0d0c06582bf021e1b2456f401980b62b9c00c80e315aa2a6402e8327029e154c56f405b80b603c62798ad480b7016c56f834d05aa13dc57a8309229a043c89c854281c715a400c8ad500ba15442a98adf0d5227bc1a9879f106239bc27a8af480bb1acc6e086dd1ee9016e16a88cf18ee0d3c2ae814b00b6141c27b8a9915ea09c4004840d207a2bb200cc6b30d4e12f446688c915ce05340ec8f750aa2154c56f84b30032016c4f781130aca0cbc1a9930921561e743d084190ea61fe40c08ac880b7150442d91790de22a6200cc6b31eea155c2aa87d90fc61f6c81287a30fe631e41aa92510aea09fc45b400b80160cd44cc80e301e229ec3598003153a2adc55d864d00ba006425e805b156a05340ec91ab1eea0c9c2a88553151a216c55940f18572002c00c80e3156e2aec88e8ab911663c04092811f15fe043c7b78ab11332000c54e84f709662ad455981d90df102ce15c82f905f607f40598bb481c7085c533800b09ea13dc0a68abb00062a746e1805d80161a9c19a405b89ee002a00cc01900b62adc3268aba80b7085c5338651157500664f0805b00322ac427a800a80b7000c4248a9c8033000c54e89e102721e741a9400b957a016c005805d0cba016c55b8abd0d56000c54e8019155e28340708027105e20b43c7902502da0ec4546405d957a000c54e805b156e006455786530d5a2ae42d28a67065a002c15c83c10d7e14d429586a1156212b4559405b957a1aac0018a9d042e167c533832d01c618245068a7b09de016c02e8865122e199472d405d80062a7455e821714ce0cb402e8a8c81c72af410b8a670d56000c54e80d7157500660018abd01e2278400c80e322a620d4384883114ce2a743518abb00b61a043288d29012619942968ab922422aca071c01914ce03c454e8abd0d4622cc5068111156e12d455d84ef075a02bc1e88dc280332a7407889e1065e006455a821701c62ada078c019156a2af454e80f1042e2adc0888a0d01c220bc41687ff204a2aec071864d064e16dc0b68a8c81e32a74533832d00322ad455e86a311662aec02d80e30ca2024c55b8ab901e204840578ab1207e14a455940f1953a454c41c87a3268100662b48ab5157a2a744cc81d901e227840f8832f00320c2450688a281e32af454e8ab503b239bc8648837151a1fe4804836b1565038e0018abd0b5e130455d864d23b213cc55885290a6e2acc4f080e302ce2a32071ca9d22a620e43d1829b00b645aa070ca0d22a500868e280212455036e1778772809f1f6c3f3804e81b31664326866710a2214c42a87ff100e1c2430585dd07ba19fa06bc6c5105e20d43bb870904be0b6434040cf85e60fd41c040c5875a152480d89ae817f0c9c36f87970d1a3a248a4855903f6321a058c6091116283450181a9098102be204865b062e14fc890821b01da1cb42f287290a4102a61a582e9067502962c787ba811321dc0a28e1507d6380a03dce4719ba05146f54067802a18bc109821b02fa0aec16983d50b7e350200ac015057605f4033820f042a091c7cb8fdf01fa071401b4067802a05f403382d100aa1cb41098089014a0eac03d40a5802a019c2cf821300aa327c7a786bd0c5902260be8305233d01ee960809f2619019e0338015015e18bc26082d100aa08749b2825b1fbe17ac054407382520502033c067002a000c0be8a6714ca29d430d80730c5e29c41688055238a072c9b2800710363d82039ca750c36454c41a87090b3e196402a872d0426074c24a8a6907ee4bcc33289d9023e0ea2033ca7700062ab41968003173600540578abd0d1e01cc31784c115de31347bd83d500f62b5c1d08f8b00ce42245cb407b95ea05f4091812b025212b43b1830f13e201240448aca80e71a3c57a89a9065a000c5cd8073025227c40e783570f3a1ddc094821304ca05042c1407395ea005456b86a71b8614dc0a6908913e10056168801480b72aec8a78a9c802b448c15d800300aa)) (q (ReplayFast.packedGroup 6 0x7c2020c025061201040ab802509e60552020c041008e055c0128c4509e6017c55b84b1009a0024329837080bf13cc6b2815704a6127c774805f1dca01bc1ae8ee280bf017c891812680bf0e146f7404d956e00245ec4041804a055c279830903e205546e680471aca017c772804d1dce0df40208253093e3ba406f841501321c848848fd700963822026c02502ae13cc0aa81f10612011c02f8ee51aca12f403c804d006636bc3db8ee300e23ba2026c02502ae13cc03c815503e20c24023805f1dca359425584bd009a13547718071084e3ba2026d22f23d2250c821804d01aa034c10c8e09012901e61848fd9245e273a02fc15709e607c4012825309ca137402f808f2096450c0f1811b1fb1017e91a8ee71c463bac0d88dcd00be359402080791dd2037c78b841504f20264390874123ba292c873407991d237347748eeb1aca39f403c8ee6808f055c3988025061213cc0ab8025008e07c462b815502e247cc04a4171824e48d40ca416f893e198c22541578006055a0b4c42d0f51055e2a584f509e61bd47bc4155825a0024463414f9ea63d0c1f68cc8828300dc1649342827f0d2c009413d85e2002a09bcff7201a0fac68c4123811e0ffa012c65d0d8212ac15c82151f1e078c2d6859f0b56048c27992f7027e04dc09e84c3004a071c0a082ff029e19149a48e4e829f0a6489f81691911050693e82810c89048e2558f8f042a1974091413f89563e3c2d5859f0572078c10a865d0d824bdc09f813d12fa0f6c1b980d3269249f472782fe827f12ac7c782150cba00d209bd163067238ea091c123006904b611981e0825712dc16285fb089904864458fa0823b17249274109886e127a083c05b26fe1d9a067c1f1019e002a078c0fd030e491a06cc32723550316534829f153d02f605e80c4819f4dfc23040c5930626ac0ea89ac817b0ddc58c89f681573a2c178401b82c2006c187865b14b62dac3214091812206247c440538c2e03648ac401381e226a405e80c500b6041c4d0801300a6268c32680cf01561a9496288510cb621040b790690fd6165c34483970a46267c2a985f7213e0422078c0bd01e2016a05ec0c5020e268406780130a9a014c4d1805b0c9a21a40a685270252267c5ba82d3095a2e4427a8803135220d405e41178c2e002a084c9931ede2672083c4f3133a004c02d80cf00a6268c32d90231352185407885290332267a009c00300b6266c08380cf0156014c4d18109134214c42bd8013022e2fa4080899c822f02ac02989a30bd221440678869027616ac08a8993213e0a942a9840d133d045615c8f248027016c02989a301561a94434830313261acc10f8d2f002626944cf86b90b4a1452084c99b09ee041e02989a300b6193406780ab0d4a26a430a9153105e20c43ff880b2586149429a899f133a12b45c88240819f014c4d1805b019e1efc4ce80ab0203112400540f180a6268c32680ab0c2a4762067c9810156014c4d1800b019e1864355805b0c9a483427989a0819f26a400189971302014c4d1805b0c9a002c352892d09f22682055c0ab018b002c02989a30c2e016a055c0531346002c0018997064e26541978981015613d44ce83a105760cb44c886dd0db616e440287e1018a3c0437d40c580a6268c1d08f5c8157000c4cb8327132a0cb44c8832f1302002c36d8053134626a430c83b322a6267c41787ff0fb6157c4ce854b24c212ac5c8405380a6000c4cb832d0155014e02984f300062674067899b0a6a016c06289a90d4e085c3ab800b01624302067c053133a031406786a71ff6267c294880b105e39bc4d440cf8202016a062c4f700a7014c07880cf020e2604062805b1342002c3118609133a1a9c0a68101091215c44d240c5865e0312083c05b0202014c06780f100161b44304814d133a167c32c810713360e74688899f078a0d6c3ef410780a6033c368920a819f016c078899d00a6033c32f81070202085c4c88f4f23f20e5c4cb86b9065a36044cf836b0a75041e02d81011302016c078899d0d4e26840838997125a002a083cf5700a5033e7a783970cb2167c0838981133603c44ce86a7019e02aa083c659133603c44ce800b134221a47d78e95133e150408385512186146c447821b0b45041e4d080f1133a016c4cd800b1d2a267c2a0857b1f5e1a9c0a680530ade04544d2859d2326223c4cb90a3064e2652080c651015503c627a8052818b000c4cb40bda132454c3578a0d1325014e4d48e6f105e13ec4d089a90d4621a410b82130436264480d80531302329c05e899b00e70eb403982d680a72fa42a581290596014c44c83d4817b26444348ca713360aa406240ab842e2642045c0bd0115016e0018aab003203c454340198006016c57a84f500b62bd418190ad1556016c57a86bb06060ae400c8ae7119e040436c8abb134e0764055810394720a52055d1230c521f1c0558195014a2552080c10f15aa2aac02d8af50d760c0c00c8ae7119e1b8c3688abb0096269c0ec86f915be12cc831810101fa0a32080c2b9112e45e48e984e109ba0e4c34f84df18c6360c0f6819480b7016c0018aaa80b71b0c00c8ae7069a1bd40788a870572038441b87f900b6269c0ec90c91532402456f84b3112e344431a90a280b71b0c02d409183660242038c3dd00e103fe1c484ca80bb0cb402e40f98b52) (q (ReplayFast.packedGroup 6 0x644373863f0c7a1fc43688e5b118a199c02d40278c7e18e401a863d001a018c027819103123e34373919b004e15b436a8fc2804f009c051815f1c9e3bea027c00d0d7200d4031863f0c7a02046628dad0ada35bc0d9897303ee0c72013c6d10ecd0036027863d009e00d404180810c7218fc0068d591d8e01d47c68ec123363a9433d8070801b013c01a87f1004e003403cc2870555003603c8f8d001a02ec05c8083010235246ae8d5b1a9a1cf42e9822480f33e3404180810dae353a013c04f0c7e18e401a8083004e3b1403a807123363a8c33c8ec301061b5c7564075806a018a013c04f0c7e00d4031802700e3028c2a09178804f15b42438071004e24642a985f9123901c646f85f90aa6239a013c081010a009a027c071010a020c74e8f27006a3e341598e97009e3a3a038c083010a3a64793803508e23e3474b807f01060214031856d1cf604cc749406381060204042891f152623ac8a487930ef201744b7403580e200d40318bbd0102021c0428d7d1b26365a038c075006a018c040808701aa2ef46448d9680c701e403a8063012a035406983470132100c0384095812a00d47938075013645b48b2409b806a026a04ac6b900ea018c04a8e4f0132486c0fb90e2813300d404180811aa1025631e803500fe09ec04a854d01ee026463181a0813303dc13d803500fe06cc0ad81f900aa00da04ac07900ea018c207807100ea00d404180811aa20b8c6a7407980c600d4041808100f206fc0dc81c3177a0a240cd819f1a8e34ec8258d532246109c62d87371aad01e60318075006a11bc35c8bbd068a486c25480310d42159c040808701aa11dc23985a500f2231203ac03501060204042809900ea1cac01a8081010a025418d86d51aed02561218161006a01d432d8095080e04d204ac0950a9a10940b740958cb601fc4b48e3c80eb025403a8063006a36dc03282471e4e03cc050840f03ea1aec91d40a19e020af204dc081010a35e204cc2471a95025601a8081010e02141238d7c80f31c941188d7480eb00d40408085048e0b446bb40638a5e150401a8083010202140318d4b24aa3542031c0630a2e00d42a08f79010e020436a8d8c80c7150401a807f21ca103438382d1027500d601a80a104a602b405a80b70172020c043808500c601d403c8095123e24f44ad8a930c9e14ac8a480bf0f2a1a1c6ea40958106021c0408085012a1f2404c4079806a3e7203ac083010e25bc4b180a30a1a154c3f58857213e24241608f9680c700d4031854100ea026c4908083010a14bc48a91490f2a1fe427a807922f1026e0508083010a026c1358e9681371224243892480eb3e348e9406f9e02047c1464063806a026c050893d12de193c297854100c6247c03f8083010a2a4c19391490f2e21648ac88c5081a1694037823b12ce15448d0909f120501be32e8083010a09141258c411d264a4436f847f0299018e48f807f0106021c62185210a3e12ec25684b90aa205340a0868d152500d603786e100c601d40af8163013600d43208647048a05441e1407992ae154477f888480eb018c0c4818d0142094c0ba8083010e0204042807502e601e404a87c90146026620f8919121a026449c40a38106021c0428921122a258c04cd0952291025604180852252025448e9149122102563f28083010e143203cc0ad000202d405b80b90106021c48f893d12de256c549864f0a5602fc3538c47187e046461d407580c601bc370809b02c200d40ac406380de071c04d80630a320f0c365906280c7028403181c700e305cc82586b91cd213c420780d303ed018e04d807f02ba0584031921726c236da037c1911ef1013e33d805a80730f84005403391ae1acc8a3402780ba3fac1ab4019805600cc27385da802300645798f0100aa1aec18185091eee0ae40138011041e1cec17e82f901f600dc90488f521f21dcc37086e300721bbc0278325031a028c13b404f894a09ac18d819f1e96012c4aa8c6717a900e600c8af30022009435d82b9041e3c04181873b17760bf2008c02700322bcc7808055043a080c03a84a70ee61b84008402780322bcc1818f77020500660138a7300de038441c87a3065a0d4414f8018804f283402780390d561b144169025004e05b481a864d183d009e50680390d561b14416902502da009a01cc039009e085c0378a0d00e1013e3318f77048e33646ef878b0cca153c322403980722f6c1b480e115ba2b4c4178529009d00e610b8aeb05722834070882f06d208547bb802500f2304478f8c170a8e083c3b5830f007101e66958ad280e3297c60d8b41065e47643278c3280df1424554405f8c32194c1cf9153105e1ffc11b404da032206c16e404785763142014c2bb0df5008e00180290caa008c0238a0d01c220bc3ff854b025216e41cb8220808f008c01482530d860c245f440238046011c4ef80470caa27a434a89dc8047008c0048a0d0d5600a432a8e190b2e40d2011c02904a616bc361802317d2003c1849029074e0ebc2ed91068053000c02f8047009a0cb44ef86c300be013419686f5141a16bc3958028809b2834026405f800616bc02d86150222017c196802880bf1854026c14d0caa4762023c17504a616bc19886550012283498086ad102a454c2998655105e1ffc2db8597029a12845728da30c650106020815709e6) (ReplayFast.packedGroup 6 0xb541ec807f0022174404280150102020c66540858c22016a041c001026e321468d81b101de0a1489580e901d632fc8ef8cdc810300041f783eb01ca04dc7a38ff90112380c0d88285271501fe0a7847508e611b416a83d900221744040807f1fe6174c7fa40819a2e174c68a407f86160fb409b900f201601fc7b9831b1d8603d4480874d110101fe142918680bb000c03c85f500ba0f6a03cc6c10572139426c82ff00ea0f6c06a810a80eb0ae427293910be64d4a038cae90b3a0872037c5ef27210196054801280c7367c02ec2b90199006e02e80630d82367c00d800326d204ac15c822b0be617ec01b937120564e4a031c6c11b3e006c001936902560ae46b484eb1c36000c065405d8096017200dc2b91f76006c17c405d904e017431483db0192040a02ec827057241b42f684eb1ad101469a58af2809f010c1a1403595820e8c56640339e7629b2013c2e5020a47c200dc4eb0bf5003613684a680030004006882f00a1003600d8083010a1e3c006914911550036013801b069a00340148032801b003402740338002009c10b80091181003600680278eee006c040808500b60174452400d801a009c107803523e600940194035857601fc09481c507f90036455878f001900ce00d834d16ca0002006c00d0035009e000801b00c600cc4169025006a1e3c04180850d5645244878247004e255a031c82d204a00cc01a87e70106021c67980631176006c1a680010d8601fc107821520c2259c1ca86f480c71e3c00d8001010602143559149121a091c0138946806b1f9c03f8083010e00d42cf88b919e6018c46f88e70a7e189c0a9829324b2059c05786b080c71ddc00d8081010a01c201ac8b9006a1ddc00d8081010a01c404380830fce33cc3c7801b010a237c473914911b6059c479888d0c9a04e201ac7770036020404288ef00ba25d2019c82d204a00d4032806f0eee018c477808701061f9c679877700c6239c208878f003602148a488db0066223409c864f11e500ce03f803280df021c04187e700ca33cc3c7801b000201fc0418085042e08544af8b23229219944899217048e0aec5ff40658eee253c031821711c5018e00d8081010a0cb413140358f9600d445c4051a1321aac000404f81c2000201ac0870102194c7ed403384460c1481e40278dd64564332934d1189006e00188ae8003000c45780010036073c433401b80020cbc46980830102009c6d08183117e14dc00d40278eaa1e841a980018002222200dc4f911710036041808522910006469800309ee009c0008081010a0aec00686bb1e020c0c09280b3067e006c19280c31aed006e35d83031e0204940598083010e0c6c0318eaa801b000415d800d05a613d43678001001a00cc0ae8027006a07bc15d82d302c201fc00d804f0322014418780650cd2029a032c2bb049e413c904865914323d3a027c087010202146be831b1b2d006e15d82d302c201fc47a903d003607e43db904b0b0a012c055800a8037058415d88f5207a0144827827d00360af4207400d800200cc0ae82bb004e0034092923301861ae402788bf03b2219a027c07f010e02040428d611ad6093c18d88f5245100ce00082bb001a00d40418087010216ec91683251d9e093c019811f024a219c0278e831a8e048c053404f83b222fa019ce6500ca1b943718051120d009e000807f00de140a006c001001a009c281891c804f003447b891f0106021c28685531fa1003648f8001010e0c0c006891d23e63dbc08786e9123500361608083010e02048288165067e0cf47558d4f081632e2000c001060600040068083010e02046c6804f1d5500060068035010e02141a180270002236c7b18915053e01e47bf4001806a003401383430106021c040808522921e4c3cb8eb31ec6365c62a877910b206340c48df51de6000484f807500650006041808522921e543f580870aa20004481850d21ca23fa000c551010602148a4879710b21e543f587930ef21e443c38175010e1acc63c8665000223ac28690e511cd000615b8327015a0004040808500ba02540a6856b097a1d0a04ac6df0c961954106864912e9009e041808711ba242c48f88f7065245143ca87970fd62164286909f123a1544872400d806a020c0068551004e025446e890b11ee0ca48a29169213d0256013800d0aa200d40418081010a00cc4559149228e1e4c359877900eb017448440338106021401988da804f009c00681c700c71aec03f808301023c0408f83030572353c47a903d209d009e00681c70106021401383031d21009e041808506863a4a006c08500c6009c00680811afe063478083431ec9018e01a8083010a018c47588dd11b645243c7879d1dbe21aa031c081010a018c549890b0aa6244448a805d0ef61f3c43a84091219018e01a80630aa6020c0428329062a1e4c3e68075123a24842048875123101d6041808506520c543c98779010201c602e805a809f06347804027801a00d431e87f10c7e009c02780711cb623148a18f4c80e318e40c889f4809f009c0068c8f0102366a013c035001a009c06e81f70c7e18f402785f9243635ca027c1f70c7e44f435c831c804f013c0138035001a0acc01a8063191e01c42b6807503ee020435c8d6712e6082a03ac08102be06cc051867b1ac501c60408d98809f009c31c8035001a)))) (q (q (ReplayFast.packedGroup 6 0x13c2a6803500c60164352834d0cb6408c81d803300560cb427a802e805701640279023009a199401a834d00660b542d78b450cce2d0c35b85a526961dbc11c8205214e4f5458486d30055013601a805914da31e44288065044d00d602d800b00a600d4326804f04a61acc16a834d009900d602c84f50a4a00d402c814d0dde4154560403580b200d429a84f5159900d61a6805b0ca6104402782530d660b540ab8035012e01360268029152101363528327101620a43c29129009901a638584f91599019627a814c80c719543268b4480c31844005405995c2003c53f86af00062a8c02d8061042e29b402c80d680c3016c56d800300c200cc79d8ae1001e185435586c5105e20b43c790250f062a8c53f8c7922b21994026806480c32b8456d861515c22b6c355864d1a5a1b14332882f10721ffc3d180610126018c8b5806595224b6456e40638cba013c0078ae10d5604440018bb7178616949a6876f040a412c30382a311962a82030c00315462b8435586c510721e8c9a08a6c80bb454c417878f2172017499540518cca199c028405d8cca01b202cc61b0015013e02c8ae109ea000c005804f13ce2b6c5518acd09a2004c0e783a102263d641a9403380662b7a027c21700b2013c00fc003001e2b8402d8a7f154600cc12886b3122e2b7433286230d6e007a02cc059001e002202cc05b0d56002c00780030c3601645b88b55042e035c57e40598016186c00186ab0002085c55180d714d9013e0278adb00b20174570405980b2013c3a7800901c228344f3832f0662016436d8301162e20b4812831080bb0174551832f13cd017602c804f060e1d3a02cc9e706562a42027c9e7042e0cc453640119b6e091c027895280030b540048aa70002004402d86791ea9004616a8011065e0d446f3879e802300244f5400180b20b5400486af0d461b1485c870f105e20b441c88310cca1e0c3d1800106a22254512832f25b2297a000c9eb04fe15442318665065e0d4c0d580e7000219b433a84e9004a2b1473b8ada80031e643f780110002018416d405998be016a01bc205269500b60be82bb23e6169c3e88055001a3622015c00f057647cc9b291190d22205402a80d50ce22e5417040258a5a202a011c04b09bd006e009801b0015008679f82ad0bb1007e2ce84e30bfd006e0b4834b08c20fbc1f1807d18f9000600088fc80230004399400f8016001601082d10096003c010800500220ae4001801b003e30d41789135042e167415984450eae00943738591004500962c48023a2b612ba00fc021060619643178011000a003c025801b0cb21b94370864b00420c0c360800305e203e42be858f103a08a4011808b0e9211ac260801f24c6096434d859705320a4c9ee849900d236ac07180250c4a234419b91d8803f0bac09f401b800a0084181800f0d82012c00882b90006006c10d82130c5a0bc42be8c3512fa17044a08f2522b64da400f82fe8037003c00280210606006c02580110c560bc42c78064804b004c0018b9b098237ac0a48cdc804718042fe82eb0b35003e0108303000a004415c84fb004a226400184fb001e07c402582d118d2127c178836f0b7e008a010c0050022000c0258955004202940ca4021804200dc01080050022012c27b802a804342b40168055000a0044025895505721b0402c8021093e079c25288f50275008636082b90041016608181e7093d00b6001937f005a00de02580050022255432c8c34805b0044002804b12aa42b42c6802b0d8e13e406d402b8c5e130400ccfad178a3ed2002c0050022000c01686bf003200ac17585c912f500ae2ce86bf05723aa485682b92396133c693919f0b924da40904019805a004402e8019060618ba00cc0590d7e0ae48e5811d0bbe0064703802b006d01760168011000a0ae435f91cb00ba0bac2d2926280bb31ec169402d80ba00b427a809c805b0ae402e800500c60bb4927802500b200b2031d0ad00ba001415c806b05ee018a035c01500ba18a485b800500220ae4001806b05d217d417a84df093a13cc3e3406b85721c54002805d05720bb4031d1cb18f5017600282b90b3e456a011c12d017a008c463401f92c208c2002c6c10572007c2e186a1003e000c002936910410016002801f0b860ae417f9275018e25c200fc059003e00b607f922a803f0ae4012924e800b016415c801f0efe007c0028011004a0164181821d0c5e03e2015c059000600b487f821d0cc6300200fc5c300221724931822d0bfa172c00f808d011e0324707401f8b8625c2002c2b90006007c35f8d6905f64da411586bf0572001401581030fed00ae2c38018803f0ae47dd82b910321b0417e401b941a1d82008c4e5003e004436082b9000600ac00d93692411006e008838500060ae4360801b003e139402e807507b500ae00d86c10572000c015805d81aa17d41ec937a80570e14899801d00560ae41ed859d0fee0094038401f8022006c1c286c10572000c00f85a904120f6c2fa84e505fd007e15c93908037006c2d6801f049e01aa00dc6c1003644cc676801d070a16942cf934906e5007e018801f02fa0e1415c83db058608ac25584eb1ad2308c1dd830300ce2fba00dc17d05724822008c01107220452008c04b00360c0c02e806700f2000c9b4805d0d0611d4239844f00360ba417380630606) (ReplayFast.packedGroup 6 0x86c7c9401f80021ae415d91cb09ee05f4001800f093e153421c87bb012a0b1c302400b803e00040058087010a340c36a883a80170004683800b0daa20ec68a401f80020e5c041808d0072400c2d986d5028e1cac7a58068803b0004009804b0576003c001832109ea00540068025002e007492680850106338a00ec00105761ae427a817d2396467c927401585760054037800d0006003c023803e802b000415d801f0d7243e40be801d05a231b400684f70096003c001832107b6367c4a491ff002a004a00ec001003e0b4400684f70576003c0018321096e04340b0801d08ce11d402180a0803b000400f86b900620aec87c817d003a26dc168800f000612dc27b83db1caa16740388253007a00b402280951b5501160008003001a13dc15d800f064212dc168810d02c207c4004804b209e127c208937f00da016c009811700820114568403d8006003c01e402d8002000c00684f70576003c19084b7021a0584050401f80020034001800f057605f48f986b909ee43e426c8e1b023e03f476780d322fa03741ed8e550141003600082bb0dae47cc02a86cd009a05f4001800f0096014400680530d4241b42d3802d003e027c61a804f81ba3b3a006c00100a2188c36b82bb23e61b3402786d10006003c023817d0fa21a8402e86e7001a1a446d582992722330a028c0010dae47cc368817d00a201645c2805d80aa063c842876480b3000415d86cd0d4216fc314405180a218a2029c69b099a28f2028c00105761b5c8f980550d9a1b442e385bf0dce1a842648a3c809f000400784f500490136269811c800300240004015869605a4210867d00b50006001800f0002005402e400180a6013c028800100b214d40264001856e0c9c18583430002004c1848c4f101646ac3c281c900961acc94d88d480a30c2c1a18051042e4a8a028c05f00b60c9c71a90a70472196c028400180b61934000821700c902860f8810680d332fc78180391e1501066ec8ddb0cf2372a00cc0c10641002627a80090002006408b805a8033000c00c800909ea003c001862f00be0acc1ea8f7a8033002427a804109e60062033ccb3011e3bc2031cee119be23540a490df1bd900ce761900d0a0a402a004c4f5001e0f5427a800909e63f240318b32801313d400780690cbe0eb4019806707aa448c004406780d200cc1d68c8d09ea019a019c5bf059e01a46e784f500aa085c1098071006501a627a80030252003c279849f00c60c240f880691dd102760dc807e8137342c2828d12801b28ec006402f80ee00ba04ccd190e6a32aa033c061098216740334097812e023c0498cbe812f32dc0458f0a812b0af424e406180c2016a005c3dd0015024e1f1800a811f0f94005408d87d6002a045c3ef001502261f3800a810f0fa4005408587be002a041c3ed00150206244800a80ff13f42b340058a3a001203ec165000901e62a0800480ef12cc002407591b206a2016c59d005901ce045800a80db0d2c65f85c51ad901ae2a9907a80030004577405180020142034c0010259019e0008af280cb00043474063800209ca02fc001173501760008a9a80b30004565405380022ab2027c001151101360008ad680930dd40094037a1860012019c62d026100be28d8004802b000c00780152425009600182bb23e603c491640239946141467d4001801e000200cc6f51651002600585cd104e00642d0859d1b3d00060008023001200bc2e48b2b04362364109901b042e000c361862d00b600cc35586c51062009457b89f7006e019c3124037842e084c32c86a309d2017458980731605009635586c5105e20c410b85c91656167c3518651146a277c2748025153e093400240338002008c02d80330d56035a019c0010006008c004802f0d8618b42e48b2b0cb2085c51a8a6100ba019c531402f8046002400086590b3e2364001800b1e9e04c49588397066640f410b88d90436084c35586c5106a1c2441787cb106219642cf86a300b612540178a65153e01dc20e89df0a56088c002402f80b61aac01940238016186c02d4009806e002400086c3009e008c017862c8047086c32c8c35004500be000804f0cb230d400088d90436084c01780490b920024026800a809f000401b80090426086c46c86c30016127c01188610b9218b4024804d80962552024c6590bce10a2011c00b1e9e48c401140378002085c46c86ab0d8a20bc3ed800900060acc01b80490c263dea024c6c30002085c46c821b01da084c038862c806f1b0c10b821b01da013402480af006d01368cf82a900ce28fa024c59f009218b42218004806f3af40024033a2a620b481280d722b201c453940098d860f52000c0010d8618bc004800b0c32000c01981290612032c7d040338016000430c9153105e1f6c08886c30c5e0024001805f157e0e842af80050a060d0c1da8fce800300cc001800116ae0cb4193832f006e2852000c03300060004553832d064e00de5388029152900ce5418e6f10721e8c01980350ed20d4201ac003154d00ce00180011cde20b48128c790cca000c3618309080202c43178d34805f19642028036805723540094005800a000c551401f92aa002a002c00515b6016410b86c314da0cb400f4005801600ac0028a7e805700bc1968035069a00cc015806300b21a9481f806909ad00be01a8a6c8057)) (q (ReplayFast.packedGroup 6 0xbc3fc8081002215d2002c003001e008c0008017001a0024089804d021e0534022800700f201dc0024007856e154c03581431cfd000e0048001002e044c02d8007001e006c12a80030b7604bc353810f003a066c0ce91bd0a4a151c03c854d1b86128c00f84e11dee154c2728067093e009200fc1d9152629bc5618327042e0d9c571401d801e276c4ee86b3056e0b7c3c3879f239e003402c4003801e000a00dc0070002012c0168018800f012c003805b0036000400f867d001201cc0184007800e007200fc00d005633dc0a28e58803b007400a805b001e017c001800d00da00f427280208037003c000810f0036012c00f807b00063e0200fc01b0096020c000805b002e044c0308009002a072400789ed150a1acc1aa879f0f361e1c8128c790cee00c400f806902ba014a00fca8500922a5c66982b7028a0b7a00ec015001e198200dc00d00dd00661c781430292006a00bc0090002005c10b800f00b61ef4568800b001219340278049151e006400f80d880330524025811719ed005e004804700fa0024027800f002e012c0068cd31f020534567808b004d0046004855300f207242b681a31f1a00c2000c01900b6007400782bb0cba091c6db802900c60194019805d00220a64020800100b10076004805b0032003c024804b001a053402182170076045c5718035003a2a5201dc015001e37e477c803b007e016494287d122b5010e02d800f001a010c02480331bf100f6004814d0079010e004814d00c200f654b804315ca0076193801c8033016c0048057001600343de84ff029a006401e8dc3006a00dc1948100807b00240a6803d00aa29ba02bc00900b6003c023800b002e00340a680570d1601c400e8a6e80e30a7c6258dc280af00240a6804f006e00f419486510c6e0efa02ac68b2375009e0ec86fd1c71001e0138006807f0b340034039807e001a00ac007007e001c00a858f00fe00e43958070802b0154006816b00ea153403c818b00ae012c6dd80850e1a005203ac00f000e002c00480550072484402583b500e9020e165800680eb012403a8083010e023467b408399ea020c7f140759f9633bc0458fce80ab003c03a400580aa001203ec04f00fa29aa02bc05701390216003803f0279000e0e08003009101f614f805a8033013c547807d268d000e00180188023000c008407f8006478a03ec00316f501ce00180a480e3000c7a5406f800620aa000c817000101b6001884c80d3000c9164065800618c2031c0030c19017e001832080bb000c881405980064e0202bc003129101560018e3e80a7000c89340518d720002027c0031541013600189de8093000c1a1404780060aca022c0031549010e0018aa8807f1b5c000403d8006299201cc6d5000100de0018a8a806300c4019c2d1000d00c6012804b005a003c00185691bee33d400981450292395c77a84e103e247c47f08553006d00b600780168057000c18640258006000400780070016005c025800d029a2b3c5498cf500262a9436b8fe30112020c7e984e51cae05140a387dd098d008e0018a78803f00340a6401d81020dd200dc04b1921005600a801b003a007c041809b1951007e7f685051d71007604580870045006e00d808b010e33fa00dcd1301063fc200ac0991fde02340194007801e000400380170096337c004801b1f3200547cf808b011e3e847cd84e50c460f5c7248d250402004a00ac001002a001c00b801b1f321a4c35b800d093e042421a8e81003a188c2ce83130c050076000800d093e042421a80091b0627d47d5401b800e005c0258cdf001a00e40468f9b1f3e0f6424e4007802e012c66f800b0006001c0068009029a006c7cc808d15522a5c572842f0025006e00b804b00363e6c001800d208a13944a4802a8037005c0258cdf0016000c003800d011e2aa454b8ae5064e00240a68048800f005c00a85cf046a001c00d8fa325aa174c8a18fa10fea18a200dc5cf003611d4339401b8096337c2e78f9b011e1e347cf40178006005a00ac013000600344b980d1002a005e0058342802b012c031400d89ee0002005c001003a002c00a800d0576000c00784f70642012c0f8937f002e1b5403980250036015c00f4025886e10d4373401f80021ae4190800900a6027c5b184f0802f000427b800900160aec001800f23e6005c02a809f009d0076000800d09ee007400580150006012c06740178016005400682bb0006003c190804b002607c49bf8017012e32ec0448f06803b000427b849e8017000400a800d0576000c00783210096004c27b801d0016007c0188025005a3d2c6fd8089256500c6000801d0daa1caa016c001057600b42d582b4805b00b40078029800600a2016c01d05a2000400684f7004a3d3c00e804b002a1ae400982bb001e000c190801b245a25cc4a4809124e6057403e807f1f8e13c40c2805b0d2e031437f807a804b000435c84f50576009200fc0010006003400a84f50576003c190804b002613dc00e800b0d72007c0168d00803f0004001800d002a0aec00783210096004c27b801d001600c400f86d50e5644f47a4834919dd00c600080310126000c006801509ea0aec00783210096004c27b801d00161ae40168cfc80630004001800d002a13d415d800f0642012c00984f7003a002c35c8cf9005b1b543958025876a) (q (ReplayFast.packedGroup 1 0xadc002814b04aa00340a680451fce01e403b8051000e050c7ba855109e200bc236838d07b6012c00a8018800f002403c814d0d6639fc16f85510f12) (ReplayFast.packedGroup 0 0xe4009802d001600240018001002e044c007810f00b6013401180370d66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33944 : (runProg 6 (evenMask 217) (s33944,get4 s33944 0) p33944).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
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
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h63 h64 h72 h76 h82 h84 h90 h94 h100 h107 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33944 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3778,Z7824,(R u1 Z4 1)⟩,⟨(R u82 (R u65 Z845 65) 82),Z4930,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1899,(R Z5700 u100 100),Z1899,Z1899⟩,⟨Z2662,Z7149,Z2662,Z2662⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4030 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5095 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2038,Z6743,Z2038,Z2038⟩,⟨(R Z2900 u64 64),Z7300,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4340,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u90 Z1421 90),(R Z5219 u120 120),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2306,Z6861,Z2306,Z2306⟩,⟨Z3323,Z7465,Z3323,Z3323⟩⟩,⟨⟨Z675,(R (R (R Z4733 u20 20) u76 76) u84 84),Z675,Z675⟩,⟨(R u1 Z1675 1),Z5513,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u108 Z2487 108),Z6984,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3550,(R Z7703 u31 31),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3835,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z932,Z4971,Z932,Z932⟩,⟨Z1949,(R Z5750 u120 120),Z1949,Z1949⟩,⟨(R Z2690 u20 20),Z7191,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z293,(R Z4112 u120 120),Z293,Z293⟩,⟨(R Z1203 u20 20),(R (R Z5117 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2083,(R Z6769 u28 28),Z2083,Z2083⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7347,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z473,(R Z4459 u120 120),Z473,Z473⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5247 u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2346 u125 125),Z6886,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3375,Z7572,Z3375,Z3375⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4761 u20 20) u76 76) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1726,(R Z5563 u120 120),Z1726,Z1726⟩,⟨(R u121 Z2541 121),Z7016,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3618,(R (R Z7739 u28 28) u31 31),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1049 u53 53),(R Z4996 u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1969,Z6245,Z1969,Z1969⟩,⟨(R (R u117 Z2766 117) u125 125),Z7241,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4167 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1274 121),(R (R Z5140 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2157 u44 44),(R Z6808 u28 28),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7389,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z540 u76 76),Z4530,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1600,Z5285,Z1600,Z1600⟩,⟨(R u126 Z2384 126),Z6911,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3425,Z7605,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4842 u76 76) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,Z5625,Z1765,Z1765⟩,⟨(R u82 Z2593 82),(R Z7058 u28 28),(R u82 Z2593 82),(R u82 Z2593 82)⟩,⟨Z3661,(R Z7761 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3947,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1100,(R (R Z5058 u20 20) u84 84),Z1100,Z1100⟩,⟨(R u7 Z1996 7),(R Z6722 u31 31),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2816 126),Z7269,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4212,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R Z5170 u20 20) u84 84),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6840 u28 28),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u126 Z3201 126),(R (R Z7444 u28 28) u31 31),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z631,Z4628,Z631,Z631⟩,⟨Z1641,(R Z5447 u100 100),Z1641,Z1641⟩,⟨(R u107 Z2432 107),Z6934,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3498,(R Z7650 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z787,(R (R (R Z4909 u20 20) u84 84) u100 100),Z787,Z787⟩,⟨Z1822,(R Z5667 u100 100),Z1822,Z1822⟩,⟨Z2642,Z7102,Z2642,Z2642⟩,⟨Z3713,(R Z7788 u31 31),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3793,Z7834,(R u1 Z10 1)⟩,⟨(R u65 Z853 65),Z4952,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1905 117),Z5711,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2666,Z7155,Z2666,Z2666⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4051 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5100 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2047,Z6749,Z2047,Z2047⟩,⟨(R u57 Z2939 57),Z7325,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4359 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5227,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2316 u61 61),Z6868,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3335,Z7471,Z3335,Z3335⟩⟩,⟨⟨Z680,(R Z4741 u76 76),Z680,Z680⟩,⟨(R u65 Z1694 65),(R Z5522 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2493 108),(R Z6993 u28 28),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3578,Z7709,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3841,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z943,(R Z4979 u100 100),Z943,Z943⟩,⟨Z1953,Z5768,Z1953,Z1953⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z7195,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4132 u20 20) u84 84),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1210,(R (R Z5122 u20 20) u84 84),Z1210,Z1210⟩,⟨(R u57 Z2100 57),Z6774,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3018,(R Z7355 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u90 Z485 90),(R Z4474 u100 100),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u62 Z1509 62),(R Z5252 u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2354 62),(R Z6891 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3382,(R (R Z7588 u28 28) u31 31),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1744,(R Z5588 u100 100),Z1744,Z1744⟩,⟨(R u121 Z2548 121),Z7024,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3632,(R Z7743 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1060,Z5002,Z1060,Z1060⟩,⟨Z1974,Z6469,Z1974,Z1974⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z7248 u28 28) u31 31),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4177 u20 20) u84 84) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5145 u20 20) u84 84) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2163 108),Z6813,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7413 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z557,Z4548,Z557,Z557⟩,⟨(R Z1604 u127 127),(R Z5295 u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2391 126),Z6919,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3441,Z7612,Z3441,Z3441⟩⟩,⟨⟨Z758,(R Z4849 u76 76),Z758,Z758⟩,⟨Z1777,Z5636,Z1777,Z1777⟩,⟨(R u82 Z2602 82),Z7069,(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3671,(R Z7770 u31 31),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3980 u20 20) u76 76) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R (R Z5062 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u71 Z2012 71),Z6726,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2831,Z7275,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z343 7),Z4224,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1373,(R (R Z5176 u20 20) u84 84),Z1373,Z1373⟩,⟨(R u107 Z2226 107),(R Z6845 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7448 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z644,Z4652,Z644,Z644⟩,⟨Z1651,(R Z5452 u100 100),Z1651,Z1651⟩,⟨Z2454,Z6939,Z2454,Z2454⟩,⟨Z3505,Z7667,Z3505,Z3505⟩⟩,⟨⟨(R (R Z805 u72 72) u76 76),(R (R Z4914 u20 20) u84 84),(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,⟨Z1830,(R Z5681 u100 100),Z1830,Z1830⟩,⟨Z2646,Z7123,Z2646,Z2646⟩,⟨Z3737,Z7800,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,Z7852,(R u1 Z15 1)⟩,⟨(R u82 Z897 82),Z4958,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1924,Z5727,Z1924,Z1924⟩,⟨Z2672,Z7161,Z2672,Z2672⟩⟩,⟨⟨Z247,Z4064,Z247,Z247⟩,⟨(R u71 Z1169 71),(R (R Z5107 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2054,(R Z6755 u31 31),Z2054,Z2054⟩,⟨(R u57 Z2946 57),(R Z7333 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z447,Z4391,Z447,Z447⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5235 u100 100),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2323,Z6873,Z2323,Z2323⟩,⟨Z3351,Z7477,Z3351,Z3351⟩⟩,⟨⟨Z687,(R (R (R Z4751 u20 20) u76 76) u84 84),Z687,Z687⟩,⟨(R u65 Z1701 65),(R Z5527 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u108 Z2499 108),(R Z6999 u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3593,Z7716,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z966 u84 84),Z4984,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1957,(R Z5850 u120 120),Z1957,Z1957⟩,⟨(R u117 Z2746 117),Z7200,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4142 u20 20) u84 84) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z5128 u20 20) u84 84) u100 100),(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨(R u121 Z2119 121),(R Z6783 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7360 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z496,(R Z4492 u100 100),Z496,Z496⟩,⟨(R u62 Z1520 62),Z5258,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2362 62),Z6895,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3388,(R Z7592 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4810 u76 76) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1757,(R (R Z5595 u100 100) u120 120),Z1757,Z1757⟩,⟨Z2566,(R Z7043 u28 28),Z2566,Z2566⟩,⟨Z3644,(R Z7749 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3882,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1070,Z5014,Z1070,Z1070⟩,⟨(R u7 Z1981 7),(R Z6545 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2787 62),(R Z7252 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4182 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5151 u20 20) u84 84),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u108 Z2173 108),Z6823,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u108 Z3114 108),Z7421,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z611,Z4568,Z611,Z611⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5419 u100 100),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2401,(R Z6923 u31 31),Z2401,Z2401⟩,⟨Z3449,Z7620,Z3449,Z3449⟩⟩,⟨⟨Z771,(R Z4883 u76 76),Z771,Z771⟩,⟨(R Z1790 u43 43),(R Z5656 u100 100),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2619,Z7074,Z2619,Z2619⟩,⟨Z3689,(R Z7776 u31 31),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z159,(R Z3992 u76 76),Z159,Z159⟩,⟨(R u82 Z1115 82),(R (R Z5067 u20 20) u84 84),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u71 Z2019 71),Z6733,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u117 Z2864 117),Z7281,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4232,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1379,(R (R (R Z5184 u20 20) u84 84) u120 120),Z1379,Z1379⟩,⟨(R u107 Z2241 107),(R Z6849 u31 31),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3303 126),(R Z7454 u31 31),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z650,Z4666,Z650,Z650⟩,⟨(R Z1655 u94 94),Z5482,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6961 u28 28),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3521,Z7676,Z3521,Z3521⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R Z4919 u20 20) u84 84),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R Z1839 u44 44),(R Z5687 u100 100),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2652,(R Z7131 u28 28),Z2652,Z2652⟩,⟨Z3757,Z7809,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z909 82),Z4966,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1936,Z5736,Z1936,Z1936⟩,⟨Z2680,Z7180,Z2680,Z2680⟩⟩,⟨⟨Z270,Z4096,Z270,Z270⟩,⟨(R u71 Z1175 71),(R (R (R Z5112 u20 20) u84 84) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u120 120),Z6759,(R (R (R Z2079 u72 72) u100 100) u120 120),(R (R (R Z2079 u72 72) u100 100) u120 120)⟩,⟨(R u121 Z2957 121),Z7340,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z462,Z4427,Z462,Z462⟩,⟨Z1485,Z5240,Z1485,Z1485⟩,⟨Z2339,Z6881,Z2339,Z2339⟩,⟨Z3357,Z7486,Z3357,Z3357⟩⟩,⟨⟨Z696,(R (R (R (R Z4756 u20 20) u76 76) u84 84) u100 100),Z696,Z696⟩,⟨Z1713,Z5537,Z1713,Z1713⟩,⟨(R u57 Z2509 57),(R Z7004 u31 31),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,(R (R Z7733 u28 28) u31 31),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3864,Z35,Z35⟩,⟨Z1023,(R Z4991 u100 100),Z1023,Z1023⟩,⟨Z1963,Z6077,Z1963,Z1963⟩,⟨(R u117 Z2755 117),Z7221,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4151 u20 20) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z5133 u20 20) u84 84) u100 100),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2126 121),Z6787,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7372,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4523,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1584,(R Z5265 u120 120),Z1584,Z1584⟩,⟨(R u62 Z2368 62),Z6900,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3415,(R Z7598 u31 31),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z740 71),(R Z4836 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1761 u100 100),(R Z5605 u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2586 u18 18),Z7048,(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3651,(R Z7754 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3886,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1080,(R Z5033 u120 120),Z1080,Z1080⟩,⟨(R u7 Z1990 7),Z6713,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7263 u31 31),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4196,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1361,(R (R Z5165 u20 20) u84 84),Z1361,Z1361⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6833,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R Z3119 u122 122),Z7438,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z625,Z4584,Z625,Z625⟩,⟨Z1637,(R Z5440 u120 120),Z1637,Z1637⟩,⟨(R u63 Z2415 63),Z6929,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3469,Z7636,Z3469,Z3469⟩⟩,⟨⟨Z777,(R (R Z4904 u20 20) u84 84),Z777,Z777⟩,⟨(R u107 Z1808 107),(R Z5661 u100 100),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2632,Z7080,Z2632,Z2632⟩,⟨Z3707,(R Z7782 u31 31),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4010 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1129,(R (R Z5089 u20 20) u84 84),Z1129,Z1129⟩,⟨Z2030,(R Z6739 u31 31),Z2030,Z2030⟩,⟨Z2885,Z7294,Z2885,Z2885⟩⟩,⟨⟨(R u1 Z402 1),(R Z4324 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1389,(R Z5210 u100 100),Z1389,Z1389⟩,⟨(R u108 Z2280 108),Z6856,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3318,(R Z7459 u31 31),Z3318,Z3318⟩⟩,⟨⟨Z654,(R Z4700 u120 120),Z654,Z654⟩,⟨(R u1 Z1663 1),(R Z5496 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2482,(R Z6973 u31 31),Z2482,Z2482⟩,⟨Z3531,(R Z7692 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z827 1),(R Z4925 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1893,(R Z5693 u100 100),Z1893,Z1893⟩,⟨Z2658,(R Z7143 u31 31),Z2658,Z2658⟩,⟨Z3762,Z7817,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,Z7825,(R u1 Z5 1)⟩,⟨(R u82 (R u65 Z847 65) 82),Z4931,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u117 Z1900 117),(R (R Z5705 u100 100) u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2663,Z7150,Z2663,Z2663⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4038 u76 76) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5096 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,Z6745,Z2041,Z2041⟩,⟨(R Z2904 u64 64),Z7301,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4343,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 Z1424 90),Z5222,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2308,Z6864,Z2308,Z2308⟩,⟨Z3326,Z7466,Z3326,Z3326⟩⟩,⟨⟨Z676,(R Z4734 u76 76),Z676,Z676⟩,⟨Z1680,Z5514,Z1680,Z1680⟩,⟨Z2488,Z6985,Z2488,Z2488⟩,⟨Z3572,Z7705,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3837,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z938 u20 20),Z4972,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1950,Z5761,Z1950,Z1950⟩,⟨Z2694,(R Z7192 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R Z294 u72 72),Z4116,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1205 u20 20),(R (R Z5119 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2089 57),Z6771,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7348,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4470 u100 100),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5248 u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2347 u125 125),Z6888,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3376,(R Z7578 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z4762 u20 20) u76 76) u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1729,Z5566,Z1729,Z1729⟩,⟨(R u121 Z2542 121),Z7017,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3619,(R (R Z7740 u28 28) u31 31),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1054,(R Z4997 u100 100),Z1054,Z1054⟩,⟨Z1971,Z6269,Z1971,Z1971⟩,⟨(R (R u117 Z2767 117) u125 125),Z7242,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4168 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),(R (R Z5141 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2159 u44 44),Z6810,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3071,Z7390,Z3071,Z3071⟩⟩,⟨⟨Z547,Z4532,Z547,Z547⟩,⟨(R Z1601 u127 127),Z5287,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u126 Z2386 126),Z6912,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3427,Z7607,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4843 u76 76) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1766,Z5627,Z1766,Z1766⟩,⟨(R u82 Z2596 82),(R Z7059 u31 31),(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3663,(R Z7762 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3974 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1101 u18 18),(R (R Z5059 u20 20) u84 84),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u7 Z1997 7),Z6723,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2818 126),Z7270,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4215,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1368,(R (R Z5172 u20 20) u84 84),Z1368,Z1368⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6841 u28 28),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u126 Z3202 126),(R Z7445 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z632,(R Z4639 u120 120),Z632,Z632⟩,⟨Z1642,(R Z5448 u100 100),Z1642,Z1642⟩,⟨(R u107 Z2438 107),Z6935,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3500,(R Z7654 u31 31),Z3500,Z3500⟩⟩,⟨⟨Z788,(R (R Z4910 u20 20) u84 84),Z788,Z788⟩,⟨Z1824,(R (R Z5669 u100 100) u120 120),Z1824,Z1824⟩,⟨Z2643,Z7106,Z2643,Z2643⟩,⟨Z3715,(R Z7789 u31 31),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3795,Z7835,(R u1 Z12 1)⟩,⟨(R u65 Z854 65),Z4953,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1911 117),(R Z5714 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2667,Z7156,Z2667,Z2667⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4052 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5102 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2048,Z6751,Z2048,Z2048⟩,⟨(R u57 Z2940 57),Z7326,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4371,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,Z5228,Z1447,Z1447⟩,⟨(R Z2318 u61 61),Z6869,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3337,Z7472,Z3337,Z3337⟩⟩,⟨⟨Z682,(R Z4745 u76 76),Z682,Z682⟩,⟨(R u65 Z1695 65),(R Z5524 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2495,(R Z6994 u28 28),Z2495,Z2495⟩,⟨Z3579,Z7710,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z958,Z4980,Z958,Z958⟩,⟨Z1954,Z5772,Z1954,Z1954⟩,⟨(R (R Z2716 u84 84) u100 100),Z7196,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨Z298,(R (R Z4135 u20 20) u84 84),Z298,Z298⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R (R Z5124 u20 20) u84 84) u120 120),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6777,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7356 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4476 u100 100),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u62 Z1510 62),(R Z5253 u100 100),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2356 62),(R Z6892 u31 31),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3384,(R Z7589 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z714 7),(R Z4771 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1746,(R Z5590 u100 100),Z1746,Z1746⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7026,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3633,(R Z7745 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3879,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u117 Z1062 117),Z5005,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1975,(R Z6497 u31 31),Z1975,Z1975⟩,⟨Z2772,(R Z7249 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4178 u20 20) u84 84) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z5146 u20 20) u84 84),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u108 Z2164 108),Z6816,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u108 Z3103 108),Z7415,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨Z599,Z4560,Z599,Z599⟩,⟨(R Z1605 u127 127),Z5296,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2393 126),Z6920,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3443,Z7613,Z3443,Z3443⟩⟩,⟨⟨Z761,(R Z4852 u76 76),Z761,Z761⟩,⟨(R Z1787 u43 43),(R Z5640 u120 120),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u82 Z2605 82),Z7071,(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3672,(R Z7771 u31 31),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3983 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u82 Z1108 82),(R (R Z5063 u20 20) u84 84),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u71 Z2013 71),Z6729,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2832,Z7276,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z344 7),Z4227,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1375,(R (R Z5178 u20 20) u84 84),Z1375,Z1375⟩,⟨(R u107 Z2230 107),(R Z6846 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7450 u28 28),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z646,Z4654,Z646,Z646⟩,⟨Z1652,Z5456,Z1652,Z1652⟩,⟨Z2458,Z6940,Z2458,Z2458⟩,⟨Z3506,Z7668,Z3506,Z3506⟩⟩,⟨⟨(R (R Z806 u72 72) u76 76),(R (R Z4915 u20 20) u84 84),(R (R Z806 u72 72) u76 76),(R (R Z806 u72 72) u76 76)⟩,⟨Z1831,(R Z5682 u100 100),Z1831,Z1831⟩,⟨Z2647,Z7126,Z2647,Z2647⟩,⟨Z3739,Z7801,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3824,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u90 (R u82 Z899 82) 90),Z4959,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1925,(R Z5729 u120 120),Z1925,Z1925⟩,⟨Z2674,Z7162,Z2674,Z2674⟩⟩,⟨⟨Z267,Z4080,Z267,Z267⟩,⟨(R u71 Z1171 71),(R (R Z5108 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2055,Z6756,Z2055,Z2055⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7334 u31 31),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z453,Z4399,Z453,Z453⟩,⟨(R (R Z1470 u31 31) u61 61),Z5236,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2325,Z6875,Z2325,Z2325⟩,⟨Z3352,Z7478,Z3352,Z3352⟩⟩,⟨⟨Z689,(R (R (R Z4753 u20 20) u76 76) u84 84),Z689,Z689⟩,⟨(R u65 Z1704 65),(R (R Z5529 u100 100) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2500,(R Z7001 u31 31),Z2500,Z2500⟩,⟨Z3594,Z7718,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z967 u84 84),Z4985,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1959,(R Z5854 u120 120),Z1959,Z1959⟩,⟨(R u117 Z2749 117),(R Z7217 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4144 u20 20) u84 84) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z5130 u20 20) u84 84) u100 100),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6784 u31 31),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7364 u31 31),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z499,(R Z4494 u100 100),Z499,Z499⟩,⟨Z1580,Z5260,Z1580,Z1580⟩,⟨(R u62 Z2364 62),Z6896,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3390,(R Z7594 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4814 u76 76) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1758,(R Z5596 u100 100),Z1758,Z1758⟩,⟨Z2572,Z7045,Z2572,Z2572⟩,⟨Z3645,(R Z7751 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,Z5015,Z1076,Z1076⟩,⟨(R u7 Z1984 7),(R Z6549 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2789 62),(R Z7255 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4183 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5152 u20 20) u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u108 Z2177 108),(R Z6830 u31 31),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3115,Z7428,Z3115,Z3115⟩⟩,⟨⟨Z615,Z4570,Z615,Z615⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z5431 u100 100),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u63 Z2404 63),Z6925,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3452,Z7625,Z3452,Z3452⟩⟩,⟨⟨Z772,(R (R Z4886 u76 76) u120 120),Z772,Z772⟩,⟨(R Z1791 u43 43),(R Z5657 u100 100),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2620,Z7075,Z2620,Z2620⟩,⟨Z3691,(R Z7777 u31 31),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3994 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1118,(R (R Z5068 u20 20) u84 84),Z1118,Z1118⟩,⟨(R u71 Z2021 71),Z6735,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7284,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4243 u120 120),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1385,(R (R Z5185 u20 20) u84 84),Z1385,Z1385⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6850 u31 31),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u126 Z3306 126),(R Z7455 u31 31),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z651,Z4668,Z651,Z651⟩,⟨(R Z1656 u94 94),(R Z5485 u120 120),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6964,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3522,Z7680,Z3522,Z3522⟩⟩,⟨⟨Z811,Z4922,Z811,Z811⟩,⟨(R Z1844 u44 44),(R Z5688 u100 100),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2655,(R Z7132 u28 28),Z2655,Z2655⟩,⟨Z3759,Z7810,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 (R u82 Z910 82) 90),(R Z4967 u100 100),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1937,Z5738,Z1937,Z1937⟩,⟨Z2683,Z7181,Z2683,Z2683⟩⟩,⟨⟨Z290,Z4100,Z290,Z290⟩,⟨Z1182,(R (R Z5113 u20 20) u84 84),Z1182,Z1182⟩,⟨(R (R Z2080 u72 72) u120 120),Z6762,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u121 Z2961 121),Z7341,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z464 u26 26),Z4431,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1487,Z5241,Z1487,Z1487⟩,⟨(R Z2342 u125 125),Z6883,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3359,Z7488,Z3359,Z3359⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4757 u20 20) u76 76) u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1717,Z5543,Z1717,Z1717⟩,⟨(R u57 Z2521 57),(R Z7006 u31 31),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3614,(R (R Z7734 u28 28) u31 31),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1028,(R Z4992 u100 100),Z1028,Z1028⟩,⟨Z1965,Z6145,Z1965,Z1965⟩,⟨(R u117 Z2758 117),Z7222,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4159 u20 20) u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R (R (R Z5135 u20 20) u84 84) u100 100) u120 120),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u121 Z2128 121),Z6788,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3048 121),Z7375,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4524,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1585,Z5269,Z1585,Z1585⟩,⟨(R u126 Z2377 126),Z6901,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3417,(R Z7599 u31 31),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4838 u76 76) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1762 u100 100),Z5609,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2587,Z7050,Z2587,Z2587⟩,⟨Z3653,(R Z7756 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z88,(R Z3895 u76 76),Z88,Z88⟩,⟨Z1086,Z5036,Z1086,Z1086⟩,⟨(R u7 Z1992 7),Z6715,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7265,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4199,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z5166 u20 20) u84 84),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6834,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u62 Z3192 62),Z7439,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z626,Z4623,Z626,Z626⟩,⟨Z1638,(R Z5443 u100 100),Z1638,Z1638⟩,⟨(R Z2423 u43 43),Z6930,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3470,Z7637,Z3470,Z3470⟩⟩,⟨⟨Z779,(R (R Z4906 u20 20) u84 84),Z779,Z779⟩,⟨(R Z1814 u100 100),(R Z5664 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2633,Z7081,Z2633,Z2633⟩,⟨Z3708,(R Z7784 u31 31),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4018 u76 76),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R (R (R Z5090 u20 20) u84 84) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2032,Z6740,Z2032,Z2032⟩,⟨Z2888,Z7295,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z415 65),Z4328,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,Z5212,Z1390,Z1390⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6857,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3319,(R Z7460 u31 31),Z3319,Z3319⟩⟩,⟨⟨Z657,Z4704,Z657,Z657⟩,⟨(R u1 Z1666 1),(R Z5509 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2484,Z6975,Z2484,Z2484⟩,⟨Z3533,(R Z7695 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R u1 Z828 1),Z4926,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1894 u53 53),(R (R Z5695 u100 100) u120 120),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2659,Z7145,Z2659,Z2659⟩,⟨Z3763,Z7818,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3782,Z7830,(R u1 Z6 1)⟩,⟨(R u65 Z849 65),Z4932,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,Z5709,Z1902,Z1902⟩,⟨Z2664,Z7152,Z2664,Z2664⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4039 u76 76) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5097 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2042,Z6746,Z2042,Z2042⟩,⟨(R u57 Z2933 57),Z7304,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4344,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1427,(R Z5223 u100 100),Z1427,Z1427⟩,⟨Z2310,Z6866,Z2310,Z2310⟩,⟨Z3328,Z7468,Z3328,Z3328⟩⟩,⟨⟨Z677,(R Z4736 u76 76),Z677,Z677⟩,⟨(R u65 Z1689 65),Z5515,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2489,Z6986,Z2489,Z2489⟩,⟨Z3574,Z7706,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3839,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z940 u20 20),Z4973,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1951,Z5762,Z1951,Z1951⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z7193 u31 31),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4123 u20 20) u84 84),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1207 u20 20),(R (R Z5120 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2091 57),Z6772,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7350,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4471 u100 100),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5250 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2348,Z6889,Z2348,Z2348⟩,⟨Z3378,Z7581,Z3378,Z3378⟩⟩,⟨⟨Z705,(R (R (R Z4763 u20 20) u76 76) u84 84),Z705,Z705⟩,⟨Z1734,(R Z5574 u120 120),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7020,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3620,(R Z7741 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u117 Z1056 117),(R (R Z4999 u100 100) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1972,(R Z6309 u28 28),Z1972,Z1972⟩,⟨(R (R u117 Z2769 117) u125 125),Z7243,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4171 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),(R (R Z5142 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2160 u44 44),Z6811,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7391,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z548,(R Z4542 u120 120),Z548,Z548⟩,⟨(R Z1602 u127 127),(R Z5289 u120 120),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u126 Z2388 126),Z6915,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3428,Z7609,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4844 u76 76) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1768,Z5632,Z1768,Z1768⟩,⟨Z2598,Z7061,Z2598,Z2598⟩,⟨Z3665,(R Z7768 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3978 u20 20) u76 76) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1102 u18 18),(R (R Z5060 u20 20) u84 84),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u71 Z2007 71),Z6724,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2825,Z7272,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z341 7),Z4216,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1370,(R (R Z5173 u20 20) u84 84),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6842 u28 28),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u126 Z3207 126),(R Z7446 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z635,(R Z4640 u120 120),Z635,Z635⟩,⟨Z1649,(R Z5449 u100 100),Z1649,Z1649⟩,⟨(R u107 Z2440 107),(R Z6936 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3501,(R Z7657 u31 31),Z3501,Z3501⟩⟩,⟨⟨Z794,(R (R Z4911 u20 20) u84 84),Z794,Z794⟩,⟨Z1825,(R Z5670 u100 100),Z1825,Z1825⟩,⟨Z2644,Z7112,Z2644,Z2644⟩,⟨Z3733,(R Z7796 u31 31),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3800,Z7846,(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R Z4954 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1914 117),Z5715,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2668,Z7158,Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4055,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5103 u20 20) u84 84) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2052,Z6753,Z2052,Z2052⟩,⟨(R u57 Z2941 57),Z7330,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z436,Z4379,Z436,Z436⟩,⟨Z1455,Z5229,Z1455,Z1455⟩,⟨(R Z2319 u61 61),Z6871,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3339,Z7474,Z3339,Z3339⟩⟩,⟨⟨Z683,(R (R Z4748 u76 76) u120 120),Z683,Z683⟩,⟨(R u65 Z1698 65),(R Z5525 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u108 Z2497 108),(R Z6995 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3589,Z7712,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z961,Z4981,Z961,Z961⟩,⟨Z1955,(R Z5776 u120 120),Z1955,Z1955⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7197,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4136 u20 20) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R Z5125 u20 20) u84 84),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨(R u121 Z2115 121),Z6780,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3020 57),(R Z7357 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4486 u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u62 Z1515 62),(R (R Z5255 u100 100) u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2358 62),Z6893,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3385,(R Z7590 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z716 7),(R Z4777 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1755,(R Z5592 u100 100),Z1755,Z1755⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7030,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3641,(R Z7746 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u117 Z1064 117),Z5007,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1976,Z6525,Z1976,Z1976⟩,⟨(R u62 Z2783 62),(R Z7250 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4179 u20 20) u84 84) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u90 Z1317 90),(R (R Z5149 u20 20) u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2166 108),(R Z6819 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3105 108),Z7417,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z602,Z4564,Z602,Z602⟩,⟨Z1606,(R Z5300 u120 120),Z1606,Z1606⟩,⟨(R u126 Z2394 126),Z6921,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3445,Z7615,Z3445,Z3445⟩⟩,⟨⟨Z764,(R Z4853 u76 76),Z764,Z764⟩,⟨Z1788,(R Z5653 u100 100),Z1788,Z1788⟩,⟨(R Z2607 u122 122),(R Z7072 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3675,(R Z7773 u31 31),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z141,(R Z3984 u76 76),Z141,Z141⟩,⟨(R u82 Z1109 82),(R (R Z5065 u20 20) u84 84),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u71 Z2016 71),Z6731,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2848 u53 53),Z7278,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z387,Z4228,Z387,Z387⟩,⟨Z1377,(R (R (R Z5180 u20 20) u84 84) u120 120),Z1377,Z1377⟩,⟨(R u107 Z2232 107),(R Z6847 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z7451 u28 28),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z647,(R Z4662 u120 120),Z647,Z647⟩,⟨(R Z1653 u94 94),Z5467,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2463,Z6944,Z2463,Z2463⟩,⟨Z3517,Z7673,Z3517,Z3517⟩⟩,⟨⟨(R Z808 u72 72),(R (R Z4916 u20 20) u84 84),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨Z1834,(R (R Z5684 u100 100) u120 120),Z1834,Z1834⟩,⟨Z2649,(R (R Z7128 u28 28) u31 31),Z2649,Z2649⟩,⟨Z3754,Z7803,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3825,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u90 (R u82 Z907 82) 90),Z4960,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1928,Z5732,Z1928,Z1928⟩,⟨Z2677,Z7165,Z2677,Z2677⟩⟩,⟨⟨Z268,Z4084,Z268,Z268⟩,⟨(R u71 Z1172 71),(R (R Z5109 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2058,Z6757,Z2058,Z2058⟩,⟨(R u121 Z2955 121),Z7337,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z458,(R Z4411 u120 120),Z458,Z458⟩,⟨(R (R Z1471 u31 31) u61 61),Z5237,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2334,Z6876,Z2334,Z2334⟩,⟨Z3353,Z7481,Z3353,Z3353⟩⟩,⟨⟨Z691,(R (R (R Z4754 u20 20) u76 76) u84 84),Z691,Z691⟩,⟨Z1706,(R Z5530 u100 100),Z1706,Z1706⟩,⟨Z2504,(R Z7002 u31 31),Z2504,Z2504⟩,⟨Z3595,Z7720,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3862,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z968 u84 84),Z4986,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1961,Z5957,Z1961,Z1961⟩,⟨(R u117 Z2751 117),Z7219,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u7 Z307 7),(R (R Z4146 u20 20) u84 84),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1235,(R (R (R Z5131 u20 20) u84 84) u100 100),Z1235,Z1235⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6785,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3033 57),(R Z7367 u31 31),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z514,(R (R Z4504 u100 100) u120 120),Z514,Z514⟩,⟨Z1581,Z5261,Z1581,Z1581⟩,⟨(R u62 Z2365 62),Z6898,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3412,(R Z7595 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4826 u76 76) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1759 u100 100),Z5598,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2581,Z7046,Z2581,Z2581⟩,⟨Z3647,(R Z7752 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3884,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1078,(R Z5018 u120 120),Z1078,Z1078⟩,⟨(R u7 Z1986 7),(R Z6577 u31 31),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2790 62),(R Z7259 u31 31),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4184 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1341,(R (R (R Z5154 u20 20) u84 84) u120 120),Z1341,Z1341⟩,⟨(R Z2187 u122 122),Z6831,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u108 Z3116 108),(R Z7434 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z620,(R Z4578 u120 120),Z620,Z620⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5435,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R u63 Z2409 63),Z6926,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3456,Z7630,Z3456,Z3456⟩⟩,⟨⟨Z774,(R Z4887 u76 76),Z774,Z774⟩,⟨(R u107 Z1802 107),(R Z5658 u100 100),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2623,Z7076,Z2623,Z2623⟩,⟨Z3692,(R Z7780 u31 31),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4002 u76 76) u100 100),Z163,Z163⟩,⟨(R u82 Z1121 82),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u71 Z2022 71),Z6737,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2882,Z7285,Z2882,Z2882⟩⟩,⟨⟨(R u1 Z398 1),Z4248,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1386,(R (R (R Z5190 u20 20) u84 84) u120 120),Z1386,Z1386⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6851 u31 31),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7456 u31 31),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z652,(R Z4683 u120 120),Z652,Z652⟩,⟨(R Z1658 u94 94),Z5488,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6965,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3524,(R Z7690 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z823 1),Z4923,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,(R (R Z5690 u100 100) u120 120),Z1871,Z1871⟩,⟨Z2656,(R Z7139 u31 31),Z2656,Z2656⟩,⟨Z3760,Z7811,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u82 Z913 82) u84 84),Z4968,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1945,(R Z5740 u120 120),Z1945,Z1945⟩,⟨Z2687,Z7182,Z2687,Z2687⟩⟩,⟨⟨Z291,Z4102,Z291,Z291⟩,⟨Z1191,(R (R (R Z5115 u20 20) u84 84) u100 100),Z1191,Z1191⟩,⟨(R (R (R Z2081 u72 72) u100 100) u120 120),Z6763,(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R (R Z2081 u72 72) u100 100) u120 120)⟩,⟨(R u121 Z2962 121),Z7342,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z466 u26 26),Z4439,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1490,Z5242,Z1490,Z1490⟩,⟨(R Z2344 u125 125),Z6884,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3372,(R Z7568 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4758 u20 20) u76 76) u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1723,(R Z5548 u120 120),Z1723,Z1723⟩,⟨(R u121 Z2535 121),Z7009,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3615,(R (R Z7735 u28 28) u31 31),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1044,(R Z4994 u100 100),Z1044,Z1044⟩,⟨Z1966,Z6149,Z1966,Z1966⟩,⟨(R u117 Z2761 117),Z7232,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4162 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2136,Z6790,Z2136,Z2136⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7377,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4527,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1590,Z5270,Z1590,Z1590⟩,⟨(R u126 Z2380 126),Z6909,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3422,(R Z7603 u31 31),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4839 u76 76) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1763,Z5611,Z1763,Z1763⟩,⟨Z2589,Z7051,Z2589,Z2589⟩,⟨Z3656,(R Z7758 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3903 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1092,Z5040,Z1092,Z1092⟩,⟨(R u7 Z1993 7),Z6716,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7266,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4203,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5167 u20 20) u84 84),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6837,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u62 Z3193 62),Z7442,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z628,Z4624,Z628,Z628⟩,⟨Z1639,(R Z5444 u100 100),Z1639,Z1639⟩,⟨(R u107 Z2428 107),Z6931,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3471,(R Z7646 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z780,(R (R Z4907 u20 20) u84 84),Z780,Z780⟩,⟨Z1819,(R Z5665 u100 100),Z1819,Z1819⟩,⟨Z2634,(R Z7097 u28 28),Z2634,Z2634⟩,⟨Z3710,(R Z7785 u31 31),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4022 u76 76),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u7 Z1135 7),(R (R Z5092 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2035,Z6741,Z2035,Z2035⟩,⟨Z2897,(R Z7297 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z418 65),Z4332,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,Z5214,Z1391,Z1391⟩,⟨Z2295,Z6858,Z2295,Z2295⟩,⟨Z3321,Z7461,Z3321,Z3321⟩⟩,⟨⟨Z660,(R Z4722 u120 120),Z660,Z660⟩,⟨(R u1 Z1672 1),Z5510,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u108 Z2485 108),Z6976,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3545,(R Z7698 u31 31),Z3545,Z3545⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z4927,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R Z1895 u53 53),(R Z5696 u100 100),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2660,Z7146,Z2660,Z2660⟩,⟨Z3775,Z7820,Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3787,Z7831,(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R Z4934 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1903 117),Z5710,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2665,Z7153,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4042 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5099 u20 20) u84 84) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2044,Z6747,Z2044,Z2044⟩,⟨(R u57 Z2936 57),(R Z7322 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4348,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 Z1433 90),Z5225,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2313,Z6867,Z2313,Z2313⟩,⟨Z3333,Z7469,Z3333,Z3333⟩⟩,⟨⟨Z679,(R (R Z4739 u76 76) u100 100),Z679,Z679⟩,⟨(R u65 Z1692 65),(R Z5521 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2491 108),Z6990,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3575,Z7707,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3840,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z942 u20 20),(R Z4976 u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1952,(R Z5765 u120 120),Z1952,Z1952⟩,⟨(R (R Z2714 u84 84) u120 120),Z7194,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4124 u20 20) u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1208 u20 20),(R (R Z5121 u20 20) u84 84),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u57 Z2093 57),Z6773,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7351,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z484,(R Z4472 u100 100),Z484,Z484⟩,⟨(R u62 Z1504 62),(R Z5251 u100 100),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2351 62),Z6890,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3380,Z7582,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1743,(R Z5587 u100 100),Z1743,Z1743⟩,⟨(R u121 Z2547 121),Z7022,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3627,(R Z7742 u28 28),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3877,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u117 Z1058 117),(R Z5000 u100 100),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1973,Z6325,Z1973,Z1973⟩,⟨(R (R u117 Z2770 117) u125 125),Z7246,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4172 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1279 121),(R (R Z5143 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2162 u44 44),Z6812,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7396,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z551,(R Z4543 u120 120),Z551,Z551⟩,⟨(R Z1603 u127 127),Z5292,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 Z2390 126),Z6917,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3430,Z7610,Z3430,Z3430⟩⟩,⟨⟨Z754,(R (R (R Z4846 u76 76) u100 100) u120 120),Z754,Z754⟩,⟨Z1771,(R Z5635 u120 120),Z1771,Z1771⟩,⟨(R u82 Z2599 82),Z7062,(R u82 Z2599 82),(R u82 Z2599 82)⟩,⟨Z3670,(R Z7769 u31 31),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3979 u20 20) u76 76) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u82 Z1103 82),(R (R (R Z5061 u20 20) u84 84) u100 100),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u71 Z2010 71),Z6725,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u63 Z2830 63),Z7273,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z342 7),Z4223,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1372,(R (R (R Z5175 u20 20) u84 84) u120 120),Z1372,Z1372⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z6843 u28 28),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7447 u28 28),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z641,Z4644,Z641,Z641⟩,⟨Z1650,(R (R Z5451 u100 100) u120 120),Z1650,Z1650⟩,⟨(R Z2451 u127 127),(R Z6937 u31 31),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3503,Z7661,Z3503,Z3503⟩⟩,⟨⟨Z800,(R (R Z4913 u20 20) u84 84),Z800,Z800⟩,⟨Z1828,(R Z5680 u100 100),Z1828,Z1828⟩,⟨Z2645,Z7122,Z2645,Z2645⟩,⟨Z3735,Z7798,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3821,Z7848,(R u1 Z14 1)⟩,⟨(R u90 (R u82 Z895 82) 90),Z4955,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1919,Z5725,Z1919,Z1919⟩,⟨Z2671,Z7160,Z2671,Z2671⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4056,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5105 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2053,(R Z6754 u28 28),Z2053,Z2053⟩,⟨(R u57 Z2945 57),Z7332,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z440,Z4383,Z440,Z440⟩,⟨Z1464,(R Z5232 u120 120),Z1464,Z1464⟩,⟨(R Z2320 u61 61),Z6872,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3341,Z7476,Z3341,Z3341⟩⟩,⟨⟨Z685,(R Z4749 u76 76),Z685,Z685⟩,⟨(R u65 Z1700 65),(R Z5526 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u108 Z2498 108),(R Z6996 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3591,Z7713,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3859,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z964 u84 84),Z4983,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1956,Z5817,Z1956,Z1956⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z7199,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4139 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1232 u72 72) u120 120),(R (R (R Z5127 u20 20) u84 84) u100 100),(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨(R u121 Z2117 121),Z6782,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),(R Z7359 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z493,(R Z4490 u100 100),Z493,Z493⟩,⟨(R u62 Z1516 62),(R Z5256 u100 100),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2360 62),Z6894,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3386,(R Z7591 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4801 u76 76) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1756,(R Z5593 u100 100),Z1756,Z1756⟩,⟨Z2560,Z7042,Z2560,Z2560⟩,⟨Z3642,(R Z7748 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1067 117),(R Z5009 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1977,(R (R Z6533 u28 28) u31 31),Z1977,Z1977⟩,⟨(R u62 Z2786 62),(R Z7251 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4180 u20 20) u84 84) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z5150 u20 20) u84 84),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2171,Z6822,Z2171,Z2171⟩,⟨(R u108 Z3107 108),Z7418,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z609,Z4567,Z609,Z609⟩,⟨Z1620,Z5418,Z1620,Z1620⟩,⟨Z2396,(R Z6922 u28 28),Z2396,Z2396⟩,⟨Z3446,Z7616,Z3446,Z3446⟩⟩,⟨⟨Z770,(R (R Z4856 u76 76) u120 120),Z770,Z770⟩,⟨(R Z1789 u43 43),(R Z5655 u100 100),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2613,(R Z7073 u31 31),Z2613,Z2613⟩,⟨Z3677,(R Z7774 u31 31),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z156,(R Z3990 u76 76),Z156,Z156⟩,⟨(R u82 Z1114 82),(R (R Z5066 u20 20) u84 84),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u71 Z2018 71),Z6732,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u117 Z2863 117),Z7280,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4231,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1378,(R (R Z5181 u20 20) u84 84),Z1378,Z1378⟩,⟨(R u107 Z2233 107),(R Z6848 u31 31),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3302 126),(R Z7452 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z649,(R Z4663 u120 120),Z649,Z649⟩,⟨(R Z1654 u94 94),Z5481,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6945,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3519,Z7675,Z3519,Z3519⟩⟩,⟨⟨(R (R Z809 u72 72) u76 76),(R (R (R Z4918 u20 20) u84 84) u120 120),(R (R Z809 u72 72) u76 76),(R (R Z809 u72 72) u76 76)⟩,⟨Z1837,(R Z5685 u100 100),Z1837,Z1837⟩,⟨Z2651,(R Z7130 u28 28),Z2651,Z2651⟩,⟨Z3756,Z7806,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3828,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 (R u82 Z908 82) 90),(R Z4963 u120 120),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1931,Z5733,Z1931,Z1931⟩,⟨Z2678,Z7170,Z2678,Z2678⟩⟩,⟨⟨Z269,Z4092,Z269,Z269⟩,⟨(R u71 Z1174 71),(R (R Z5110 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2078 u72 72) u100 100),Z6758,(R (R Z2078 u72 72) u100 100),(R (R Z2078 u72 72) u100 100)⟩,⟨(R u121 Z2956 121),Z7338,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4422 u100 100),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5239,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2336,Z6877,Z2336,Z2336⟩,⟨Z3355,Z7482,Z3355,Z3355⟩⟩,⟨⟨Z693,(R (R (R Z4755 u20 20) u76 76) u84 84),Z693,Z693⟩,⟨Z1712,Z5534,Z1712,Z1712⟩,⟨Z2507,(R Z7003 u31 31),Z2507,Z2507⟩,⟨Z3596,Z7722,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3863,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,Z4989,Z969,Z969⟩,⟨Z1962,Z6073,Z1962,Z1962⟩,⟨(R u117 Z2752 117),Z7220,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4150 u20 20) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5132 u20 20) u84 84) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6786,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3046 121),Z7370,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4516,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1582,Z5262,Z1582,Z1582⟩,⟨(R u62 Z2367 62),Z6899,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3413,(R Z7596 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z739 71),(R Z4832 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1760 u100 100),Z5600,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2582 u18 18),Z7047,(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3649,(R Z7753 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,Z5030,Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z6665,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2792 62),(R Z7260 u31 31),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z4195,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨Z1355,(R (R Z5155 u20 20) u84 84),Z1355,Z1355⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6832,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u108 Z3117 108),Z7436,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z621,(R Z4579 u120 120),Z621,Z621⟩,⟨(R (R Z1632 u28 28) u64 64),Z5437,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u63 Z2411 63),Z6927,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3458,Z7631,Z3458,Z3458⟩⟩,⟨⟨Z775,(R (R Z4891 u76 76) u120 120),Z775,Z775⟩,⟨(R u107 Z1805 107),(R (R Z5660 u100 100) u120 120),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2629,Z7077,Z2629,Z2629⟩,⟨Z3696,(R Z7781 u31 31),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4006 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1126 u94 94),(R (R Z5071 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2023 71),(R Z6738 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2884,Z7290,Z2884,Z2884⟩⟩,⟨⟨(R u1 Z401 1),Z4319,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1387,Z5209,Z1387,Z1387⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6854 u31 31),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3317,(R Z7458 u31 31),Z3317,Z3317⟩⟩,⟨⟨Z653,Z4688,Z653,Z653⟩,⟨Z1659,(R Z5491 u120 120),Z1659,Z1659⟩,⟨(R u108 Z2481 108),(R Z6972 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3528,(R Z7691 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z825 1),Z4924,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1876,(R Z5691 u100 100),Z1876,Z1876⟩,⟨Z2657,(R Z7140 u31 31),Z2657,Z2657⟩,⟨Z3761,Z7815,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,Z4969,Z928,Z928⟩,⟨Z1948,(R Z5744 u120 120),Z1948,Z1948⟩,⟨(R Z2689 u20 20),Z7186,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z292,(R Z4110 u120 120),Z292,Z292⟩,⟨Z1197,(R (R Z5116 u20 20) u84 84),Z1197,Z1197⟩,⟨(R (R (R Z2082 u72 72) u100 100) u120 120),Z6764,(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R (R Z2082 u72 72) u100 100) u120 120)⟩,⟨(R u121 Z2963 121),Z7346,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u90 Z472 90),Z4443,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5244 u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2345 u125 125),Z6885,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3373,Z7571,Z3373,Z3373⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4760 u20 20) u76 76) u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1724,Z5559,Z1724,Z1724⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7010,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3616,(R (R Z7736 u28 28) u31 31),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1046 u53 53),(R Z4995 u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1968,Z6209,Z1968,Z1968⟩,⟨(R u117 Z2764 117),Z7240,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4163 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5138 u20 20) u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2145,Z6791,Z2145,Z2145⟩,⟨(R u121 Z3059 121),Z7378,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u107 Z538 107),Z4528,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1591,Z5275,Z1591,Z1591⟩,⟨(R u126 Z2382 126),Z6910,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3424,(R Z7604 u31 31),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4841 u76 76) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1764 u100 100),(R Z5614 u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u82 Z2590 82),Z7055,(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3658,(R Z7760 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3914,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1098 u18 18),Z5042,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u7 Z1995 7),(R Z6721 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2815 126),Z7267,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4211,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R (R Z5169 u20 20) u84 84) u120 120),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R (R Z6839 u28 28) u31 31),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7443,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z629,Z4627,Z629,Z629⟩,⟨Z1640,(R Z5446 u100 100),Z1640,Z1640⟩,⟨Z2429,Z6933,Z2429,Z2429⟩,⟨Z3472,(R Z7647 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z783,(R (R Z4908 u20 20) u84 84),Z783,Z783⟩,⟨Z1821,(R Z5666 u100 100),Z1821,Z1821⟩,⟨Z2640,Z7101,Z2640,Z2640⟩,⟨Z3712,(R Z7786 u31 31),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z194,(R Z4026 u76 76),Z194,Z194⟩,⟨(R u7 Z1139 7),(R (R Z5094 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2036,Z6742,Z2036,Z2036⟩,⟨(R Z2899 u64 64),(R Z7298 u31 31),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4339,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1393,Z5215,Z1393,Z1393⟩,⟨Z2299,Z6860,Z2299,Z2299⟩,⟨Z3322,Z7463,Z3322,Z3322⟩⟩,⟨⟨Z663,(R Z4724 u120 120),Z663,Z663⟩,⟨(R u1 Z1674 1),Z5511,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u108 Z2486 108),Z6979,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3546,(R Z7699 u31 31),Z3546,Z3546⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z4929,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R Z1897 u53 53),(R (R Z5699 u100 100) u120 120),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2661,Z7147,Z2661,Z2661⟩,⟨Z3776,Z7821,Z3776,Z3776⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33944 ok33944)
