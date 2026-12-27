import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s29896 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026906486007955484) (lf 7231871362397781671968) (lf 57349)) (node (lf 15369281699) (lf 810733703289798684) (lf 15369281699) (lf 15369281699)) (node (lf 8486466157489704943750) (lf 1035951066443415610) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2007251) (lf 134703463465030) (lf 2007251) (lf 2007251))) (node (node (lf 1269899) (lf 1035926879402246196) (lf 1071965575314260038) (lf 1269899)) (node (lf 26941055082509) (lf 8412535047308448284716) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698602707) (lf 8486529206778466173004) (lf 14698602707) (lf 14698602707)) (node (lf 3187075) (lf 855771899257683976) (lf 3187075) (lf 3187075))) (node (node (lf 14161207443) (lf 981890280943468608) (lf 14161207443) (lf 14161207443)) (node (lf 169328347856916) (lf 819754096684089396) (lf 169328347856916) (lf 169328347856916)) (node (lf 9224371956382669815962) (lf 9150621011627589025888) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3424565) (lf 7305631306099873546252) (lf 3424565) (lf 3424565))) (node (node (lf 88521223397525) (lf 1008926172358901850) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691421857) (lf 8043645207327418089526) (lf 106115691421857) (lf 106115691421857)) (node (lf 134155788370084) (lf 134702523662358) (lf 134155788370084) (lf 134155788370084)) (node (lf 3391845) (lf 891817189756682260) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1335431) (lf 819749693805658123) (lf 8191237162221244547104) (lf 1335431)) (node (lf 56628540137507) (lf 864776898818342940) (lf 56628540137507) (lf 56628540137507)) (node (lf 981896882577490058) (lf 918839884214009920) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007221) (lf 16845881448) (lf 2007221) (lf 2007221))) (node (node (lf 112711552966797) (lf 954863185621057590) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719399) (lf 8486367059599694495788) (lf 3288719399) (lf 3288719399)) (node (lf 121510330671253) (lf 8265123246295321624660) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178765) (lf 855780695350837256) (lf 3178765) (lf 3178765))) (node (node (lf 117110136348821) (lf 963882479503720524) (lf 117110136348821) (lf 117110136348821)) (node (lf 1396180759362289686) (lf 7822338320538517733428) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 69825498701903) (lf 1130485978969063432) (lf 69825498701903) (lf 69825498701903)) (node (lf 3440961) (lf 101164465651724) (lf 3440961) (lf 3440961))) (node (node (lf 2214846491) (lf 1035951068658057312) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 954863183674900534) (lf 5033746499) (lf 5033746499)) (node (lf 131407143297191) (lf 1130514567479771162) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506547) (lf 6125057705276382412822) (lf 3506547) (lf 3506547)))) (node (node (node (lf 4630618117) (lf 1035922479140667403) (lf 909828290939273254) (lf 4630618117)) (node (lf 11208532105) (lf 9150566931048665137180) (lf 11208532105) (lf 11208532105)) (node (lf 120960037978252) (lf 981890278997311552) (lf 120960037978252) (lf 120960037978252)) (node (lf 16577781943) (lf 8190984947447971807240) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695883) (lf 105562176487482) (lf 1695883) (lf 1695883)) (node (lf 35737416622125) (lf 954857686116761644) (lf 35737416622125) (lf 35737416622125)) (node (lf 16577650887) (lf 981902373625217110) (lf 16577650887) (lf 16577650887)) (node (lf 3522841) (lf 8781650052977196253192) (lf 3522841) (lf 3522841))) (node (node (lf 100065692762246) (lf 981901276059746388) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115288719541) (lf 8412679166894570913844) (lf 106115288719541) (lf 106115288719541)) (node (lf 123160269340878) (lf 134699301863432) (lf 123160269340878) (lf 123160269340878)) (node (lf 3244363) (lf 5903651739295679725588) (lf 3244363) (lf 3244363))) (node (node (lf 106113677893777) (lf 125353386295396) (lf 106113677893777) (lf 106113677893777)) (node (lf 11953940565910645915652) (lf 1026920779055136822) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 876645) (lf 134700912476192) (lf 876645) (lf 876645)) (node (lf 3506559) (lf 1071957876451164182) (lf 3506559) (lf 3506559)))) (node (node (node (lf 319495) (lf 864790093830291508) (lf 104465954062378) (lf 319495)) (node (lf 58827831894059) (lf 7084360466799689891884) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714439) (lf 8412670172889455689804) (lf 16040714439) (lf 16040714439)) (node (lf 2105565) (lf 828744803935240200) (lf 2105565) (lf 2105565))) (node (node (lf 9731940489) (lf 126450682773515) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 1026915280154820652) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 1117010363788755030) (lf 1794139) (lf 1794139)) (node (lf 3227941) (lf 8781316788803793485836) (lf 3227941) (lf 3227941))) (node (node (lf 120407060603027) (lf 981902375571374166) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559213) (lf 9150611980239078457396) (lf 12953559213) (lf 12953559213)) (node (lf 6913024035) (lf 1103469879568367636) (lf 6913024035) (lf 6913024035)) (node (lf 3539287) (lf 720657309608706068) (lf 3539287) (lf 3539287))) (node (node (lf 3422904355) (lf 136347898544139) (lf 3422904355) (lf 3422904355)) (node (lf 125907840311429) (lf 112157300195386) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407076245678) (lf 1103492970520854566) (lf 131407076245678) (lf 131407076245678)) (node (lf 85770967138332) (lf 6272631660065350516762) (lf 85770967138332) (lf 85770967138332))))) (node (node (node (node (lf 548869) (lf 1035913683047514123) (lf 747685506053357600) (lf 548869)) (node (lf 12148121765) (lf 8043600157037493141532) (lf 12148121765) (lf 12148121765)) (node (lf 1613961) (lf 125351439925306) (lf 1613961) (lf 1613961)) (node (lf 2023635) (lf 16443179088) (lf 2023635) (lf 2023635))) (node (node (lf 42333143965709) (lf 1116991671687872519) (lf 122058139566174) (lf 42333143965709)) (node (lf 97318390292645) (lf 918828887084318764) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 1035940071595622476) (lf 14698569875) (lf 14698569875)) (node (lf 3318163) (lf 720650714149552136) (lf 3318163) (lf 3318163))) (node (node (lf 1220629) (lf 1026926277217255488) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 1026919677798334516) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832853149) (lf 1117015861346893920) (lf 14832853149) (lf 14832853149)) (node (lf 3408183) (lf 7305649320498383061004) (lf 3408183) (lf 3408183))) (node (node (lf 121506572230797) (lf 1026940571136852058) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197744801) (lf 864791191127326774) (lf 141300197744801) (lf 141300197744801)) (node (lf 57731273482279) (lf 1130514567211335702) (lf 57731273482279) (lf 57731273482279)) (node (lf 3342697) (lf 999880488116797460) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1597579) (lf 864785690750451723) (lf 828753601907441700) (lf 1597579)) (node (lf 10847144912192639614982) (lf 918820094346887196) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535388921869) (lf 8486457142587358347328) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147479) (lf 1103512763877933126) (lf 8121147479) (lf 8121147479))) (node (node (lf 7527046286980976582794) (lf 981884783653765174) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 8043699245025388494892) (lf 7449468967) (lf 7449468967)) (node (lf 47834326425623) (lf 1008922871877861460) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326221) (lf 999900281473581064) (lf 3326221) (lf 3326221))) (node (node (lf 954862087519248530) (lf 1026932871938015243) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015777091735) (lf 8412634130898297126964) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825364451359) (lf 1103473177297993736) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178821) (lf 8191246158425383026700) (lf 3178821) (lf 3178821))) (node (node (lf 6375596059) (lf 123154631311456) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 8412679167994082541622) (lf 15235326147) (lf 15235326147)) (node (lf 1071983720075411622) (lf 1103472079396962336) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3424633) (lf 855775198732140566) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10000343173) (lf 1116987273641295883) (lf 1071957877524906022) (lf 10000343173)) (node (lf 12416589989) (lf 9150593952646429409308) (lf 12416589989) (lf 12416589989)) (node (lf 6376005711) (lf 1008911876761583680) (lf 6376005711) (lf 6376005711)) (node (lf 206716307161192) (lf 6272559592575707807752) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 927837190414745734) (lf 116557292929082) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1369129474381430800) (lf 8412679162496524402732) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 9076798001593970114710) (lf 8486511197877514797142) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277083) (lf 6051198665889813790732) (lf 3277083) (lf 3277083))) (node (node (lf 2214780949) (lf 1008922874092453972) (lf 2214780949) (lf 2214780949)) (node (lf 136902151184567) (lf 8265123228703135580212) (lf 136902151184567) (lf 136902151184567)) (node (lf 193520556818512) (lf 1103512759717183496) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244369) (lf 6493947549655459119124) (lf 3244369) (lf 3244369))) (node (node (lf 105563922071696) (lf 1117019160485757030) (lf 105563922071696) (lf 105563922071696)) (node (lf 15369543875) (lf 100064014712886) (lf 15369543875) (lf 15369543875)) (node (lf 827437) (lf 1103473179177041956) (lf 827437) (lf 827437)) (node (lf 117656804573195) (lf 8191246163922941165590) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 1368199) (lf 954862086377865268) (lf 1071961176328224810) (lf 1368199)) (node (lf 783720904639398026) (lf 8043591158634331406380) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1513262256791076880) (lf 8265105227498765598796) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1810621) (lf 7453160220494521352200) (lf 1810621) (lf 1810621))) (node (node (lf 11879456905) (lf 136348502523962) (lf 11879456905) (lf 11879456905)) (node (lf 3557187603) (lf 9150620983040286703660) (lf 3557187603) (lf 3557187603)) (node (lf 1558297154224209946) (lf 1008926171754922074) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260711) (lf 7305586270103599759372) (lf 3260711) (lf 3260711))) (node (node (lf 981870491076804746) (lf 1008923973604081750) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12684992669) (lf 1116991671688314932) (lf 12684992669) (lf 12684992669)) (node (lf 15369789603) (lf 134702926299156) (lf 15369789603) (lf 15369789603)) (node (lf 3490139) (lf 828753600833699860) (lf 3490139) (lf 3490139))) (node (node (lf 15235063971) (lf 7527046286976412385308) (lf 15235063971) (lf 15235063971)) (node (lf 56630687883331) (lf 1008922871206674490) (lf 56630687883331) (lf 56630687883331)) (node (lf 1949872) (lf 1103512761730449446) (lf 1949872) (lf 1949872)) (node (lf 864776899690758172) (lf 7305658335394219212826) (lf 864776899690758172) (lf 864776899690758172))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116978477548142603) (lf 999900283084193824) (lf 77978150488493595035746308)) (node (lf 15369412773) (lf 981870486714007580) (lf 15369412773) (lf 15369412773)) (node (lf 99739700883462732043010058) (lf 126452293746746) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056371) (lf 16845832296) (lf 2056371) (lf 2056371))) (node (node (lf 81000833945388945089052676) (lf 98965107228724) (lf 122058542219358) (lf 81000833945388945089052676)) (node (lf 103915460010125) (lf 94565114003500) (lf 103915460010125) (lf 103915460010125)) (node (lf 186922681647124) (lf 112158642618444) (lf 186922681647124) (lf 186922681647124)) (node (lf 3547567) (lf 7305658325498614562824) (lf 3547567) (lf 3547567))) (node (node (lf 5704425477) (lf 105560230330379) (lf 5704425477) (lf 5704425477)) (node (lf 9002839869819446395028) (lf 7896071253637961613364) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832804045) (lf 1117018060370149476) (lf 14832804045) (lf 14832804045)) (node (lf 3391803) (lf 8191102043237306908684) (lf 3391803) (lf 3391803))) (node (node (lf 103914654638221) (lf 1117012562409111563) (lf 103914654638221) (lf 103914654638221)) (node (lf 141300197695649) (lf 8412634131997808754742) (lf 141300197695649) (lf 141300197695649)) (node (lf 56631493189671) (lf 1130493676758532122) (lf 56631493189671) (lf 56631493189671)) (node (lf 3162479) (lf 6125039690877872898070) (lf 3162479) (lf 3162479)))) (node (node (node (lf 7158066364012550996100) (lf 918828887084204043) (lf 828755801064947750) (lf 7158066364012550996100)) (node (lf 15503515811) (lf 9150539909450900865052) (lf 15503515811) (lf 15503515811)) (node (lf 5436448781) (lf 8043744292016778559552) (lf 5436448781) (lf 5436448781)) (node (lf 8523800631) (lf 16442523728) (lf 8523800631) (lf 8523800631))) (node (node (lf 647199) (lf 1026920777309929483) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 918828889097732140) (lf 16040468655) (lf 16040468655)) (node (lf 12618104422856248672278) (lf 1026937270387376212) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260687) (lf 999903580008464392) (lf 3260687) (lf 3260687))) (node (node (lf 1237015) (lf 1117004866834595916) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 7896161325630509187124) (lf 105015642742935) (lf 105015642742935)) (node (lf 105785658228184424664121374) (lf 134702523547656) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162439) (lf 6124994653782087483412) (lf 3162439) (lf 3162439))) (node (node (lf 4362346525) (lf 123154363039840) (lf 4362346525) (lf 4362346525)) (node (lf 15235375299) (lf 8265123229802647207990) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755045) (lf 1130500274231050272) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539321) (lf 8191102048734865047574) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11074117765) (lf 819754097288069172) (lf 7453376409769309945894) (lf 11074117765)) (node (lf 828759099600830600) (lf 9150611967044938924060) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7449731147) (lf 1026926275271098432) (lf 7449731147) (lf 7449731147)) (node (lf 16712130745) (lf 666607517010395144) (lf 16712130745) (lf 16712130745))) (node (node (lf 3288473613) (lf 117657073008698) (lf 3288473613) (lf 3288473613)) (node (lf 12953460911) (lf 8265123224305089069100) (lf 12953460911) (lf 12953460911)) (node (lf 1843415) (lf 8486529212276024311894) (lf 1843415) (lf 1843415)) (node (lf 3391773) (lf 828743704692031500) (lf 3391773) (lf 3391773))) (node (node (lf 153933775552532) (lf 1035944469373550603) (lf 153933775552532) (lf 153933775552532)) (node (lf 16711622837) (lf 981883683269722164) (lf 16711622837) (lf 16711622837)) (node (lf 17248821471) (lf 1103469879031496716) (lf 17248821471) (lf 17248821471)) (node (lf 3391829) (lf 6051252713483388846100) (lf 3391829) (lf 3391829))) (node (node (lf 123158188531856) (lf 126452293746699) (lf 123158188531856) (lf 123158188531856)) (node (lf 14295867589) (lf 1035933474257109050) (lf 14295867589) (lf 14295867589)) (node (lf 69826438324327) (lf 134701181108260) (lf 69826438324327) (lf 69826438324327)) (node (lf 774704906874748956) (lf 6051252716781923729434) (lf 774704906874748956) (lf 774704906874748956)))) (node (node (node (lf 1122437) (lf 981883680853491723) (lf 111063426596938) (lf 1122437)) (node (lf 95668988559498) (lf 9150395803058917769260) (lf 95668988559498) (lf 95668988559498)) (node (lf 6107603027) (lf 963882478899740748) (lf 6107603027) (lf 6107603027)) (node (lf 210015244697694) (lf 8781325793804024987656) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 1812111379) (lf 8456192011) (lf 1812111379) (lf 1812111379)) (node (lf 3959840787) (lf 1116987274044571692) (lf 3959840787) (lf 3959840787)) (node (lf 122610245066955) (lf 1035947769519194202) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326251) (lf 6272586616372495335436) (lf 3326251) (lf 3326251))) (node (node (lf 18143888236557) (lf 117654858416139) (lf 18143888236557) (lf 18143888236557)) (node (lf 12886466734) (lf 963870381587251254) (lf 12886466734) (lf 12886466734)) (node (lf 1876069) (lf 1103466581167652886) (lf 1876069) (lf 1876069)) (node (lf 3277151) (lf 747678908983590932) (lf 3277151) (lf 3277151))) (node (node (lf 1351717) (lf 774704904928591900) (lf 1351717) (lf 1351717)) (node (lf 12027736550504854511622) (lf 1026938369496236090) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 974931) (lf 138000118448170) (lf 974931) (lf 974931)) (node (lf 963856091224653852) (lf 101165405372442) (lf 963856091224653852) (lf 963856091224653852))))) (node (node (node (node (lf 1335429) (lf 85771236130844) (lf 891817190561988640) (lf 1335429)) (node (lf 125905692565637) (lf 8043645193033766928412) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410282221763) (lf 8043699256020504772672) (lf 120410282221763) (lf 120410282221763)) (node (lf 9224480056518695862450) (lf 138002266832970) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112711552868493) (lf 864791193073483830) (lf 999907975907491910) (lf 112711552868493)) (node (lf 846771849111306380) (lf 7896071249239915102252) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14295916741) (lf 8412679184486756958292) (lf 14295916741) (lf 14295916741)) (node (lf 3227913) (lf 7231889363602151653384) (lf 3227913) (lf 3227913))) (node (node (lf 117108525670547) (lf 1116998270033264704) (lf 117108525670547) (lf 117108525670547)) (node (lf 30239992635415) (lf 8486367063997741006900) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332690034775) (lf 136347898544234) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522875) (lf 104465953816588) (lf 3522875) (lf 3522875))) (node (node (lf 8117414157133615939732) (lf 1026943867054456839) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9445602263833815416992) (lf 7896161326730020814902) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 131407143526567) (lf 138001058578458) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342703) (lf 7305631311597431685142) (lf 3342703) (lf 3342703)))) (node (node (node (lf 2483101701) (lf 981879282806915079) (lf 828759099599880230) (lf 2483101701)) (node (lf 127005875364007) (lf 8486466129995403804700) (lf 127005875364007) (lf 127005875364007)) (node (lf 120960038027460) (lf 9150548936441364922432) (lf 120960038027460) (lf 120960038027460)) (node (lf 16712130791) (lf 5534653800828964536328) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187975) (lf 1116992772206690358) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 8043735273822407524396) (lf 12819226791) (lf 12819226791)) (node (lf 14430134423) (lf 1117009263874359380) (lf 14430134423) (lf 14430134423)) (node (lf 3277079) (lf 891787498379329544) (lf 3277079) (lf 3277079))) (node (node (lf 5838725143) (lf 112158642372619) (lf 5838725143) (lf 5838725143)) (node (lf 9076653869361651925142) (lf 9150539922645040398388) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245099727) (lf 1103490769484300296) (lf 122610245099727) (lf 122610245099727)) (node (lf 3293511) (lf 7305586274501646270484) (lf 3293511) (lf 3293511))) (node (node (lf 4362346513) (lf 1117018059967332359) (lf 4362346513) (lf 4362346513)) (node (lf 55531042086981) (lf 1008906380545622070) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449960491) (lf 138001461280800) (lf 7449960491) (lf 7449960491)) (node (lf 3359103) (lf 104465953898518) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221798021) (lf 98959939239947) (lf 909818391173873702) (lf 13221798021)) (node (lf 101166882275464) (lf 1116978477548781596) (lf 101166882275464) (lf 101166882275464)) (node (lf 13893198023) (lf 9150620994035402981440) (lf 13893198023) (lf 13893198023)) (node (lf 2105595) (lf 5903633718300100444168) (lf 2105595) (lf 2105595))) (node (node (lf 5435957257) (lf 123154362794042) (lf 5435957257) (lf 5435957257)) (node (lf 11879686289) (lf 8412724198492798189612) (lf 11879686289) (lf 11879686289)) (node (lf 16711950549) (lf 1035945569153761366) (lf 16711950549) (lf 16711950549)) (node (lf 3522845) (lf 7453151215494289850380) (lf 3522845) (lf 3522845))) (node (node (lf 1269787) (lf 1117009263874179083) (lf 1269787) (lf 1269787)) (node (lf 172627285393434) (lf 9150593965840568942644) (lf 172627285393434) (lf 172627285393434)) (node (lf 1153045214564941984) (lf 1130514566540247052) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3359063) (lf 828750302298767380) (lf 3359063) (lf 3359063))) (node (node (lf 3422855203) (lf 9060728938) (lf 3422855203) (lf 3422855203)) (node (lf 14295801989) (lf 981896874993221690) (lf 14295801989) (lf 14295801989)) (node (lf 13503516619794991923246) (lf 134702523793446) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 810733698323546123) (lf 855771900465643546) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 221195) (lf 1008905279020367883) (lf 909834889216999492) (lf 221195)) (node (lf 3288703019) (lf 7527091331768779194412) (lf 3288703019) (lf 3288703019)) (node (lf 14430150867) (lf 981896877409255500) (lf 14430150867) (lf 14430150867)) (node (lf 2105569) (lf 7305604282303086018568) (lf 2105569) (lf 2105569))) (node (node (lf 12013707411) (lf 954868679756480523) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 8043600170231632674868) (lf 12282388643) (lf 12282388643)) (node (lf 9224371956933029675210) (lf 8486529217773582450784) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309873) (lf 7453178237092054122508) (lf 3309873) (lf 3309873))) (node (node (lf 1279039888305635348) (lf 117656804900950) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 21475369008) (lf 100062672142390) (lf 21475369008) (lf 21475369008)) (node (lf 6778560549) (lf 1103473178237517846) (lf 6778560549) (lf 6778560549)) (node (lf 3440993) (lf 891813891221798932) (lf 3440993) (lf 3440993))) (node (node (lf 10773348923200854310916) (lf 8264952078723155656732) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503843527) (lf 119853881704506) (lf 15503843527) (lf 15503843527)) (node (lf 1666396739890462770) (lf 138001461411888) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 981870490002604060) (lf 738678305187987488) (lf 981870490002604060) (lf 981870490002604060)))))) (node (node (node (node (node (lf 90117) (lf 1026906483658555403) (lf 7305658338692754096160) (lf 90117)) (node (lf 99517413499043) (lf 7084369465202851627036) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630405) (lf 123152416636986) (lf 1630405) (lf 1630405)) (node (lf 2007219) (lf 138001998348358) (lf 2007219) (lf 2007219))) (node (node (lf 1400971) (lf 1035926877187244043) (lf 111063023091786) (lf 1400971)) (node (lf 3288703013) (lf 8486322023603420708908) (lf 3288703013) (lf 3288703013)) (node (lf 14430134467) (lf 1026932872340865100) (lf 14430134467) (lf 14430134467)) (node (lf 3195139) (lf 7305631303900850290696) (lf 3195139) (lf 3195139))) (node (node (lf 12013756563) (lf 981890277923356683) (lf 12013756563) (lf 12013756563)) (node (lf 1387137825643986964) (lf 864790088797077556) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101305051) (lf 1035951068054077536) (lf 15101305051) (lf 15101305051)) (node (lf 3506485) (lf 7453205258689818394636) (lf 3506485) (lf 3506485))) (node (node (lf 88521223397517) (lf 1008926169741606923) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691389105) (lf 8265006136212335362102) (lf 106115691389105) (lf 106115691389105)) (node (lf 1099004218327990436) (lf 138001058545686) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457383) (lf 8191246162823429537812) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597575) (lf 819749699509993516) (lf 891800692518862880) (lf 1597575)) (node (lf 56628540203047) (lf 8412634117704157593628) (lf 56628540203047) (lf 56628540203047)) (node (lf 981897982089117834) (lf 9150503900445091135552) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023543) (lf 1130514570432561222) (lf 2023543) (lf 2023543))) (node (node (lf 6346382602072256233604) (lf 954863182198259723) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449485359) (lf 864785693569187884) (lf 7449485359) (lf 7449485359)) (node (lf 9003002017000365523092) (lf 8412697198885266473044) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195149) (lf 104465953783816) (lf 3195149) (lf 3195149))) (node (node (lf 117110136283269) (lf 963882479772155980) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512780695877238806) (lf 7896125296833490157620) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701855) (lf 1130488177992351752) (lf 69825498701855) (lf 69825498701855)) (node (lf 3506497) (lf 101164465848332) (lf 3506497) (lf 3506497))) (node (node (lf 2214846487) (lf 1035951066443415563) (lf 2214846487) (lf 2214846487)) (node (lf 13356277955) (lf 954863185017077814) (lf 13356277955) (lf 13356277955)) (node (lf 135805189808295) (lf 137999044706330) (lf 135805189808295) (lf 135805189808295)) (node (lf 3252619) (lf 7305649325995941199894) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483200005) (lf 1035922481624170540) (lf 101166210482214) (lf 2483200005)) (node (lf 12416589991) (lf 981870489130188828) (lf 12416589991) (lf 12416589991)) (node (lf 1695823) (lf 9150566950839874437184) (lf 1695823) (lf 1695823)) (node (lf 16577650871) (lf 5903624711100845686792) (lf 16577650871) (lf 16577650871))) (node (node (lf 1433735) (lf 105557411708939) (lf 1433735) (lf 1433735)) (node (lf 35737416605713) (lf 954857687458938924) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430036119) (lf 9150566962934502342742) (lf 14430036119) (lf 14430036119)) (node (lf 3162395) (lf 5534689831825006821388) (lf 3162395) (lf 3162395))) (node (node (lf 117657878806662) (lf 981901273039798283) (lf 117657878806662) (lf 117657878806662)) (node (lf 12416639157) (lf 8486466143189543338036) (lf 12416639157) (lf 12416639157)) (node (lf 122610177982670) (lf 1130525561388253192) (lf 122610177982670) (lf 122610177982670)) (node (lf 3342667) (lf 6051225691885624573972) (lf 3342667) (lf 3342667))) (node (node (lf 123705863938193) (lf 125352782102539) (lf 123705863938193) (lf 123705863938193)) (node (lf 11953940565911115702276) (lf 1035927976967716918) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 876621) (lf 137999447359520) (lf 876621) (lf 876621)) (node (lf 3539327) (lf 891817189890899990) (lf 3539327) (lf 3539327)))) (node (node (node (lf 581639) (lf 918833289358835764) (lf 101166479114282) (lf 581639)) (node (lf 58827831861283) (lf 7527082324569524437036) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040845519) (lf 954875278302806092) (lf 16040845519) (lf 16040845519)) (node (lf 2105533) (lf 855766401699463176) (lf 2105533) (lf 2105533))) (node (node (lf 10805715085) (lf 126453166161978) (lf 10805715085) (lf 10805715085)) (node (lf 3691421747) (lf 9150611975841031946284) (lf 3691421747) (lf 3691421747)) (node (lf 52232909840411) (lf 8412724223781565628506) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162407) (lf 5682272791614206427148) (lf 3162407) (lf 3162407))) (node (node (lf 85772310036618) (lf 981902372551442443) (lf 85772310036618) (lf 85772310036618)) (node (lf 12953559197) (lf 1026919679543509044) (lf 12953559197) (lf 12953559197)) (node (lf 7181459523) (lf 1130491477332590612) (lf 7181459523) (lf 7181459523)) (node (lf 3359067) (lf 8191075026037589147668) (lf 3359067) (lf 3359067))) (node (node (lf 11208532131) (lf 136348771008632) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182341) (lf 1117004865827602490) (lf 125908377182341) (lf 125908377182341)) (node (lf 17248936113) (lf 1130514568285077542) (lf 17248936113) (lf 17248936113)) (node (lf 85765799510027) (lf 6493992588950267789338) (lf 85765799510027) (lf 85765799510027))))) (node (node (node (node (lf 286731) (lf 85769020735499) (lf 792721502327144480) (lf 286731)) (node (lf 11611185285) (lf 8264961085922410414108) (lf 11611185285) (lf 11611185285)) (node (lf 13289160840) (lf 1117018059967332410) (lf 13289160840) (lf 13289160840)) (node (lf 2023603) (lf 16845832272) (lf 2023603) (lf 2023603))) (node (node (lf 42333143932933) (lf 1116991672695062580) (lf 130854232637544) (lf 42333143932933)) (node (lf 97318390292621) (lf 981879282807029804) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 9150621000632472748108) (lf 1744981) (lf 1744981)) (node (lf 3326211) (lf 855774098280972296) (lf 3326211) (lf 3326211))) (node (node (lf 5704425491) (lf 1026926274868150283) (lf 5704425491) (lf 5704425491)) (node (lf 103915996881045) (lf 1116991671687921716) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101305045) (lf 1035953267077333092) (lf 15101305045) (lf 15101305045)) (node (lf 3424567) (lf 828753600296828940) (lf 3424567) (lf 3424567))) (node (node (lf 88521223348365) (lf 1035947767908483083) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557171361) (lf 864791192469504054) (lf 106115557171361) (lf 106115557171361)) (node (lf 61029942616135) (lf 1130525562327777302) (lf 61029942616135) (lf 61029942616135)) (node (lf 3441003) (lf 6272586621870053474326) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1335443) (lf 864785695783780396) (lf 855775199671664676) (lf 1335443)) (node (lf 10847144912193109417990) (lf 8043735265026314502172) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 42336231399437) (lf 954868681233039424) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147447) (lf 1130534361642156102) (lf 8121147447) (lf 8121147447))) (node (node (lf 7527046286980775231620) (lf 1008906381149601846) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702699) (lf 8265060173910305767468) (lf 11879702699) (lf 11879702699)) (node (lf 52232641372183) (lf 9150593983432754987092) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162383) (lf 1071957875511640072) (lf 3162383) (lf 3162383))) (node (node (lf 954862087049461892) (lf 1035940071326973963) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802505339063) (lf 918833287144243252) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825364418639) (lf 1130494775062216712) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195205) (lf 909804097522712588) (lf 3195205) (lf 3195205))) (node (node (lf 6375596055) (lf 1117015861950873696) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 8486466144289054965814) (lf 13624729795) (lf 13624729795)) (node (lf 1108012517094375590) (lf 1103473178908606496) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3449251) (lf 7231871356900223533078) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 1116987274916986924) (lf 891817190964641830) (lf 11074084997)) (node (lf 11879620745) (lf 1008892086894460956) (lf 11879620745) (lf 11879620745)) (node (lf 7449747535) (lf 9150593972437638709312) (lf 7449747535) (lf 7449747535)) (node (lf 206716307161192) (lf 828743704423596040) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1187857) (lf 116553870163979) (lf 1187857) (lf 1187857)) (node (lf 1369129474381414416) (lf 8486466138791496826924) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 15101255893) (lf 1008923971389489238) (lf 15101255893) (lf 15101255893)) (node (lf 3293467) (lf 6124985642184786214924) (lf 3293467) (lf 3293467))) (node (node (lf 1543675913) (lf 1026937272333533268) (lf 1543675913) (lf 1543675913)) (node (lf 16711622839) (lf 8412697181293080428596) (lf 16711622839) (lf 16711622839)) (node (lf 193520556818464) (lf 1103463281961631756) (lf 193520556818464) (lf 193520556818464)) (node (lf 3260753) (lf 855768601528057876) (lf 3260753) (lf 3260753))) (node (node (lf 123156108116112) (lf 1117019159478976523) (lf 123156108116112) (lf 123156108116112)) (node (lf 117111747289283) (lf 963875879145439290) (lf 117111747289283) (lf 117111747289283)) (node (lf 630829) (lf 134702523777060) (lf 630829) (lf 630829)) (node (lf 123154362793995) (lf 891795196571336726) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 1630343) (lf 963869285364187188) (lf 8781541985277836836906) (lf 1630343)) (node (lf 783720904639398026) (lf 8264952087519248678956) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1513262256791060496) (lf 8412679180088710447180) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 1153058959936684220) (lf 675614716265152520) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 11879587985) (lf 136347495383051) (lf 11879587985) (lf 11879587985)) (node (lf 3959873587) (lf 1035922480751755308) (lf 3959873587) (lf 3959873587)) (node (lf 1558295504352788506) (lf 1026940568922259546) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309863) (lf 675616916899020812) (lf 3309863) (lf 3309863))) (node (node (lf 119857170497674) (lf 1026938371845161046) (lf 119857170497674) (lf 119857170497674)) (node (lf 864795044384964764) (lf 98964503085108) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15504007363) (lf 138001461182484) (lf 15504007363) (lf 15504007363)) (node (lf 3539291) (lf 855775198597922836) (lf 3539291) (lf 3539291))) (node (node (lf 11476983971) (lf 7822194192156302082076) (lf 11476983971) (lf 11476983971)) (node (lf 56630687948871) (lf 116555346772026) (lf 56630687948871) (lf 56630687948871)) (node (lf 17181819056) (lf 138001461362730) (lf 17181819056) (lf 17181819056)) (node (lf 918820095219302428) (lf 8191102050933888303130) (lf 918820095219302428) (lf 918820095219302428))))) (node (node (node (node (lf 1106053) (lf 1116978478823964700) (lf 101165808025632) (lf 1106053)) (node (lf 15369281669) (lf 1008892084880883740) (lf 15369281669) (lf 15369281669)) (node (lf 99740291179273090748661770) (lf 136347495776314) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859795) (lf 134706147819630) (lf 1859795) (lf 1859795))) (node (node (lf 81000834017446539126980612) (lf 98964502642699) (lf 1071978769856446558) (lf 81000834017446539126980612)) (node (lf 846773498580123812) (lf 1116987273641410604) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1531270608053633044) (lf 1117004866230616140) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3383707) (lf 747672310303211528) (lf 3383707) (lf 3383707))) (node (node (lf 5704687637) (lf 105562445267008) (lf 5704687637) (lf 5704687637)) (node (lf 9002857884217955877012) (lf 8043645206227906461748) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832803997) (lf 1117019159479009382) (lf 14832803997) (lf 14832803997)) (node (lf 3440955) (lf 855777397084340236) (lf 3440955) (lf 3440955))) (node (node (lf 121506840682637) (lf 1117012563684425818) (lf 121506840682637) (lf 121506840682637)) (node (lf 141300197630113) (lf 918834386655871030) (lf 141300197630113) (lf 141300197630113)) (node (lf 61029808136231) (lf 1130494776270176282) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244399) (lf 6272613643467817746454) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1089541) (lf 918828891312324652) (lf 855777398829170726) (lf 1089541)) (node (lf 12282355879) (lf 8043744272225569259548) (lf 12282355879) (lf 12282355879)) (node (lf 121509793849541) (lf 8412679173491640680512) (lf 121509793849541) (lf 121509793849541)) (node (lf 7986798679) (lf 134706147213392) (lf 7986798679) (lf 7986798679))) (node (node (lf 647215) (lf 1035927978913873974) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 9150503889449974857772) (lf 11745452199) (lf 11745452199)) (node (lf 12618104419007622332438) (lf 9150611997831264501844) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293455) (lf 1071961174046523400) (lf 3293455) (lf 3293455))) (node (node (lf 3691175955) (lf 1117004865827602443) (lf 3691175955) (lf 3691175955)) (node (lf 135802505322647) (lf 8265096207105371308084) (lf 135802505322647) (lf 135802505322647)) (node (lf 105785658228184424395685918) (lf 138001058430984) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211591) (lf 6493929535256949604372) (lf 3211591) (lf 3211591))) (node (node (lf 6509830173) (lf 123153758814219) (lf 6509830173) (lf 6509830173)) (node (lf 8338874188302428700867) (lf 8412697182392592056374) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 197919140266084) (lf 134702523744288) (lf 197919140266084) (lf 197919140266084)) (node (lf 3187075) (lf 7453250300183650320406) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 819754091852234763) (lf 891803991053746214) (lf 13221601413)) (node (lf 101166882275492) (lf 1026906485403975708) (lf 101166882275492) (lf 101166882275492)) (node (lf 6375989319) (lf 9150611986836148224064) (lf 6375989319) (lf 6375989319)) (node (lf 17249018041) (lf 8191020976244990836744) (lf 17249018041) (lf 17249018041))) (node (node (lf 5435957261) (lf 119855827861562) (lf 5435957261) (lf 5435957261)) (node (lf 12953460909) (lf 981879283881033772) (lf 12953460909) (lf 12953460909)) (node (lf 16711950551) (lf 1026938369899003990) (lf 16711950551) (lf 16711950551)) (node (lf 3440925) (lf 855765302456254476) (lf 3440925) (lf 3440925))) (node (node (lf 153933104447496) (lf 116555346771979) (lf 153933104447496) (lf 153933104447496)) (node (lf 16711688377) (lf 8412724202890844700724) (lf 16711688377) (lf 16711688377)) (node (lf 15101321377) (lf 1130496974353940492) (lf 15101321377) (lf 15101321377)) (node (lf 3424597) (lf 6125039689778361270292) (lf 3424597) (lf 3424597))) (node (node (lf 1335331) (lf 136348502524010) (lf 1335331) (lf 1335331)) (node (lf 15369609413) (lf 105560230330426) (lf 15369609413) (lf 15369609413)) (node (lf 69826438324303) (lf 1103512761596231716) (lf 69826438324303) (lf 69826438324303)) (node (lf 774704900767711243) (lf 6272613645666841002010) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 1187977) (lf 981883684142137396) (lf 12752191568) (lf 1187977)) (node (lf 1417261) (lf 810742499382820908) (lf 1417261) (lf 1417261)) (node (lf 5704933443) (lf 8412697194487219961932) (lf 5704933443) (lf 5704933443)) (node (lf 2105593) (lf 6125012661583527231496) (lf 2105593) (lf 2105593))) (node (node (lf 1812127763) (lf 9329164346) (lf 1812127763) (lf 1812127763)) (node (lf 12282405043) (lf 7084369478396991160372) (lf 12282405043) (lf 12282405043)) (node (lf 122610245066907) (lf 1117012562409242714) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178801) (lf 828747003226963980) (lf 3178801) (lf 3178801))) (node (node (lf 15944730714125) (lf 117657073172566) (lf 15944730714125) (lf 15944730714125)) (node (lf 105565935550638) (lf 981884780365168694) (lf 105565935550638) (lf 105565935550638)) (node (lf 7047258181) (lf 1103469879702585366) (lf 7047258181) (lf 7047258181)) (node (lf 3318163) (lf 855777397621211156) (lf 3318163) (lf 3318163))) (node (node (lf 55528894275619) (lf 6715425576528734748700) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821735768159698950) (lf 117654858416186) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974899) (lf 1130525563669954602) (lf 974899) (lf 974899)) (node (lf 963856091493089308) (lf 891817190159335450) (lf 963856091493089308) (lf 963856091493089308))))) (node (node (node (node (lf 1597573) (lf 810742494416699403) (lf 999903581619077152) (lf 1597573)) (node (lf 125906229436549) (lf 8412580074508629049372) (lf 125906229436549) (lf 125906229436549)) (node (lf 8043708269824413548682) (lf 8265060184905422045248) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2040053) (lf 16845881424) (lf 2040053) (lf 2040053))) (node (node (lf 95118293049477) (lf 864791188308672523) (lf 1071967769371410506) (lf 95118293049477)) (node (lf 846773498580074636) (lf 8043645201829859950636) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14295916693) (lf 8486466160781729382484) (lf 14295916693) (lf 14295916693)) (node (lf 3260681) (lf 7305676339897124077576) (lf 3260681) (lf 3260681))) (node (node (lf 117110136283283) (lf 105562176995392) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633159703) (lf 864790091615698996) (lf 65424633159703) (lf 65424633159703)) (node (lf 69825498701915) (lf 1103458883646619656) (lf 69825498701915) (lf 69825498701915)) (node (lf 3350935) (lf 882806691430170636) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615939724) (lf 1026943869403299936) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1597507) (lf 8043735279319965663286) (lf 1597507) (lf 1597507)) (node (lf 127008828350631) (lf 138001461231642) (lf 127008828350631) (lf 127008828350631)) (node (lf 3482023) (lf 720658409120333846) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 981879286095626284) (lf 104465954029606) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 963856089278496796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713499443340) (lf 963875881829974080) (lf 112713499443340) (lf 112713499443340)) (node (lf 16712130775) (lf 5903588682303826657288) (lf 16712130775) (lf 16712130775))) (node (node (lf 1433745) (lf 1116992772475125814) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 8265096202707324796972) (lf 16040452263) (lf 16040452263)) (node (lf 14967038151) (lf 116556689129556) (lf 14967038151) (lf 14967038151)) (node (lf 3293463) (lf 8191246156226359771144) (lf 3293463) (lf 3293463))) (node (node (lf 5838921751) (lf 112159515197516) (lf 5838921751) (lf 5838921751)) (node (lf 9076626847213796245654) (lf 954862085505450036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008928926708973774) (lf 1130512367248523272) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3342663) (lf 675621313334919188) (lf 3342663) (lf 3342663))) (node (node (lf 6510092321) (lf 1117018060974129252) (lf 6510092321) (lf 6510092321)) (node (lf 46734412128261) (lf 8486529194683838267446) (lf 46734412128261) (lf 46734412128261)) (node (lf 7181262891) (lf 1103489671583268896) (lf 7181262891) (lf 7181262891)) (node (lf 3383707) (lf 891813891356016662) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 98965375107124) (lf 8781559997477323096102) (lf 1105927)) (node (lf 101166882259080) (lf 85770363551772) (lf 101166882259080) (lf 101166882259080)) (node (lf 14966972619) (lf 1035933475868033088) (lf 14966972619) (lf 14966972619)) (node (lf 2056413) (lf 6124994647185017716744) (lf 2056413) (lf 2056413))) (node (node (lf 3288604689) (lf 123154631229498) (lf 3288604689) (lf 3288604689)) (node (lf 1581233) (lf 1008900881645305900) (lf 1581233) (lf 1581233)) (node (lf 2040021) (lf 1035945570495938646) (lf 2040021) (lf 2040021)) (node (lf 3277089) (lf 666609716033650700) (lf 3277089) (lf 3277089))) (node (node (lf 50031738724379) (lf 1117009265149542484) (lf 50031738724379) (lf 50031738724379)) (node (lf 172627285327898) (lf 1008905281033994292) (lf 172627285327898) (lf 172627285327898)) (node (lf 1859683) (lf 134699570495500) (lf 1859683) (lf 1859683)) (node (lf 3408215) (lf 855771900062990356) (lf 3408215) (lf 3408215))) (node (node (lf 2886000675) (lf 8456585227) (lf 2886000675) (lf 2886000675)) (node (lf 15369543813) (lf 1008918473160097850) (lf 15369543813) (lf 15369543813)) (node (lf 13503584176538181550126) (lf 138001058676774) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 810733704162213916) (lf 7305631313796454940698) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 352267) (lf 1008905281906409524) (lf 107764488208452) (lf 352267)) (node (lf 24741897609229) (lf 7822239236948668891180) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698586323) (lf 8412724216084984234060) (lf 14698586323) (lf 14698586323)) (node (lf 2105537) (lf 8191047997842755108872) (lf 2105537) (lf 2105537))) (node (node (lf 14161191059) (lf 954868683447631936) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 8264961099116549947444) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029675162) (lf 1026943867457142880) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326257) (lf 6272613637970259607564) (lf 3326257) (lf 3326257))) (node (node (lf 1279039888305635340) (lf 117656200593419) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 21475368992) (lf 100064014319670) (lf 21475368992) (lf 21475368992)) (node (lf 13134550210374361710628) (lf 1103475377260806166) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3490145) (lf 101165002522644) (lf 3490145) (lf 3490145))) (node (node (lf 10773348927598900822020) (lf 8412526031313100505116) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15503909063) (lf 1117012562409111610) (lf 15503909063) (lf 15503909063)) (node (lf 2023669) (lf 138000521101360) (lf 2023669) (lf 2023669)) (node (lf 1008892087498440732) (lf 738678306798600224) (lf 1008892087498440732) (lf 1008892087498440732)))))) (node (node (node (node (node (lf 155653) (lf 1026906486276390940) (lf 747685504442744864) (lf 155653)) (node (lf 125905692565667) (lf 7527091322972686172188) (lf 125905692565667) (lf 125905692565667)) (node (lf 13356277897) (lf 1117015860944044090) (lf 13356277897) (lf 13356277897)) (node (lf 2056439) (lf 134703731900490) (lf 2056439) (lf 2056439))) (node (node (lf 1663115) (lf 98965107064884) (lf 111063023288394) (lf 1663115)) (node (lf 3288702989) (lf 819749697295401004) (lf 3288702989) (lf 3288702989)) (node (lf 14430134419) (lf 9150611993433217990732) (lf 14430134419) (lf 14430134419)) (node (lf 3227907) (lf 720650712538939400) (lf 3227907) (lf 3227907))) (node (node (lf 14161240211) (lf 1008911878707740736) (lf 14161240211) (lf 14161240211)) (node (lf 169328347742228) (lf 981883680853540916) (lf 169328347742228) (lf 169328347742228)) (node (lf 14832853205) (lf 1117015860944126048) (lf 14832853205) (lf 14832853205)) (node (lf 3522869) (lf 720652911562194956) (lf 3522869) (lf 3522869))) (node (node (lf 103914654638235) (lf 1008926172627337306) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691389089) (lf 8412580088802280210486) (lf 106115691389089) (lf 106115691389089)) (node (lf 134155788124324) (lf 138001461198870) (lf 134155788124324) (lf 134155788124324)) (node (lf 3228009) (lf 891794097059708948) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1204363) (lf 94561892663307) (lf 909815091028377632) (lf 1204363)) (node (lf 10846928735012479320070) (lf 918820093004709916) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1679437) (lf 918839885556187200) (lf 1679437) (lf 1679437)) (node (lf 8523817079) (lf 134703462613062) (lf 8523817079) (lf 8523817079))) (node (node (lf 7526974222789667537028) (lf 963870384875814966) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 7822338316140471222316) (lf 3154468903) (lf 3154468903)) (node (lf 1761367) (lf 981901275455766612) (lf 1761367) (lf 1761367)) (node (lf 3244301) (lf 891813890416492552) (lf 3244301) (lf 3244301))) (node (node (lf 810733704834072708) (lf 981896874993221643) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1396180759362191382) (lf 8043699249423435006004) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 69825364451415) (lf 1103469878763061256) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522881) (lf 909831587729326092) (lf 3522881) (lf 3522881))) (node (node (lf 6375612447) (lf 123154362876000) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 8043744286519220420662) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720846534) (lf 137999044902938) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3375481) (lf 738672809240461334) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630814725) (lf 94567328989228) (lf 999900283486847014) (lf 4630814725)) (node (lf 11879637129) (lf 8412724189696705167388) (lf 11879637129) (lf 11879637129)) (node (lf 5436465227) (lf 8412724209487914467392) (lf 5436465227) (lf 5436465227)) (node (lf 1117028512710705334) (lf 6051198663690790535176) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1695879) (lf 105562444922938) (lf 1695879) (lf 1695879)) (node (lf 11215908654132681342992) (lf 8043744281021662281772) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122609976631495) (lf 981902374967394390) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195163) (lf 5682263784414951669772) (lf 3195163) (lf 3195163))) (node (node (lf 963870385950048390) (lf 981901276328181844) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136901614297269) (lf 963869283418030132) (lf 136901614297269) (lf 136901614297269)) (node (lf 1843297) (lf 134699302060040) (lf 1843297) (lf 1843297)) (node (lf 3178833) (lf 6125012668180596998164) (lf 3178833) (lf 3178833))) (node (node (lf 123708011454621) (lf 126450951569419) (lf 123708011454621) (lf 123708011454621)) (node (lf 13758931139) (lf 1035927978309894198) (lf 13758931139) (lf 13758931139)) (node (lf 876589) (lf 1130525562998865952) (lf 876589) (lf 876589)) (node (lf 85770966892555) (lf 999903580947988502) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 1122439) (lf 954862086109429812) (lf 891817191233077290) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 7822230229749414133804) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396644407632502292496) (lf 954875279644983372) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007261) (lf 7231799291609604079624) (lf 2007261) (lf 2007261))) (node (node (lf 11879456909) (lf 7114014731) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 1026915281496997932) (lf 3959857203) (lf 3959857203)) (node (lf 1558297154224275530) (lf 8486511200076538052698) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211559) (lf 5903633720499123699724) (lf 3211559) (lf 3211559))) (node (node (lf 981870491076804746) (lf 1008923973335646294) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12685058221) (lf 9150620987438333214772) (lf 12685058221) (lf 12685058221)) (node (lf 15504023779) (lf 134702523645972) (lf 15504023779) (lf 15504023779)) (node (lf 3391835) (lf 720657311219318804) (lf 3391835) (lf 3391835))) (node (node (lf 11476967587) (lf 6641602571436743295004) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 963886874261880890) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2097390) (lf 134701315129382) (lf 2097390) (lf 2097390)) (node (lf 85771235573788) (lf 828753601236353050) (lf 85771235573788) (lf 85771235573788))))) (node (node (node (node (lf 548875) (lf 85771235967004) (lf 104465953980448) (lf 548875)) (node (lf 15369347237) (lf 8412535038512355262492) (lf 15369347237) (lf 15369347237)) (node (lf 1663051) (lf 125352782102586) (lf 1663051) (lf 1663051)) (node (lf 2056419) (lf 138003608961118) (lf 2056419) (lf 2056419))) (node (node (lf 42334217805837) (lf 1116991671687872523) (lf 999907981678854214) (lf 42334217805837)) (node (lf 95119232770189) (lf 1008900880973905964) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734814781461) (lf 1035940072937799756) (lf 46734814781461) (lf 46734814781461)) (node (lf 3449251) (lf 828753600028393480) (lf 3449251) (lf 3449251))) (node (node (lf 3557007381) (lf 1035933474257109003) (lf 3557007381) (lf 3557007381)) (node (lf 9002857885867424759972) (lf 98964502691892) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101305037) (lf 1117018059967381604) (lf 15101305037) (lf 15101305037)) (node (lf 3522871) (lf 855775198061051916) (lf 3522871) (lf 3522871))) (node (node (lf 103914654638229) (lf 119853881704459) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557105825) (lf 7822338321638029361206) (lf 106115557105825) (lf 106115557105825)) (node (lf 61029942616103) (lf 134700241584150) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457387) (lf 7305604289999667413014) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597587) (lf 918828887084204039) (lf 855777398694952996) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 8412670146501176623132) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5167996941) (lf 9150539929242110165056) (lf 5167996941) (lf 5167996941)) (node (lf 8523800679) (lf 1130525565817438282) (lf 8523800679) (lf 8523800679))) (node (node (lf 253969) (lf 1008906378532012043) (lf 253969) (lf 253969)) (node (lf 11879702695) (lf 8412634126500250615852) (lf 11879702695) (lf 11879702695)) (node (lf 65426780905495) (lf 1008922873220038740) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211535) (lf 891817188951375880) (lf 3211535) (lf 3211535))) (node (node (lf 7822230220957683957892) (lf 112157300195335) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107859607) (lf 9150503893848021368884) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825364418591) (lf 1130496974085505032) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227973) (lf 5903633724897170210836) (lf 3227973) (lf 3227973))) (node (node (lf 1318945) (lf 1117015860944044043) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 963870382929657910) (lf 15235342531) (lf 15235342531)) (node (lf 1108016365720617126) (lf 1103475377931894816) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3473785) (lf 7305658333195195957270) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221568645) (lf 94566456066059) (lf 909831589474156582) (lf 13221568645)) (node (lf 12416491657) (lf 8486529180390187106332) (lf 12416491657) (lf 12416491657)) (node (lf 5302214727) (lf 1008911878103760960) (lf 5302214727) (lf 5302214727)) (node (lf 25233924214) (lf 855765302187819016) (lf 25233924214) (lf 25233924214))) (node (node (lf 1140957193) (lf 116557561364538) (lf 1140957193) (lf 1140957193)) (node (lf 11879702701) (lf 963864885371519020) (lf 11879702701) (lf 11879702701)) (node (lf 1761493) (lf 9150593984532266614870) (lf 1761493) (lf 1761493)) (node (lf 3326235) (lf 6272559594774731063308) (lf 3326235) (lf 3326235))) (node (node (lf 2214780937) (lf 1026937269984591883) (lf 2214780937) (lf 2214780937)) (node (lf 12953526453) (lf 981883681927544884) (lf 12953526453) (lf 12953526453)) (node (lf 1585320401457250336) (lf 1130484879725854732) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3342673) (lf 7305604288900155785236) (lf 3342673) (lf 3342673))) (node (node (lf 123158188531868) (lf 1117019160754192486) (lf 123158188531868) (lf 123158188531868)) (node (lf 125907840311491) (lf 1008911876090232890) (lf 125907840311491) (lf 125907840311491)) (node (lf 1639368545190641708) (lf 138001461313572) (lf 1639368545190641708) (lf 1639368545190641708)) (node (lf 136348770959367) (lf 8781541974282720559126) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 1122313) (lf 963869282075574283) (lf 909820590197129258) (lf 1122313)) (node (lf 95669055742090) (lf 8412526040109193527340) (lf 95669055742090) (lf 95669055742090)) (node (lf 1728595) (lf 8486466156383682871372) (lf 1728595) (lf 1728595)) (node (lf 1720444884563640414) (lf 8191029983444245594120) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 792721505079361672) (lf 136348770959418) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3691405347) (lf 1116987273641803820) (lf 3691405347) (lf 3691405347)) (node (lf 12765570287405265141786) (lf 9150612001129799385178) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326247) (lf 5903651734897633214476) (lf 3326247) (lf 3326247))) (node (node (lf 1286173) (lf 1035945571099918422) (lf 1286173) (lf 1286173)) (node (lf 105565935550638) (lf 1116991672091082804) (lf 105565935550638) (lf 105565935550638)) (node (lf 15504007331) (lf 134700107366420) (lf 15504007331) (lf 15504007331)) (node (lf 3162463) (lf 7305658332095684329492) (lf 3162463) (lf 3162463))) (node (node (lf 12013887651) (lf 7895981168451274506268) (lf 12013887651) (lf 12013887651)) (node (lf 12027664488512300269574) (lf 116556688949306) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2097328) (lf 1130512369530224682) (lf 2097328) (lf 2097328)) (node (lf 954848891969896476) (lf 6494019610548032061466) (lf 954848891969896476) (lf 954848891969896476))))) (node (node (node (node (lf 1138821) (lf 85770967695388) (lf 1071957877122252832) (lf 1138821)) (node (lf 99517413499013) (lf 85769020981276) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291233317385788735498) (lf 8456585274) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859763) (lf 134703463514182) (lf 1859763) (lf 1859763))) (node (node (lf 81000834017453136398098442) (lf 98965375664180) (lf 909835983359918150) (lf 81000834017453136398098442)) (node (lf 792728653582860428) (lf 7527136367765052981292) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531270608053633044) (lf 8043744303011894837332) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178761) (lf 8191102041038283653128) (lf 3178761) (lf 3178761))) (node (node (lf 46732801187861) (lf 1116998269764829248) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 8265006135112823734324) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832738461) (lf 126452293779558) (lf 14832738461) (lf 14832738461)) (node (lf 3473723) (lf 7453250294686092181516) (lf 3473723) (lf 3473723))) (node (node (lf 6936696433977169445004) (lf 119855828156506) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9445602264933595545776) (lf 9150503894947532996662) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 108203214755541699262988326) (lf 1130496975293464602) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3285391) (lf 6493974572352735019030) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 954857688331354156) (lf 7305676356389798494246) (lf 872488965)) (node (lf 15503581351) (lf 8265105201110486532124) (lf 15503581351) (lf 15503581351)) (node (lf 112713566560397) (lf 8486466149786613104704) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798647) (lf 134706147213416) (lf 7986798647) (lf 7986798647))) (node (node (lf 81605370723245044590002182) (lf 100062672109579) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 918828890439909420) (lf 12819226795) (lf 12819226795)) (node (lf 12618104422856248573974) (lf 1026937271729553492) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3326223) (lf 7305793433487435923464) (lf 3326223) (lf 3326223))) (node (node (lf 5838659603) (lf 1117004867103031372) (lf 5838659603) (lf 5838659603)) (node (lf 7010591510958326464662) (lf 8412670159695316156468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025195735) (lf 138001461084168) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227975) (lf 828744804740546580) (lf 3227975) (lf 3227975))) (node (node (lf 35736342732817) (lf 1035953265466703883) (lf 35736342732817) (lf 35736342732817)) (node (lf 1613893) (lf 8412724203990356328502) (lf 1613893) (lf 1613893)) (node (lf 197920146923622) (lf 138001058627616) (lf 197920146923622) (lf 197920146923622)) (node (lf 3219847) (lf 8191120063133374562326) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 819754097556504628) (lf 8191246172719034187814) (lf 11074183301)) (node (lf 96768164659336) (lf 9150620974244193681436) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449731143) (lf 1026926276613275712) (lf 7449731143) (lf 7449731143)) (node (lf 1153058410315284664) (lf 666607518621007880) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2214731785) (lf 119852807700491) (lf 2214731785) (lf 2214731785)) (node (lf 1450157) (lf 9150566939844758159404) (lf 1450157) (lf 1450157)) (node (lf 2040023) (lf 9150611998930776129622) (lf 2040023) (lf 2040023)) (node (lf 3473693) (lf 7231790286609372577804) (lf 3473693) (lf 3473693))) (node (node (lf 153933775552520) (lf 116557561544788) (lf 153933775552520) (lf 153933775552520)) (node (lf 1116998273120780468) (lf 8486511179185817124916) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101304993) (lf 1130500272888872972) (lf 15101304993) (lf 15101304993)) (node (lf 3490133) (lf 6272613642368306118676) (lf 3490133) (lf 3490133))) (node (node (lf 2617548835) (lf 136347495776267) (lf 2617548835) (lf 2617548835)) (node (lf 13758931077) (lf 105561572507706) (lf 13758931077) (lf 13758931077)) (node (lf 69826438291535) (lf 1130496976098770982) (lf 69826438291535) (lf 69826438291535)) (node (lf 774704907143184412) (lf 6493974574551758274586) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1138699) (lf 1008905279020367879) (lf 122058542874718) (lf 1138699)) (node (lf 26941055131685) (lf 819749694074175532) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107619411) (lf 981896876067078220) (lf 6107619411) (lf 6107619411)) (node (lf 17249018081) (lf 6272586614173472079880) (lf 17249018081) (lf 17249018081))) (node (node (lf 10134659219) (lf 918839886160166976) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 7822239241346715402292) (lf 12148170915) (lf 12148170915)) (node (lf 122610245001371) (lf 119855224012890) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211569) (lf 855768600991186956) (lf 3211569) (lf 3211569))) (node (node (lf 18143888187405) (lf 1117010364392734806) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819284142) (lf 1008906378532044854) (lf 12819284142) (lf 12819284142)) (node (lf 7047258149) (lf 1130491477466808342) (lf 7047258149) (lf 7047258149)) (node (lf 3375457) (lf 855780696156143636) (lf 3375457) (lf 3375457))) (node (node (lf 55528894341157) (lf 7527082315773431414812) (lf 55528894341157) (lf 55528894341157)) (node (lf 14430036163) (lf 1117010363385823290) (lf 14430036163) (lf 14430036163)) (node (lf 811059) (lf 134701583761450) (lf 811059) (lf 811059)) (node (lf 981870486713761799) (lf 6125057710773940551712) (lf 981870486713761799) (lf 981870486713761799))))) (node (node (node (node (lf 1138823) (lf 810742500255236140) (lf 104464342908960) (lf 1138823)) (node (lf 8412526040113556504708) (lf 864776897476165660) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 927853687049044106) (lf 8412634137495366893632) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007269) (lf 138003609010270) (lf 2007269) (lf 2007269))) (node (node (lf 112710479093893) (lf 864791193341919286) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433647) (lf 8265006130714777223212) (lf 1433647) (lf 1433647)) (node (lf 14832803989) (lf 963886875604074580) (lf 14832803989) (lf 14832803989)) (node (lf 3293449) (lf 7453250292487068925960) (lf 3293449) (lf 3293449))) (node (node (lf 99516339626117) (lf 105561572507659) (lf 99516339626117) (lf 99516339626117)) (node (lf 1396146124410372118) (lf 9150449850652492824628) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 53332690001999) (lf 1103463281693196296) (lf 53332690001999) (lf 53332690001999)) (node (lf 3375425) (lf 891813890684928012) (lf 3375425) (lf 3375425))) (node (node (lf 8117414155484147122316) (lf 1026943867054456843) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4765294659) (lf 8265096208204882935862) (lf 4765294659) (lf 4765294659)) (node (lf 135805726941383) (lf 1130511268944838682) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359091) (lf 8191075027137100775446) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1409392645) (lf 1008900883591462956) (lf 882806693175001126) (lf 1409392645)) (node (lf 11879637157) (lf 8265123215508996046876) (lf 11879637157) (lf 11879637157)) (node (lf 120960038027404) (lf 8265123235300205346880) (lf 120960038027404) (lf 120960038027404)) (node (lf 16712130743) (lf 855760904141242376) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695889) (lf 100064618856502) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 8412670155297269645356) (lf 16040583343) (lf 16040583343)) (node (lf 16577716439) (lf 8412697199984778100822) (lf 16577716439) (lf 16577716439)) (node (lf 3408153) (lf 8781541966586139164680) (lf 3408153) (lf 3408153))) (node (node (lf 84023517546408279781031942) (lf 963886877550231636) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651826838) (lf 8043744285419708792884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123160269373654) (lf 1103492968507588616) (lf 123160269373654) (lf 123160269373654)) (node (lf 3162443) (lf 8191029990041315360788) (lf 3162443) (lf 3162443))) (node (node (lf 53330676293649) (lf 1117018059967332363) (lf 53330676293649) (lf 53330676293649)) (node (lf 11953868503918561476612) (lf 1026920777712959542) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 61030076604459) (lf 1103492970118201376) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408255) (lf 999900282413105174) (lf 3408255) (lf 3408255)))) (node (node (node (lf 73735) (lf 864790093561856052) (lf 999890383050244134) (lf 73735)) (node (lf 1400875) (lf 6715425585324827770924) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 1116998268758081600) (lf 16040714443) (lf 16040714443)) (node (lf 2056381) (lf 6272568599774962565128) (lf 2056381) (lf 2056381))) (node (node (lf 5436088337) (lf 125351036928011) (lf 5436088337) (lf 5436088337)) (node (lf 1450129) (lf 1008900882987483180) (lf 1450129) (lf 1450129)) (node (lf 2040033) (lf 1117010363385987158) (lf 2040033) (lf 2040033)) (node (lf 3178789) (lf 8191020978444014092300) (lf 3178789) (lf 3178789))) (node (node (lf 85232590831888008332066826) (lf 116557293273172) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414162721943142426) (lf 8486529193584326639668) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6913040483) (lf 1103464382010146836) (lf 6913040483) (lf 6913040483)) (node (lf 3424599) (lf 7305631310497920057364) (lf 3424599) (lf 3424599))) (node (node (lf 3422871587) (lf 9329164394) (lf 3422871587) (lf 3422871587)) (node (lf 125908377247941) (lf 1026932871938015290) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911055) (lf 138001461329958) (lf 16040911055) (lf 16040911055)) (node (lf 819740903148535836) (lf 7453205266386399789082) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 614411) (lf 1026919677798285319) (lf 999907981276201030) (lf 614411)) (node (lf 3020251173) (lf 7896026213243641315372) (lf 3020251173) (lf 3020251173)) (node (lf 14295916739) (lf 1008918473831350348) (lf 14295916739) (lf 14295916739)) (node (lf 17248821441) (lf 6125039683181291503624) (lf 17248821441) (lf 17248821441))) (node (node (lf 10403111059) (lf 963875882433953856) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 8412535051706494795828) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029609626) (lf 9150612004428334268512) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3375413) (lf 828750301761896460) (lf 3375413) (lf 3375413))) (node (node (lf 1279038238836817932) (lf 117657073336406) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926222913568) (lf 7822284278442500816950) (lf 175926222913568) (lf 175926222913568)) (node (lf 125909316706469) (lf 1130496975025029142) (lf 125909316706469) (lf 125909316706469)) (node (lf 3514795) (lf 999900282278887444) (lf 3514795) (lf 3514795))) (node (node (lf 11611185315) (lf 810733701947621404) (lf 11611185315) (lf 11611185315)) (node (lf 127008023044291) (lf 119855223881786) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056437) (lf 1130525564072607792) (lf 2056437) (lf 2056437)) (node (lf 1008892084880637963) (lf 828753601639006240) (lf 1008892084880637963) (lf 1008892084880637963)))))) (node (node (node (node (node (lf 286725) (lf 1035913685262712860) (lf 8191102054232423186464) (lf 286725)) (node (lf 125906229436579) (lf 7822239228152575868956) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630345) (lf 123153758814266) (lf 1630345) (lf 1630345)) (node (lf 2023651) (lf 138002266783818) (lf 2023651) (lf 2023651))) (node (node (lf 1155085) (lf 98965375500340) (lf 12348883024) (lf 1155085)) (node (lf 3020201997) (lf 864785690750566444) (lf 3020201997) (lf 3020201997)) (node (lf 14698569923) (lf 1026932873683042380) (lf 14698569923) (lf 14698569923)) (node (lf 3252619) (lf 8191075019440519381000) (lf 3252619) (lf 3252619))) (node (node (lf 7748434236364146507923) (lf 1008911876090232843) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 1008905279020417076) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832853197) (lf 123153758896224) (lf 14832853197) (lf 14832853197)) (node (lf 3359031) (lf 855774098549407756) (lf 3359031) (lf 3359031))) (node (node (lf 86322065875085) (lf 1026940568519524363) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691323553) (lf 8486367065097252634678) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892455) (lf 1103490770423824406) (lf 1892455) (lf 1892455)) (node (lf 3309929) (lf 909808495569223700) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1335435) (lf 94567328596012) (lf 999887085186564128) (lf 1335435)) (node (lf 10847144907794593103878) (lf 9150503880653881835548) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921925) (lf 8412670166292385923136) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147495) (lf 1130525565549002822) (lf 8121147495) (lf 8121147495))) (node (node (lf 7527046280383705464964) (lf 963870385144250422) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 7896125292435443646508) (lf 7449468971) (lf 7449468971)) (node (lf 52232641470535) (lf 8412724220483030745172) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260685) (lf 909828288926007304) (lf 3260685) (lf 3260685))) (node (node (lf 954848892909928580) (lf 981896878281670732) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091751) (lf 8265060178308352278580) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825364451407) (lf 1130491476527284232) (lf 69825364451407) (lf 69825364451407)) (node (lf 3547567) (lf 999903580276899852) (lf 3547567) (lf 3547567))) (node (node (lf 2080595991) (lf 123152416636939) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 8265105215404137693238) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720846502) (lf 1130534358689366042) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3408249) (lf 828753600967917590) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9463472261) (lf 1116987274648551468) (lf 101166210678822) (lf 9463472261)) (node (lf 12416508041) (lf 1008892085552283676) (lf 12416508041) (lf 12416508041)) (node (lf 5436465223) (lf 8486511185782886891584) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 6124985639985762959368) (lf 2039929) (lf 2039929))) (node (node (lf 1695919) (lf 112155286781963) (lf 1695919) (lf 1695919)) (node (lf 1369121227842879504) (lf 8265105209906579554348) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 122609976533143) (lf 8412724221582542372950) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244315) (lf 5903624713299868942348) (lf 3244315) (lf 3244315))) (node (node (lf 117659959222406) (lf 1008922873824018516) (lf 117659959222406) (lf 117659959222406)) (node (lf 12953526455) (lf 963869284760207412) (lf 12953526455) (lf 12953526455)) (node (lf 53332689952801) (lf 137997836943368) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211601) (lf 6272586620770541846548) (lf 3211601) (lf 3211601))) (node (node (lf 123708011454609) (lf 126453166194790) (lf 123708011454609) (lf 123708011454609)) (node (lf 14295802051) (lf 1116992771199942710) (lf 14295802051) (lf 14295802051)) (node (lf 827469) (lf 134700912672800) (lf 827469) (lf 827469)) (node (lf 116557292929035) (lf 891795194960723990) (lf 116557292929035) (lf 116557292929035)))) (node (node (node (lf 1237127) (lf 954862082686615563) (lf 909831589742592042) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 7896017206044386557996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1513254010252525584) (lf 8043744298613848326220) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2007229) (lf 7305586267904576503816) (lf 2007229) (lf 2007229))) (node (node (lf 10805715081) (lf 9329000506) (lf 10805715081) (lf 10805715081)) (node (lf 3557187619) (lf 1035922479409578028) (lf 3557187619) (lf 3557187619)) (node (lf 1558297154224275482) (lf 9150593986731289870426) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227943) (lf 6051207673089068548108) (lf 3227943) (lf 3227943))) (node (node (lf 119857237680266) (lf 1008923970718318603) (lf 119857237680266) (lf 119857237680266)) (node (lf 12685058205) (lf 1035926878798266420) (lf 12685058205) (lf 12685058205)) (node (lf 15369789635) (lf 138001058529300) (lf 15369789635) (lf 15369789635)) (node (lf 3440987) (lf 738671709728833556) (lf 3440987) (lf 3440987))) (node (node (lf 12013838499) (lf 7084324429206577840156) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 981901273039798330) (lf 1630279) (lf 1630279)) (node (lf 17181819056) (lf 134701315325990) (lf 17181819056) (lf 17181819056)) (node (lf 864776899422322716) (lf 855775199000576026) (lf 864776899422322716) (lf 864776899422322716))))) (node (node (node (node (lf 548899) (lf 1116978478555529244) (lf 891813892027105312) (lf 548899)) (node (lf 12148056197) (lf 819740901202378780) (lf 12148056197) (lf 12148056197)) (node (lf 58829979623499) (lf 1117019159478976570) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056403) (lf 16443179112) (lf 2056403) (lf 2056403))) (node (node (lf 80999653353768227677749252) (lf 1116991672963498036) (lf 108864402686022) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 1026915279751823404) (lf 97318390243469) (lf 97318390243469)) (node (lf 186922681647172) (lf 1117004865827848268) (lf 186922681647172) (lf 186922681647172)) (node (lf 3514795) (lf 855775197792616456) (lf 3514795) (lf 3514795))) (node (node (lf 5704491029) (lf 1035933476740448320) (lf 5704491029) (lf 5704491029)) (node (lf 9002857885867424759956) (lf 7527136372163099492404) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101304989) (lf 125352782151780) (lf 15101304989) (lf 15101304989)) (node (lf 3359035) (lf 7305658327697637818380) (lf 3359035) (lf 3359035))) (node (node (lf 121506840682645) (lf 119856096428122) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115288670369) (lf 7896125297933001785398) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273252903) (lf 1130491477735243802) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342701) (lf 6051252714582900473878) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1597603) (lf 918828891043889196) (lf 855780697229885476) (lf 1597603)) (node (lf 12282290339) (lf 954848890023739420) (lf 12282290339) (lf 12282290339)) (node (lf 44535388872717) (lf 954868682575216704) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800663) (lf 1130534361910591562) (lf 8523800663) (lf 8523800663))) (node (node (lf 647185) (lf 1026920779659116598) (lf 647185) (lf 647185)) (node (lf 12819243183) (lf 8486421102795223040044) (lf 12819243183) (lf 12819243183)) (node (lf 12618104422856248672326) (lf 8486529211176512684116) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3244303) (lf 909831587460890632) (lf 3244303) (lf 3244303))) (node (node (lf 954862087519248516) (lf 112159515033676) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015642841239) (lf 918833288486420532) (lf 105015642841239) (lf 105015642841239)) (node (lf 105784551419033653416149022) (lf 1130500272620437512) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3342661) (lf 6051207677487115059220) (lf 3342661) (lf 3342661))) (node (node (lf 4362346527) (lf 1117015862219309152) (lf 4362346527) (lf 4362346527)) (node (lf 14161633475) (lf 963870384271835190) (lf 14161633475) (lf 14161633475)) (node (lf 9076870067985174806694) (lf 1130496975696117792) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506553) (lf 747680006884605974) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10000375941) (lf 94567329153068) (lf 999903582021730342) (lf 10000375941)) (node (lf 12416589961) (lf 1026906484061798428) (lf 12416589961) (lf 12416589961)) (node (lf 6375989323) (lf 8486529200181396406336) (lf 6375989323) (lf 6375989323)) (node (lf 25233924200) (lf 7305577260705321746440) (lf 25233924200) (lf 25233924200))) (node (node (lf 2214731789) (lf 117656804573242) (lf 2214731789) (lf 2214731789)) (node (lf 1450159) (lf 9150548925446248644652) (lf 1450159) (lf 1450159)) (node (lf 16711868629) (lf 1008923972731666518) (lf 16711868629) (lf 16711868629)) (node (lf 3375389) (lf 6493920523659648335884) (lf 3375389) (lf 3375389))) (node (node (lf 2214764553) (lf 1035944471588290644) (lf 2214764553) (lf 2214764553)) (node (lf 136902151184565) (lf 9150566944242804670516) (lf 136902151184565) (lf 136902151184565)) (node (lf 193520556703776) (lf 1103464381473275916) (lf 193520556703776) (lf 193520556703776)) (node (lf 3375445) (lf 7453178241490100633620) (lf 3375445) (lf 3375445))) (node (node (lf 1008911880453062800) (lf 126452897923174) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125908377182403) (lf 1026926274868150330) (lf 125908377182403) (lf 125908377182403)) (node (lf 1957999) (lf 1103490771363348516) (lf 1957999) (lf 1957999)) (node (lf 136348502523915) (lf 82470352060438) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 1188959098322862084) (lf 963869285632622644) (lf 108864403341382) (lf 1188959098322862084)) (node (lf 94569476931722) (lf 810742498040643628) (lf 94569476931722) (lf 94569476931722)) (node (lf 5839167571) (lf 963882477557563468) (lf 5839167571) (lf 5839167571)) (node (lf 210015244697710) (lf 675614717875765256) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1204243) (lf 9060728890) (lf 1204243) (lf 1204243)) (node (lf 3959840803) (lf 94566456573996) (lf 3959840803) (lf 3959840803)) (node (lf 122610379350219) (lf 1026940570264436826) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195179) (lf 6051225687487578062860) (lf 3195179) (lf 3195179))) (node (node (lf 18143888236565) (lf 1035945568885194763) (lf 18143888236565) (lf 18143888236565)) (node (lf 12886466742) (lf 864791188308705334) (lf 12886466742) (lf 12886466742)) (node (lf 1035953273856082082) (lf 137998642249748) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244383) (lf 8191102047635353419796) (lf 3244383) (lf 3244383))) (node (node (lf 15235113123) (lf 8412490002516081475612) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106338197510) (lf 1008923970718318650) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 974947) (lf 1130514568553513002) (lf 974947) (lf 974947)) (node (lf 954848892238331932) (lf 855777398023864346) (lf 954848892238331932) (lf 954848892238331932))))) (node (node (node (node (lf 1204357) (lf 85770362912779) (lf 882809991307231264) (lf 1204357)) (node (lf 125906229502117) (lf 7896071240443822080028) (lf 125906229502117) (lf 125906229502117)) (node (lf 120410416455883) (lf 7896125303430559924288) (lf 120410416455883) (lf 120410416455883)) (node (lf 1728691) (lf 138001998397510) (lf 1728691) (lf 1728691))) (node (node (lf 95118293082253) (lf 100064886734902) (lf 8781560015069509140550) (lf 95118293082253)) (node (lf 846773498580123788) (lf 7822284272944942678060) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 186922681532436) (lf 8265105231896812109908) (lf 186922681532436) (lf 186922681532436)) (node (lf 3211529) (lf 855777396815904776) (lf 3211529) (lf 3211529))) (node (node (lf 99516339626131) (lf 1116998268757737483) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 8412580087702768582708) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 1117019159881777254) (lf 1826911) (lf 1826911)) (node (lf 3506491) (lf 855780695619272716) (lf 3506491) (lf 3506491))) (node (node (lf 8117288054694580748428) (lf 119855223881739) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9445602264933595545760) (lf 918834387998048310) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407143526599) (lf 1130500273828397082) (lf 131407143526599) (lf 131407143526599)) (node (lf 3309935) (lf 828750302432985110) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1409359877) (lf 963864887586111532) (lf 8781415882289246978086) (lf 1409359877)) (node (lf 15503646887) (lf 8412679153700431380508) (lf 15503646887) (lf 15503646887)) (node (lf 121509793849485) (lf 963875880487796800) (lf 121509793849485) (lf 121509793849485)) (node (lf 7986667575) (lf 5460866824533992112136) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187979) (lf 100064887128118) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 7896161321232462676012) (lf 16040452267) (lf 16040452267)) (node (lf 14430134471) (lf 1035944470984310868) (lf 14430134471) (lf 14430134471)) (node (lf 3227927) (lf 7453376393276635529224) (lf 3227927) (lf 3227927))) (node (node (lf 3691241495) (lf 112159246762060) (lf 3691241495) (lf 3691241495)) (node (lf 9076653869361651925158) (lf 954862084163272756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025195727) (lf 1103489669972656136) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260743) (lf 855766402504769556) (lf 3260743) (lf 3260743))) (node (node (lf 53330676293661) (lf 1035953267949748324) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734412128323) (lf 1008906379203444790) (lf 46734412128323) (lf 46734412128323)) (node (lf 197920146923620) (lf 134702926397472) (lf 197920146923620) (lf 197920146923620)) (node (lf 3416479) (lf 7305703369191469744150) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221666949) (lf 98965106671668) (lf 8191264187117543702566) (lf 13221666949)) (node (lf 101166211170440) (lf 1035913684658733084) (lf 101166211170440) (lf 101166211170440)) (node (lf 7449862223) (lf 1035933474525855808) (lf 7449862223) (lf 7449862223)) (node (lf 2056411) (lf 5682272789415183171592) (lf 2056411) (lf 2056411))) (node (node (lf 3288473609) (lf 119856096297018) (lf 3288473609) (lf 3288473609)) (node (lf 12953460909) (lf 981879285223211052) (lf 12953460909) (lf 12953460909)) (node (lf 1843413) (lf 1026938371241181270) (lf 1843413) (lf 1843413)) (node (lf 3490077) (lf 7305577262904345001996) (lf 3490077) (lf 3490077))) (node (node (lf 153933775536136) (lf 1117009264881107028) (lf 153933775536136) (lf 153933775536136)) (node (lf 172627285393450) (lf 1008905279691817012) (lf 172627285393450) (lf 172627285393450)) (node (lf 17248821409) (lf 138001461116940) (lf 17248821409) (lf 17248821409)) (node (lf 3539285) (lf 6493974571253223391252) (lf 3539285) (lf 3539285))) (node (node (lf 2885984291) (lf 136348770959466) (lf 2885984291) (lf 2885984291)) (node (lf 15369674949) (lf 954875276826345530) (lf 15369674949) (lf 15369674949)) (node (lf 69826438291503) (lf 1130500274633703462) (lf 69826438291503) (lf 69826438291503)) (node (lf 810733703893778460) (lf 828750302701420570) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 106507) (lf 1008905281637974068) (lf 12752191592) (lf 106507)) (node (lf 26941055131661) (lf 7084369473998944649260) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839151123) (lf 9150566957436944203852) (lf 5839151123) (lf 5839151123)) (node (lf 17249018049) (lf 855768600722751496) (lf 17249018049) (lf 17249018049))) (node (node (lf 10403094675) (lf 954868683179196480) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 7896026217641687826484) (lf 12148170899) (lf 12148170899)) (node (lf 120410684874907) (lf 1117012562812010586) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244337) (lf 7305604284502109274124) (lf 3244337) (lf 3244337))) (node (node (lf 10477894764999764770828) (lf 1117010364661170262) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1581121) (lf 1026920777309962294) (lf 1581121) (lf 1581121)) (node (lf 57731139018789) (lf 1103472078725873686) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408225) (lf 104465953882132) (lf 3408225) (lf 3408225))) (node (node (lf 10773132750418740527108) (lf 8043591149838238384156) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15503777987) (lf 1026940568519524410) (lf 15503777987) (lf 15503777987)) (node (lf 679987) (lf 138001058758704) (lf 679987) (lf 679987)) (node (lf 981870486713761803) (lf 7305649331493499338784) (lf 981870486713761803) (lf 981870486713761803))))) (node (node (node (node (lf 1204359) (lf 819749699241558060) (lf 882793493264105504) (lf 1204359)) (node (lf 1368103) (lf 9150449837458353291292) (lf 1368103) (lf 1368103)) (node (lf 981897982156300426) (lf 8486421113790339317824) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007253) (lf 16443228264) (lf 2007253) (lf 2007253))) (node (node (lf 112711552835717) (lf 918834388870463542) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 8412580083304722071596) (lf 3288719403) (lf 3288719403)) (node (lf 14295802005) (lf 963886876946251860) (lf 14295802005) (lf 14295802005)) (node (lf 3326217) (lf 8191120055436793167880) (lf 3326217) (lf 3326217))) (node (node (lf 117108525670533) (lf 105562445430848) (lf 117108525670533) (lf 117108525670533)) (node (lf 1396180759362289702) (lf 864790092957876276) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 69825498701911) (lf 1103464381204840456) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408193) (lf 909828289194442764) (lf 3408193) (lf 3408193))) (node (node (lf 8117414157133615890572) (lf 1035951066443415559) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5033730115) (lf 8412670160794827784246) (lf 5033730115) (lf 5033730115)) (node (lf 135805726941351) (lf 1130512368456482842) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391859) (lf 720658410730946582) (lf 3391859) (lf 3391859)))) (node (node (node (lf 2483134469) (lf 1008900880973791243) (lf 891813892429758502) (lf 2483134469)) (node (lf 12416508069) (lf 8412697168098940895260) (lf 12416508069) (lf 12416508069)) (node (lf 990904631520952460) (lf 8412697187890150195264) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577781975) (lf 7305541231908302716936) (lf 16577781975) (lf 16577781975))) (node (node (lf 1433739) (lf 100064887291958) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 8486457131592242069548) (lf 1450033) (lf 1450033)) (node (lf 14967038103) (lf 8486484176279750525014) (lf 14967038103) (lf 14967038103)) (node (lf 3490073) (lf 8191264170624869285896) (lf 3490073) (lf 3490073))) (node (node (lf 118209782145171) (lf 963886874261880843) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 8265105214304626065460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160269373646) (lf 1130514566271811592) (lf 123160269373646) (lf 123160269373646)) (node (lf 3195211) (lf 675621314945531924) (lf 3195211) (lf 3195211))) (node (node (lf 87046201075363972919820304) (lf 1117018061242564708) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 11953940561512599404548) (lf 9150611981338590085174) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13355938164155175485482) (lf 1130514567882424352) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3441023) (lf 101165136936982) (lf 3441023) (lf 3441023)))) (node (node (node (lf 188423) (lf 864790088797028363) (lf 855780697632538666) (lf 188423)) (node (lf 58827831877675) (lf 810742494819418156) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972615) (lf 105561572851776) (lf 14966972615) (lf 14966972615)) (node (lf 2105589) (lf 6493929528659879837704) (lf 2105589) (lf 2105589))) (node (node (lf 5436219409) (lf 126452897726522) (lf 5436219409) (lf 5436219409)) (node (lf 12953460881) (lf 8486529189186280128556) (lf 12953460881) (lf 12953460881)) (node (lf 136354475983060) (lf 117656200757334) (lf 136354475983060) (lf 136354475983060)) (node (lf 3195173) (lf 666609717644263436) (lf 3195173) (lf 3195173))) (node (node (lf 85232590957989897410068490) (lf 116556688949259) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559221) (lf 1026919678201331764) (lf 12953559221) (lf 12953559221)) (node (lf 7181492323) (lf 1130485979774369812) (lf 7181492323) (lf 7181492323)) (node (lf 3490135) (lf 7453205263087864905748) (lf 3490135) (lf 3490135))) (node (node (lf 6644097059) (lf 136348502573176) (lf 6644097059) (lf 6644097059)) (node (lf 117111747289221) (lf 1035940071326974010) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911023) (lf 1103490771497566246) (lf 16040911023) (lf 16040911023)) (node (lf 819740903416971292) (lf 720660608143589402) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 1155211) (lf 1026919677798285323) (lf 108864000032838) (lf 1155211)) (node (lf 3020251149) (lf 8043600165833586163756) (lf 3020251149) (lf 3020251149)) (node (lf 14295916691) (lf 1008918475173527628) (lf 14295916691) (lf 14295916691)) (node (lf 3162371) (lf 828750301493461000) (lf 3162371) (lf 3162371))) (node (node (lf 12013723795) (lf 963875882702389312) (lf 12013723795) (lf 12013723795)) (node (lf 169328347856932) (lf 819754095341912116) (lf 169328347856932) (lf 169328347856932)) (node (lf 9224362949183415074970) (lf 1026943868799320160) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3391797) (lf 855771899526119436) (lf 3391797) (lf 3391797))) (node (node (lf 1279039888305586188) (lf 1008926169741606919) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 175926222913568) (lf 7896071254737473241142) (lf 175926222913568) (lf 175926222913568)) (node (lf 134155788370116) (lf 1130500273559961622) (lf 134155788370116) (lf 134155788370116)) (node (lf 3539297) (lf 101165002719252) (lf 3539297) (lf 3539297))) (node (node (lf 12148056227) (lf 9150395794262824747036) (lf 12148056227) (lf 12148056227)) (node (lf 127008023109831) (lf 1026943867054456890) (lf 127008023109831) (lf 127008023109831)) (node (lf 2007267) (lf 16845881528) (lf 2007267) (lf 2007267)) (node (lf 1008892087766876188) (lf 855775199403229216) (lf 1008892087766876188) (lf 1008892087766876188)))))))
set_option maxRecDepth 524288 in
private def p29896 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x60c8e68afe830747140c18d9b1bfe457c308860504860cfc8e58b789bf344bc17f4183830647348a34aff85b60dc2344c62f0a3e19c20c1d1cf0d121c3c3dd871d030637e46ff82491b9a0de457f4183a39e366c13991d51bd61a2438787bb0dfa09d40c191d785ca0bfa8e7d1d923970c5c8eb827323aa37ac6ff91cf04ea09ec6fc8d57049e472c69a51d5810247528e7cdff010209cc6e6824d049234d46fc91cb1aae09dc6f581e504dd472e8af8d852396473a8ecc3171b36475e8e68374a3ab09bc8e9c02b229d46be15b85ea95ff17f43068581235e2e245de81f515fd46be1a38343163607d46284df7849217b26dcc7050e4e1ec4851439585b60e526c8c2ff1ad71c1439387b10c991a261ac835b05d60b940c1d1af030637dc6918d99049e09346cb82751b21060e1398d9b1a6a457c6c291d31aae038434491cb030635ac0a48db8a3a709ec13b8dcd049637e28d7c657235e366c040915f1b0a47460b580f7239f052c6b551cb8102195c07b818702d146be8e68df706e2366457fc347069a2bfa6fbd1cd0cba196c32b80812372059c8df91af06e2472c043819f22e637da8e6c2bd055e461a8e5c2db0cba19648c38d55057a45fc8d78398a28f451c1b851c985d60d628adc0e322b5358e0a6814b1ac645fc6a647b98f761ee489951c79b2a16f46d050b9a172348a567cad50a4a2b3a8e2c6590bd9470e2d585e09bab0a7c1508dd4a383118c29f51bf857e461c8a39148a37b0ca41ba51bb81c21a228dcc0f7229d46de0338329028146ce17291b28dd3018435886e9016a175411646ef84ce02d48ba86ee9bdb195c6f790d31bd9460e04182b504da09c413981d3230546d63d186e68d331e8c34c46b780be02d435b813ca3670bfc8808358a3631eec38751af86e246b61a383749a4f036c06b8d26a3570bfc8d4d12f0c951bd637786f5058d469e1729131a262192a8d2c0db231d388e308860522da0cec1ba4de39bc6164c71146a38f6a1a8a8d1c31722c1468602880a28dcb01ec03081db232a099c372918d8f6a1bba8c5d18d0dcd1bae03091948d1301fc02380a28d031b8c37586810d121a5439c918aa33f1abc05a4687816a1aac35786810d0e1a5439a918ba31601ba8cec0b507de1abc8cdc7a30e69466637587730e71465e37c82c6a32b076c1135193874212ac1f95191805609c26d8d17f1b61457e040915ea31f02d435586810de60b1a713d0d31c4d0b1604782c50d461bd63da86f48d6f1adc8c6c7a30d5d1be634486f8a31700241f7518980f201ec6ca515b80fe062c8ad46c98f2a1b228c3c6590bcd455632e865901c645528c2c383064e0dba8c1c2a100c202d48ae86af06ee1a1c1b786e7062e08928b5d16b0dc5460615c833aa2ff060c8b8517d8f661b8a362c7b50d8945ee0f28270a2f31ecc3985177888e018c0d480b50d561abc34086870e8a1cd4232851907d945d63da86aca2e70abc1c38370a2e3195c8b7c08102cd45b61c28370a2d71ecc34a516985b60e628b3c6890dd5459637580b50d121aca8afc65722bd458e040915ea2c3076c112515f81fa05aa8aec2c5016a1bcc3d986aaa2b7013c0514e2b9c56434c717515981760dd28abc49f025545561cc8370a2a742a432451518cb217928a7c657229b02040b550ad8c4a42b28a5c4b1029212428a4c2bd06e1451e32c870d85b617b2348c6910e1945161ac8301220344043875143892245063aa864d0d1f1a3c3d7513f8d26443289ec62522661a4e34987b8a2770b6c33d85eca27306cc2a5513782b605e289ac75505ca1a3c3818300a267189433850f3a1e61c3a898c301225f1e9c37fc7b70dfd44b63d3864ca24b1884892468d8f521a3439083788d271a4c3d2864ca2571a043a28466a25311bc248512786ce19aa892c2f3061d448e0848300a243186c3398654a23f1ee434986fd06014476882854aa23717dc18051198c4a193288bd0c9006144560db854aa2271a4c38e51118a9611bc3bc910f8ea61242886c6310ce1442e0dd837aa2130dec19091078e3a1c1e3dd8706a20b1d443db87768e031c041bd868d0e41440e3dc91018f761bf287fc2e3060143f609d8320a1f71b4c3a9c7ab0ea51d8e3b187bb0d9d1afe34786bea1f31da43be8716a1ef1d3c87ac7bb0ec543ce3dd87a4a1e31a343858320a1df1d3c3acc7bb0eb143b636990eb8f561c02168c2df05a20322874c02b005a15ba873c1ef056e09aa872c637027612c2859c60d0bfe42ca871c3630cd509a615a8268a1c30acc13550df8a220f7421c50dd80221ca43d9867ea1b71ea43d587788aff18742bf50d98c620c7a86bc46f091d435628681caa17f111c85f50bb875642ea869c08508b20eac21150d1858e433e37187b30de543361b0866a8e6f1cdc35cc7950d71432e06080c5006143260f381e90c31431e2f285ed0562431623180c8a17f002400083ed217e119a3b6c7b30ed9430e07a8126a183143422050bf8e6242f63d98744a177021422c841aa17334fc2718d42a16f18841088584a16b14541b4866aa1670d8c858c5150cd51e063db8780a15f143433550ad8c9642ae33790a98f4a429e3dd87b8a14b18a43264165820a0592851c62b0c99428623e847f0061424e32685f305fd42361758356a09f424c8468593209d427e0f582b30475427628c847509c9) (ReplayFast.packedGroup 6 0x5ae69a81679b0a46fc0c18d8502ce461c16f8081057201a48b883710cb219741ba8327073207040648463066205ac6bf81ab1bf9059e0b382df9b0a17f40c1cd9b238905ae8e281671b0a17f40c180850cae0b7c0b5802d0846031c35742df8306366c16f8d931b2e0a8437191868307060c37391b91b0a0ae41ba832723c6361415c8375064e0b7c8e541679b0a45cc0b346e79b0a060c2fec2b906ea0c9c16f8d98830736143088605030617f48af8d551ac647bc1c1833a8bfb035c06a8d8505be477c6c741839b0a195c308860503060a741b883750bfa02048af816b1c460cec015838304e2360c6d745fd9b0a0a741b882df1b260a842fe8d96830736140c191cd0d5f457c6c28e2302cd060e6cd82df1b2e36846c98183088a368a0c1c2df1b4201f46c2805d016a460c35781831b2a1e8c15e86e723460dd26cdcd8505be184430282af06e20dd41c1914706751b8e32b90d305be017422e91fd240200b41d2914f1b3a365c6cf8d931b2a00ec06b806f0d2a1ecc3718d9b232936c60358e0a9aab035406b8db11aa937c62a184d10a7d060e16f81829b4b0b748e14d9b8b1e36926c2c2df1b0a366c32b808123a137768bc86949bab02048c8816a85bf0b7c06b80d91bf6375416f80d51bb9375e16780c89bab0b7c06c8e1a9b6b434c2d742df85be47126c1cdd5054a375a16fc2df055a37c48b98375230a0cc46c1814d1b6937c66ff824305bf0b7c57fc2af15fd37761578371070645cc6da4735a31602d2398c2a522c10b7e70d82df1bba0b7c32b91e90a8614fc89584a50a8a37c439887349bd71ccc39fc7b50e7d37762218447089611148958e2a9b87020c15580c8883f021420f473580ba1cd216fc07905be370c70c8e1d1bba385c0d4806b22a20ac42f08e030b0e37ac15286aa9c33195c22484451c4d383607580c89c17130c0a14d5781d6355a355c05d016a1aac3d9869500de001c8b24e03810609b416c80c89bc703ac0e54dc385be385c23091509aaf0e3c0e442df87ce0b7c8aa473587ce0fb41f8839b074248046f18e2e85bf38746ee81a922a2111c16f807900ba117470c83a10e6a362c2c78e208e6b1ccc39a87b50f461cfc3578411016a10a41528d571c1a37aa16fcdc323e6382c16f91510cb20aec8bb8e1706e2380c2f642df85be47cc8fd91f7230e195c2a186110c0a0abc1b88375070612fc19d51fb85be47cc89591c4a3ef382c16f865723e637c42a14e0b9c1647128b6c0b50d561abc3d987a30d2a1cd48b683ec9c1747dc8fd8e0aa4070cc41ba51fba3ee0ab432b82df23e614fc2a28543094a01748a884470bc2161c8fd52018cae47fe0428422a3f71cc41f851f787ce47cc8aad15522a11cc639887b30e8a11a28f9c2df23d3118c8a851c380d20ab406451558c1a18148aa5177857647ca895c60d0c0a0ac42f0912b0b5545b6004806ea2ab0ac48e1512b8cae117c25d85429c1b0aac8f44e0b9c3646147054dc381aa035c06c8e1b1bf645cc6e14e038706380a703c31706e936be6be814d1b5d0b7e16f91509b7f00d40494d8b888a01741d083ee9aab035c0668d549b1302d489586aa85bf0b7c6c48d8b057a38726c5cd8b1c3a05346e2916d1c19362603c86571b12021422e841f084610941cd8dbf053a0af470d917723ed36fe6c480850cae117420f865b08460e9422080232401362627182df1b12386415e814d1b7e45b470342df85be387415e91bd1c190b7e03391fb23ee0af41b891bd09c6196c32b91ff010a117420f842301920e9416f9155088147ee271865723fe021422e841f084610941cd9203053a0af48fd8e1aa407138c8ff80850cae117420f865b08460e9422080672403196406480e50bd947fe70c82bd237a381a8fec083056e09c4017865708ba108a8fdc07922ef03648bb46b58d6a02d26c4cd8b09c63622715c6571c5547de32b8e171c3a434c2718e18a38f02d435587b323ed060e0c191c71b4d42f62a390bca3f31a643a4468780ba1a1a716c6ab0169389e7138e2ca3ef1a540375165a2ca089a8fac5d116f11e7e3db879f0bf137c625d8e169bdb196c32b86050cb2183c03d807d1b5e37bc6f690d3095613242ac8df10a8e259a8f9c5a10bc147c62a38468a317462c11551ef855e0dd28bac011016a45d4341517b810645ea8f6c2b10bc10a260f28288a3d7019c25f81428e5b1e8c396473b8e361cea8f4c07f051609b2356c6ad016942f605a8469217a1aaa8f3c2b10bc90ace04182b2a3cb47741bf428981060a2413751e38296359a6bac6990d49358e157837084cb01ec1324d5f8f7a1c463db871082cf1974040865702ce196c8a780f7033e021c8af8d631abe053c6ba51e18e9a1c6c35451a180fe039414791a0a3bf45cc6cb51dd8f521c82159c1eb056609c259bd1dd166e043c4fe51dd821a044c51751db88e2450a347c68f0ea9476686d854aa3ab189432551cf8f7a1d963db87648f531eac3d446b38d6602d26c2cd9b22be36128e5cd83228f457c6cc475f8ebe1df43e047518f6e1d42889c1490601373617283008307060c8e245fd870636620c1c2db030617f48e683708bfb366c30685fd1bfe09242c0915f0c221814121833f1b9a388488991470aea2ef28a3d147057e0bac3878358a2270b6c16a8aa28e1f0de4889870ea28f0b545484183a38a)) (q (ReplayFast.packedGroup 6 0x2104335521380f201f432b921d13160f7490d4841a47e1e9c3889213108148ae23d84a2a43f085c189521d80f201f430786570946487290cd21f108201f491f87a70eca01e4470922b12a248244c585070ea21c44368807b24322024050922d246148ae4e8807900fa48ac274898b0a0a0f5c251526187ba128a92fc643099149763218338a4b70b8c190525986be19aa92bc2f3062149561ee8582a4a71c4c8758dcca4a3145c27d524f8cf219aa920c1c5072d238608488e124822542470c10900f201dc470880902fa1b4c3d4923e91c304244e886250242220c32687a70dfe3734470524d8ad200c2925c6630bc9492633d85e489d3146c274522b80f201f4236847b2455491e03c807d24124916238910fa21e1d9a921c5f706b9490603c807b247e1e9c3888751092248b62fb922ca47f44644e851698cf645a291ec2b506e148ee33d866aa4731ddc3bc87510f5212442f8864ca46748cc1805237823e128a91ac5690ace00c2919c5f30c9948c624783b5088148be30e866aa42701e403d8365242548b61ae88e0a45713ac4c552298c9a489e8ee837a8387070c064522582420c4a911c11502f9488603c807d0a06142c90e521f925627162e189c4a43b262c90dd20912a1486603c8077036605ea90bd1b10d9d26d64da85c1138948561b48841908217144e2521391c2220c908c2e506b9483e0f2826aa41b01e403b81b702f5482e3d4864ca41311c42755207856a0dd2902c0610e72466c8b3919f0016089a8fdc07f01c603228fbc50709fd47ce02980a4a3e31a8c3994ddd874213ce1f784c59bba01ba0b2c45f098a059427981c30a7547a602f84ab0f2e1cdc09e51e38076477e06b806ea3a3011c05251cd81fa050229cc539090213e28e5c0fd02c505962798164a38b162c2ec51bf8206058a8dcc0d3008210bc04951a38d2a01ba8cbc18f031a36fa8cac38703a1464e0c8866aa32300e4037459d805a03e407d84010b2f165c2ce8618a317144c33551878e760fb28c2c12723070d9c1865177a2d6089a1c6c393071a19aa8b8c12b0a26066a8b2c08f0b9602428b0c6070ca938ae7158228a2ab0bcc186515188be10028a3c4490ef944ae34f874d08d1439e2f1866aa1c30e0c1b650d580ce0322868c36905314316093812f01f20c3285cc39d07d9427e113800f07dd3c0e199832f0c3138be150858d0bb138b615e90c49c5746641f84e2785ca0d5a70ec42f0121386e33185ec9c330a842c690d1044d385e255813c9c17045c0ff80309c0712fc0a34dff862e1ada6fec06f1bf745ac3984ded8d3201ba6dfc5570cd536be310861b06a91e862c787a10dd5368e1ce83ee9b3b0af46cdc461019136668da87488523014407182910322028a6cbc3d3216615fa6c7c2bd01911eee15e836c8deb0a7c37a469da32e1a721d4c72506f50e9e1d483a70c311ede0d4877c8f6b112c23347b38e0e1bf23d5c29f04ea075c37ac6f504cd15263bd8548858b034401f828105891e8e0a18643066d0cf68da8224866b0cd4305833c8f4346641f742c580ee0b123cec06122c91cd603087348dd30aa4374468180c61a023cdc44923e11e6628b8dec8f2f113c8c947958a2a43523c8c0771b7d1b9615286e48f1b059c85c406f80ba01ba112c0610449024e03b809284cf01ec133415d80f205720afc07902bd0fbe03183ee811f01dc047441380fa104a1f6c06307d90fce03183f287e3018c1f8422980c208a2116c061045908ae030822a827b017c09e441180fa1042048c0770121025603b8094882b01f420a475d8f561d72385c7ab0e151b463db86d08d0b1e8c34247858f461e12370c7a30dc11df63d98e2c8cff1ecc33f473d8f661e42393c7b30e791c9639387248e331c9c38c47058e4e1c1236cc7270db11b0639386c08ef71df43bd47698efa1da23aac77d0ea91b5e3be86d68f071e6c3c6471b8f361e0a345c7bb0d15173638d85cc8f1f1c6c3cc47898e361e223a6c71b0e991cbe38d872e8ee71dcc3cb47878ee61e1a3b8c7950ee11b6e3ca86da8d071ed4341472b8f6a1caa36fc7b50dbd17e63d085f88d171e742fc45cd8f1e1732008c68b00211a1634280108d071a0c008467f8cfe00426c2c2b504e11cc603087309b07020c8734d7f81064382134c08304d1106e042841a815701fc05540a780fe029a2c0c61d0b010c46310831086271884189441d810a1072210c085084108ee034823a84e3020c138426b810609aa136c08304d909be041826e89f7195c27d44fd8cae13f227fc65709fd13e632b84f8828f019c0a340a580fe0292051c07f014502a603f80a8828b019c0a2414380ce050a2c2c61d0b09160e30e85828947187c251430f8c420c3a18ac62106290c36310830c8cab186c32a4165810205920b1c08102c505a604081688a03195c2804d5580d2427a6a1c1671a8534fe0b38d3e9a77059c69d4d2f82ce34ba696c1671a5934ae0b38d2a9a43059c6904d2382ce348a6a3c1671a8d065e07a8140832b065c33481949a6b0e443354d339a6605c40b78ed89a673c0c0b98f5e8283019c0a0440180d6100257fc53f0a82120427f47438e361d0a373caff05bd1b0e3d986c28dc700b41f246b182ce34ca357c275231d17f615b85e08847117c2d7422780c2089a05ac6b101690b7e8e2816b049e37fa0c1c4d103a1) (ReplayFast.packedGroup 6 0xd3440e82eb0c5634d441a81131e8d34d61a6861f1b720d8c69a8eee9b730d3440e82eb1b721f527a3cd6b06013d0e91c854a9ddb170c4224827919a4aac4134ee3841a0a52497c2e3021a0c02466c35306ba24bc44b834d10b60b8c46687e51b7304344b9cdb90601233642d82e300fe02041b190a30f4e1bfc18081090226067428988cc925f0d4c1ae892f254a0d341b18eef071e0e14771897300fe020c82f82811e2525ce1a685c512e53b8e03f825f1e2e22dc4b9c8871b72475a497c34d258202dc0128015024a24bc1c783850716072c9598ee312e63d0c434861f0a1634d24b9c025002a049403f815b12e63b4c13b8f749dc70e140128015024a020c0408fef02b63dcc4b9c86921fa0434439492f804a00541a6812506a60d7494e892f0fbe25cc771825f10193b8e3ed8ee31b723732771c0c1010a020c43490fd0ff23b8c7c9813b099a1fca771c1491f66138c7da84cd09ae14ea4b9c0830102203412f8f8b1e8e05247e9492f804a00541a68125253a01fc0408efb1dc60d344978025002a049477d825f1dda021404092a109fe13f487e897308da145c4aa9171116d3bb60128015024a3bec12f92ae925f009400a81251df6097c94e892f004a00540928efb00fe0204771cf431e923b8c0a48eec9e9309dc13d81751faa09247e84f4380fe0204762827704f63d241248f42925f4abc28385cb125d3c5e13d82751e2d40be3d386ff23ad3c1e7838277205d3d56042807f08793bee04192b71df605c40b98f549df74adc03f80831d9a05bc77d52c1817e0dd416f52afa55e203295ec5c5125d4aee2388490a1fb02140408505258521a687e810f021a21a287ec7db02261fba7f6c63721f90d7647688bb06ba3fb4409815b13264aec282895b257a0bac0428081022a0c0437e8703214e1d5489489770902278c95c8500a57723b41ae8fed1026056c4c988bb010a020495084fd09fe25dc28b846d08f6256c8b8c6370276043c25890ef09213fb645d82eb06c601fc012801501020d344478eef070a0e4416f8fed033a04ac30f866a9fdb144c284895b132611c40898fe389223f861808ef18e0a1d5a777c07f004a00540408ef086bb01fc012801501024aec4098363069a0d74960884b1dde0e3c778d17103293bbe03f808301023bbc4eb825f1de20a047f64eef80fe020c0408eef1fc209dc7f1435d869a223c45d82eb03e209248eb86fd23620d74963884b04be275a963c363258b01fc0418296a58711ec27f52c186c64afe03f808305314aee95d92bf02da01fc0128015010602041a68125111e04347628f4304f63d1a95fc16d00fe009400a8083010209241a68125111e04347628f4904ee3d1a95dc84b00fe020c95d884b06c201fc0418249052d4af61a6888ea5770b4c14a52a986ca4aa295cc51722194aae1b092aaa56f01fc04180811de23f4c0ba8f46a56b17144154ddd889a3772959c5c510194aae03f808325554ac69528822a55f056c4c752ad903a171444352ab85a60a5a954c20905314a9e03f80811e9743c47a5529b8c564a9a878d29b1eb605cc77f4fd9a1e21efa7a5cf4b1fb14a9e19086918c9a1a443d852598c424962952c5c5116d4a8e28d84e6a5430214040848109fd4a7e3d98320a21318ac1759108a53b00940a04f4b9e9605d477a529b82de05c4769529980a6029a94bc6ff050e0c120f6c1ed03de186294ad09d0a321d943bb854a9bd711341d083f31bd61052949c5530a814a4603081d50cfd4a3e2838882a51b07540fb528b81ca0a2c05352898c5a19ba943c2af250b0e1c1b6509386f61c7c39086ff0f52424a3dcc7b90f494a0e21484271da94a0691390a2a39f473c273527f81c63b6a192c447098a0fc218ec31d0be60c9293ec5bd0f5549ee27184108de31e3c378527980aa04aa93bc5a1047549d633a866aa4e71b243538090a4e347e4233526f81060ad4064526d8d061a5a935c059006149a63208618a4cf11542c583eea4cb130c07e8144a4c70bcc1b3830ea47f0ad41b6522d81ca029a1cbd0eb0e41063e1cb818f0cd5488628a80a1033d268e23789a2a43b147c34492158a96272e3bd87c093471a2424887530f7d262e104830c92df19dc33549518a1619aa486c62523b5220e24084fa825f03dc0b14129825e005c0944809921a20244a8484187a615fa404c883101221044e5807900ee262c4d184d312de043c237817d21f612424c5c883101201e403b898b13a3043c0be498b910620240d986d90efe21044e589d10a96147c26a896e921b220c40488411396274403c807709b2133c4d1896f0a3e06cc89c817b0da21dda441d215131621044e589d100f201f491089a309d21da43e0888312a2133c344896e9107274428d807d00f213a43b287770a961d9c3ae884113964874486867708e2491c916896f0c76044c441834f0ca948b64e8862f029212c2910c841139648544c589d100f201f4910521d9082272c4e8807900fa48744d1922189a613644b789510c5e149490487690f8219c290ec9d100f201f428d84e90eca1ddc90dc1bb0a95485690a85090cae21044e592138c36484a90cc0a10535484e339866a938b181c2c049b58c2a160a495c51b0a95210642089b489db149427648e18ea2123a420d219134619e4470923f0f4e1d9490c89a32442271449592130c3a))) (q (q (ReplayFast.packedGroup 6 0x4e2a373c021018609c400f914f2312019c0328d211a4603cc0358d3b0046195c06291ff1a7e113437380691a560a843c68d430a8612940d382df1c46349c6ff8374a56f0d9495b4eed8b963bb29c8c24f0bd14e3e2c992eca71b01e403d9210a717164c2d78808a7131a3c85241c5838a4b3a965c63925954e1e30a85aaa70b035c97653838c2e0cea976c4f325d908b60ed822ca70311bc2594d178c6618a43178d16a6ff01940708e2ca3a303848e8537d88f613ea9bdc56d0061454e31291530cd94de633d85eaa6ef0e7c21384109aff07ac6bf5375808a15dc1df537388b613d429f51b781fa46da9b8c50f06d2493a9b7c1e304754db602980a29fc7072c7f181c8a5d3164c974536b80ce3e7a370c6a50dc207e29b4c51109454d9e30085fb09914d96238848ea6c711c447046938d2619b21c8c3911fb54d861d09290a6bf02440b68162a6bb13d40b4535b8ef61c8a162c28103aa0a84162935b06ee1a9437091b5251a089417e831706a94d6e140808ea6b309242c04fcb80d6019c7e5532780d24c9a9abc175019e02429aac61309454d4e2c782a101b648141f9800d001e4bba9a8c06b00d218fc2d5478d8a2e0314035806700ca008c00f860f0c0a195c6909201229e1324255878d12c14d3e032801f0026188430f812b1a394d361408092a69719e42ac5349830a07229a3c1d504494d1612f908ca68701ac03386130c0e13229a0c7570e0a0c1299fc1db0f391bae15286eaa67b1ee48ea533b8856104299cd1b5044d34be1b68eac8dcf01943738d2ea66f007c00986210c3e04aa469cdcd11a54cd64358dcd119d35ae6b58dcc83bf1e9c37f90fe83bb077c0ee868aa667192434587a4934b266c2e089a4a4b3007c009867b0cd649641b18124a65315942c0532780ca0952858c62121614c9640781b7122916b637f83048b5316b430385a89fb702e40e84ef79dee3f6c0b98f009def05d40b78ef6a6471a3c86b526188f2144493052f78c7e4bda985c6250cd9438e33d90e2a60b028422052fb8742104241ac8350c9d20062e48800a56705242a5511d817243be0e893209d0f1c046e6431b89aa136c18d434f86964c5218dce8721de04ec18d814b029a0d3c05c81d100d6019400f801308160ed4959911d2652228288ec46f223a124a959c01f00264ca445550ef86363a1c0a5814d00d601944b284db081624f41da854b220a125a743c31b069e02e40e8806b00ca43bc743814f09b6102c97d83b5260a18dc23792b309253a1e06280671d0d13ce007800709e543be1a780b903a20314033930b1d0f15047ce431b818a019c032831b0a8239b218dc34f01720744035806900ca3a1c18b813b11fa259498284db08164c8c7448e7d1d060ed4992858f063643bc9938e809d0f0d3c05c81d1018a019499985411d0d4cce1a7930b8172074400f80132616136c994d32902560d2c990472b877e1cac34b532180ce0194990533186c6462a997c137026645d2996c69522f20fb28f8d1f101210d3e33b806b00ca4cac26a84db08160ed41a986550c4618e4992907d069e43bc2c79088a1df22cc4a7896d08de04ec877532b8c7a0d247b953298c7a0d1497c53278f7616b2992c0c50c761502991c0b900ca06ec0e88e86a64339ac9908e4b00ce0194730c1491cc14c860338e6b00ca39fa98fc01f0026049c1b3812a9cd739ac0a6814f1e6939ae7ac814b1f2d394673581491ca14c760a69010a63702e40e8836303954c6603380651cda3a1c0a48e52869f02e4034806700ca007c0098e951f62052c0a690451ede401c095834f03a14c5e31c9120a0fb01ac83e45498ce215243e05315818601a403383350c7a3dcc1b85313a21a4c461bc930f8e4a1f0a983c2e30c6219c43de87c30dfe1c9417f930706f148861b49220a61b393c2c78e54a61722ac0dd8898a6131bfc180530783e20afc12a4f3b829a053c79d530592ca06ec47e530382963d72980c13b25ff3e447cf858f1f3142c61b390b0a5fb142433552fb928e06ec47b50ef896243bc247500f80d6019c0328fbb1d4a053480752f980d2019c179833aa5ef01ac03492f58aca16aa979c46f25e243bc87252f1822644a2977c2a10f394bb63408226a5d7441c1bd52e98552089a973c4651bdb37b43a452038572480a972c43525c70e9420d415f89c6057a970c48325bf0ec430c50bb89ea42ea116c2a5045914e628384170a714b760dd92dba44e193a96cc7530e414b5e22e83b1083928b696b810d022628b296bc9fb021e2cd296ad2d50fae044c3f652d5821e043443252d380ce050c01280c88ec71d8c0bd52d18c4e1922866c6430c313f8e33e90cc8be317c42f98fe2a59f143c2ac52cda25e0c0a965c3531ee54b262b2857ea58f0bdc08d8312a587146c27252c186d2028414b52bd87920f6c01846e3802e1b8a95bc07f0106085c14c5177a2ee01ba959c74f0eb212c2957c10f22514a962e2884aa2e3212c7f7c5c513ad3f562e489be9fa342c44b94fb5821212427d9d2b30fa93e4e04280810a1213f27c5c6390ca93dd609d8fbc9ee719dc32a4f498182021404086090a8214026dcc50d1ea934d628a843c92e7172c95e48cd8422160241ac7a70dfe3732413ceed10650d76960835306ba233441392ab10460d3469a88350a2636e241ac81d05d620d408989729a6b) (ReplayFast.packedGroup 6 0x66c027812a9bef37dc2c054bf817a1502855d0ab0c991d9e3b3909ca83b1ef4a0e54bd8422160aa5dc11d04360c4aa5cc40904ad5076317851f283952de23a851921c952d62849212a9674af42bf4b5f82262d7aa58c515242552be22d841ca95b044c95d54a78c7e529aa55c2310b5552a632094a787f616aaa41c1bb06fd51fe2e28a78a80f501c2e585c31581501e63185c515492caea038b2aa6c74d8ca3f52698c3a1594934547fa906170c2e28aa8a54711c4951546ba8fe51aaa52c2130b094c1628a809d26092b5656a8cf2a9470b8c315831ea943116c2a0549f8a3e4bcaa4ec6250c56189c5e2549b82860cd2a4cc47521c9525ea4b8b510a322d1aa4bc51f0a362cf2968d1d525a1525605b81d11ddd524e05e853aa923020403f819ca91f18ac3148b7ea91b07440cd548b8332067407181d0a9130aac1355487874a1072577caef0b86171455a4aef95de172c648540f847e1952a00d40f2801521632082370aca169aa41cad30b9631d2891c46d0bee448aa40c51f18614c46988866ea59b4b34326547f8b8a170c555547d87ae4b22891d123094551ee38f837ea8f346ec2055477821a0c12a3ac51f22711d9e3ae8766a8e7050426454718b8e2e4aa37ccd30b922b32a36c1b302f151ae63e85cb15b551a62e48aa2a75304340d893a8a8cf013c07280a2999b149428d8ccca8cb06eca304a738b8a29caa31c525198d51868ec864c840315a41008580a74319340f893a0a8bf11742f4545d857e4f0a635c5c318d5516e346864a8bd7173c15f85eaa8430afca10545982264f3aa0ed41d0cd9515e2e38c74a8ab0b546c954538b82321a849c1ad21252b562e28ad4a8a3170c592544f8b8631caa26c113275d512e2e48aeea8931714572544781c6028aa22c5fb0bfe16929edd1e727b5510e22e85e4a8833f8424b47878f0e1ce2a1fc51f0cd950f62e28a7aa8571704a15543b85c618d434554398b8a32eaa1bcc2b0b8a2a5a926c5850b020f849264abd957a50dc2e48cb0a86f171455ecabd286b170456051e7a3ce17b28f6d1ed0bd927f64f285c513f950ce68c85c515e13bc62378ef121fd50c653985c516d550be53085c5163550b62b2864127e9509ea1385c12859509ea138a4ea7a74f4c851542d8b9227c26c8c2e31b2150ae2e28a9ea8531704a13c5c513dd5096339941ea847021c0bf4b5f9fc24bc2537ca6d14de17245af5421835a0dfa6ebc2dd1bad507e31e834b0ca929b62e085c514d950762e785e4a83717142e18aa4a8330afc2f454178b8627a2a0ac1f528270b8c17f52df875e4b7aa08c6610bc9503e2e185c51565503633985e4a8174ca42d4823d0bd150260f89328a80f17142e18a62a80b0afc2f653ff88ba0322641d3ff190617242e38ab099072b842e58c82a807172c512540195da172c64753ff8b8617042e28aac965729bc2e58b2aa7fb01440524c618b8631829fdc457231d31862e08c60a7f30afc14953f7822a4eba9fac2370b554ebe2f893aea7af0b549eb4c7b98f633ec2e38c7c98f7170c2e08c7aa7cb4f946864c858b86170464253f38b822bf29f8c5c30b8230729f7d1d105354fb69da841ca7d72ca42e18b5e892b446c24a53e98b8e30829f3c2d50bd9444628f9110a7cb171c64753e38b8630729f0c3b921ad4f7e1d5845908394f762e085c314454f6e22e85e0a7b30ea43e153d7841a0a4a9eac5c119f94f4e1718df8a7a30af42f553cfa74219329e6c11900614f2e0d98a1aa52b06cc94a43df8a220f7c91b520b8c4a482a9e4c51107a2049425153c7805600b413880c723fd4d6e9ad837ea423056490853c5805a006c0955231814248c432752d1a5a22d9a181c2e3060549d630d92748907120c01853c3a3ca19329e0c2d505354efe318866e921b042448653bd821205640ce53bb876247fa918c5150f4e1d4491853b985ca4cce2af8627266544068808e26a76f47548798e26a1f343e4904512f9b9a44bc8ea53b587620e942bf41ef83de07942c053b3a20619ba9d8c3d325914ebe32693ad8f4e4eae37f875123893bc67788490a7531c0487f53a38aca4e8a9d3c1b702fd4e962e08b62a74718e42d24c958a36147c64a53a18b5a1e9a961c4850c3143de23892c321ee123a9cfc7570e4a0de2664c52519914e76242813f24bd4e669cc8d04a7370e5c1bf53998a3633ca9cbc5c117094e5606f8d88a7271704613538b8b8231129c0d0f50ee94dfe2e08b52a28711bc8a15141a282125a4b7c61b12dd436e86d864ea6f3484488091d6a6ef157c2e885bea28718a48a1535787aa110296cc37b25b244a20efc1df21454d361e9840aa6830b5c9bc530587c211028a9c58f22a54b9e1068584a4ef4d0424b5259836e05e28fec5c1185547a65a985c116ad471688d8490a32b1b9c92c513f81b24b9a78bc631227d382e1078e0a9e0f3c5c783432581b20c928c4c1ab23d13d2622a91c48b3b11842ce4e238c524e0270ec07f26fd37fe07591949b4f00fc9a6415f8352057a6d0c0392519367e0698e1c9b2b0abc70644ed88ea13b26c9c6790bd9350e06e879a8f3304c43cc479780c61e5a2abc44526ed0e462ab83909a7f00f49ab4d2b8a2a4c12693c63b1e91348e07e8db09a430aec93b4791819a1e423c6c0790cae01f46d090d31b3e01ec6ca82b31b2647f46d3860d0c0a)) (q (ReplayFast.packedGroup 6 0x1854303833a8ff701a403282db04b111de09d88aa83b301a403581d9134216a42e7834f0bc626aa0ecc34f094a137c4d586290c9a1e943ac87a70ea211dc0ec806b00ce01942d8858d0b1e266c7e684b3096a4d34acb846d08ea145c96b89810a0a13e22f1d0ab136111de2f1847705d623623e5c0d701aa0df223bc7fb13423f2c1f481d90b22178c110834f094a137c4d586290c921ebc35f87a70f02019c3cf84771f561f2c7e74fdb84223e923e5c7cb00d6019402d89a51f761a4401d857b13360f5c2054fbb80724a448d14fab80ce019473749a581b203740aa47fb869e56544d545e3869e26ac2f195951341178e455834f135618a432487a50eb21e9c37f81d9017201ac033806513621fec1a1834710ee07442f18e671f3212cc0a7911a8bc70d3c4d581d90bc626c23fdc06b00ce3eec2f1c59321590766033806903b23e9a174c5050cd507660338069094a0d3c4d584df00ca396c31481d9029e3e447ed83851f510766034806700d63eb40328e5b01723cc424f8fab073a00ec0ec8877069a048448281d10ff606c47c841d980ce01940348e5b069e26ac3e580b900b6178c4558347120a07447c893cf1e8e06e40ec82e90d2349b403745e385c61a44191434f80d2019c00f80130bc60d3c26d8947134a0d4443b812b02263cc24d2c34f00d2019c2f18fa6869f0d3c4d288aa8bc7178ca1288aa8bc7178c4d2c4d5027625922f1c9a510ee0d44034806504b201ac0338fbf1f76163c4d086392b22178c32a49a585fa136c43b801f0026251c095811300d6019c79f8f390b1e2684a8889a4ab330bac18f559792ca15fc1da83d721ae251aacac06b00d216a42e790ad1361564e32092f8aa23159403580692a21564603580690b51563e0f6827082c314240b0516986be45a2a75c51129d552ee1b394ba838b19f40e24da781a2369a29ac5030a69540e2849502a8f703d40a142c5819a0b12997c05f265d063e1b1818ea737012c88b5297a7363732142c285252e51eaac6c2d50412096a7f0d2f105ca3f824c5c3651315139e23a815b09cd562e2bf82012579562608a8dccab0f0d943355585a26e43b46e65583821e1242ac0d2270c9555fe172957d821a3d1a9e8c2af27a143ee238810f092243ec89b557b856238328f6d1ed0bc923362b288ccaaf3146c8865543810201fcaa1557786d2028410693c0887f01fc042843eaaeb020404284feaae704fc19d5571867208fc19f556f859e177c2f443e187c25292ab6c0e1014d556e2b383cf0afd5546aa5955aaa9f5544aa7423386760ce41198370aad71b1434b55699f7240340a68ea2a543142495055678b3e18629b1c7a726c6501aab2c6410b55330e1f18cc2aac715a41028580aac30acc2d3955f8bbe09c2aaec19f033603dc93c4ccd80ae04aa64bcccd192e339a950d2a12a6a00c2a80c5690b01345e68b9500aa930a6414d82cd04e14ece1b3819f0336045caa44e61a766475a29ac5351105392e7358e7f1cc2392aaadcaa32ab3170c54a555787ba1102aaac27506f1554e1e7847d094555462e585c517c1553e54885c3151155362f98670aa97172c2e28c20aa9302040185547aa4617a2aa2cf0720be3c4c140902caa8702dca46553f810a54fa0b0c367022e05840ce550382c2540a866c4812199550657f84fc9b3f01046cf553f874a00c21d7c3af083554f60a1833a8e031c0417f553b8c2613faa50d4a109fd54e615e85e0aa6f0bcc86647a38f460cd2a9ac50909120584a9994af09fd54ce284950d09f610740b090caaa63504c3d9925aaa5f1904a908618aa5b040430c552b81760dc2961c643258554a62c086150ace15a41899527822e00c2a92c2f505ee00c2661c367079e330aa90c2f92a41548e05d80bd0bc1548617d8030aa3f452416f50ab8c4a42aa349c6250d25330e090951c992f147c6614c95992a325aa8ed2c706260bd40184ce998fe103c67441ef83de09c2a8dc9b1132a14644bc44858c86121417d8618a49f143c9275519814234d2650cea31eee053c8064c97992e149465055178e161efaa87c63d2a1d49d62879274aa2b03e407d8618a223044c8885513817a0742a88c6390b55543e17d8336aa1b142427c550ba202475aa84c2e505c62dd2a83c8d90a3e233aa82d02f23a9540e24484faaa03189c66d54f7804a53daa7fcb89027630daa74c62f29d145a61a69168a9fb06b428b92cea9f7538c18654f988e211bc61854f7802a04aca48475f8c5e1d7c33654f58a2e0712a79d30f0cdd4f669ec93bea9e31cfc3a354ef817a150aa76c1ad23b12c962e38b248733171c55a42d18cf60b441cc537b8ad64deaa75c3d1087152ae2b694aaa9d3429c2928670a9cf18bc09d910d0ebf1d7c25843958cf60e52a72c6892417482c3df54e383fe083c01854e18c8208dc2b583f70b55537e1fc85aaa8971704a2554dd8b8a3142a6dcae30b8a34328f0d1e108c953662e485c115d9535e16e85e8a86b1724a1a45f98c6e0b8c2fc54d58f660c023b8c0b50ee214ba8e7c62f08ea14948e78670a9a71d4489454d185c6044c1805449a892343aa67c1590331485690a8670a20744348819412a903146ca4054cda2160e5c18054cb8dfe1af296fc45d25be47fa6cdc06b1b3553260848496a98f14642a554c58bda530e125840a9fc3044c7f054c18332) (ReplayFast.packedGroup 6 0x258622683a107d90e2607881a102b90e061c483810cd525060d58e16924341f438f49058a0a4df2477c3630c3e462a3afc62b12de3642328d1d9214916be3148d6a8ab707642ad85af214a1e9485386510d122242328c55b0b5e0cac328875f03b2539485287b10e4a22f41a3910b12351d7e195855b0b5e19443af855b03b216bc28f86930b9e0c5c323924906a91d7e2ad875f0b5d215e39683be8ebf42943d287590c52191c09d84df0ebe3eac482949913291d7e236847b120a12c2328c1d9214a1e948538647018a150403386510d12137c09d8fbd120a11ec7d5465183b218a4323806900ce539445e84df067623bc30b82e11ad655f408488150a263daa2d7c55b10d616bc08489790c4a35ac46745af8ab625e406285410b5e076479e94ed223116be323890509be11ec28289208ab7156c4ba85af003e004c26d812a8b5f156c4ba886b0b5e044c26d893c8b5f156c4ba831b120a21ac4bc80c50a820cac0ec85af0ca23dcc0ec855b12f221ac19580c50a8225d418d89050b5e0d4c328c8a505c6533447e45af86360d2c05c806900ce4c8419d81cb0ca2185c284950709f605648a2455b83b2156c4b0888a8ab73e0419581d900d601a403385af0c6e0b8c09d875f0636147c26d895d08de044c9788f391e621d3c345855b0b2216ac4e7475f8b5e07647ba89de8b5f3e04062854106560764033894110ae22e480885af0ebe0d1c7de475f80ca052c1a38ea88b5f3cf44ef862f00d601a40338f831ede1d7c1c285af067d3cf603393191f3a3d8c0a68f3c9f3b052c0a78f9ca023076405c806703a2245498c81bb1ec6052c7ce494183b20c6c482883d12820d2c88e49418dce02e41a489409f03076400f801302563e0426d88569f0304240ec831b13be222c4748dcd0dfa429c34445af80d601a430a88e91b9a1bf4853866d0b9e164c2d789c89eeb222c17188ab82761ee63178fd90d111d7e033875f1eea22e23afc88b13be01a4033833b05c2447c344465185ca541a23bc75f0f7a1f043a8877b256644a2195c477115619443dc80c5094a150418d8f8103b202e40e881bb20220d54195901a8f7311dc4558f810ca20c6c445806900ca25d432188b9260e277a328c8ab22361ee423b80b9003e004c26d8651025643ba3dcc9750c8618fc4e484cd0f71446e45581d9094a215c23b88ab1f0218f40ec851f117a02e403381d1037604ec3288f969f03076448a831b0c76246c4d5c51f11f922ae23b801f0026191c4d588ab11fa190c266835502564472455c477135622ac0ec851f123526c6a02837e935707640dd862292df07c412a46238c4648a2455d13d0c46076423b88aa928f3ef498e8ea89157519448d44778c46076423b88ab12de26ac4a3911b12f2265423a90a50f4e1e943d786ff0eb21dec258854b029226c24a3c47712de22ac30489470a0a446c4bc90a50f4e1bfc7c0511b935644f4455507d8e2226824a3c477128d3f2e32384de92d70b8cabe492189460f441eb89210b8e25aa4d5c96f03b222ac23b8609120a26ac28f8faba14a1e9c3a886ff25e225742828f81936204247b5c4a307a20f5c49b85c7138126c66e688ee935711dc455896f12f2188c304864d0f4e1bfc38895071b9a044c49e8979120a145c28284fb02b2541c4d0c2e506b1266e23784ae92df076423b886b018a01ac03385411122147c4b78fc9027641f41a3885092df076423b886b1122147c0628541115601a4033896f1f62266c8ea87af0ef6076443588910a3e01a403380c50a823ec40328e95029a152a4cdc86b1122147c09d88510d2619042c5888092df01ac0348965110216a42e7869292cb164c8a948ab88ee0764455888b10d6258618d851f112122ae23b88ab128f251c26f43238f3e1c24191494788ee1b9c05c801f00260c6c328890502562506990931b039614244b7490583b2546c28f851b12c122ae26d88aa91a70fa41f59174915711dc4ba85fb0dce1fec1a388b9027619ec99881d90172019c00f8013101e04940e581b3021a3cb243bc3d70afd215e4ef851f12e920f6452851f117911de266847685af19ec16b85ec88ef18fc321863b08ee27243dcc88b12ae007c009812b0226277c061806b00d223a41ba8dcd0dfa3dac7c090a70b264a2223bc63f0c86188c23b88810c9a1e94383889110a2030c035837510ae0bac855831f0b1a164c84744778c8611dc2f1d44d114111de31181d90c9a1e9c37f84770bc620f43d387510f7252b44ae47b98a361ee241ec6230c9a1e9c37f89410226234a2f1c3630bf61b9c284923a88ef4b5487f434f8c86178a0ecc1d912ca11dc45586430bc60d3c0ec84cd12c90d3e4a38877069e51344d54477907a0d3c4d584771342189c0ec896500d201942668947136209540f8899b120a0d3443b811305c64b324cdc317069e0ddc4cd835493630d3c4d582bf05b6241446cc68d214520f61a789ab08ee2684313806900ca096412b82d503e220f46c88877042226c22f1c34325f111de1a789ab00d601a42d485cf0bc507660ec88d908ed266e10882091336172441e48d983b20d3c4d5862900d2019446c83470686241443b90a50f621c941bc837b057e05249d082549303052c0a48e8891b323643fd806900ca096415f84a505aa20f44c089b18b92266a4c0c905273e565a46cc06900ce)))) (q (q (q (ReplayFast.packedGroup 6 0x1b1439f815f02ba104413082630112022c997489f8c720d2c44f435d8b0e18f406080bf016e0214041835d0c8208dcab28615067e3abc74b8e8f25a611341d086eb094a46621aecea30b0e18f41ae8355010a3abc1d0844d01063a5c03f8e3d11760bf494e8e6302760fcc39987390dbe459c3758e8f047e090c7458f07007e075c0fb489f846e16ac30a833686bb0d1c1ae463d8c7a227c73c8d3a913f18e489092cb069602fc697463d816e00949d194990c7a227c1a983510696050473389231d0639e40e84923804a00540a491571c9d227e042807f1c7e3adc75a842b087600941a584d50282227c491813b1ccd52664eb85c1137d3e260148015126a0f9420790fd132539e601480151b724a842054d3b93c626fc69d80c1010a00a400a8081135e39e457f853f0a0e43f449a83e512b60ee475a4e79810239e40428ebb1f12147c4c989770902140231ed121018202fc013863d0bc208ec75ecebd0b1a3a429d1c9cd017e509475283531a5d3a6e0418e9b010a3adc75e85bd13ae4e8c4e354658cc64f9a9aac51107ba4d5492a5405805a121c0b191f6a7f70a6407280a4840b15a41029254a7f30d941048292a7eb53cc1bd492192420dea9f2c5ff0bf60fec9fa53a18cbe17b29cfc4f50a75470e8e185a6a71f075411453898c5646a4a0953858af617d417f5199a3320fca9bed1790e5147c60698961085247c29b7c429227d4cc631595808fd7170c3f553238cbe431a518ca31022627fa98ec1090cca199c30f8621292221a298dd08d06f209749fc518b8c3e0da48c540ab809e02aa98cc21726514c2e231957aa60f0d5412952cd89020eba959caa118ae097c5e852a189ae0f9294dc0d725350b9e1738300a537036c06f8e849563035c55851db8a8e06fa174c61f0cae0ba27ebc51b2615011e023956c9de7476c7eb8ef2a52303dc07d84faa4db144c25151558686455291dc6670cca06628edc1751de54766837858f2075471e15091a38b1e29e284dc63f29560ff4018509788aa4e3a395c03b073e10ac3959095819a01ba82dc2b704e141661a3823704a53d367a69059212a164c84d4f4d9e9a41442c5905a9e9b163c2c690969e8b3d1476b4efd9dfa3b2a7a2cf5d02e23d3277ecf4502e23d4a779cefd02de3bca7ebc1731fad464e4df884b03ea223a7abcf571ea21b8601f82810dc2369a8b0c02b02494376a8a8124a0fb03cc0ae4fd986c6066a7c4cebb09c63ada7a3cf8909563e1279fc14d1e7d2ace0a48ed095630a7c1644aad8e5e1aa2555c0fd02852aa6024812a954b039c0e84a9588b20eac2004a79a40a0fbc006c00d001e1e72525c29f27f528865258c4d03662882525c1bb0362292a531c5c50bb120c61d294ae905f03d40a2482d82264c22257d07d1566458455386291562298c418882d105e2a5485287a70f4a1ec43a887590e4a29e45548aab0cf22ab415f837f035a06c44f492cf0a2e135c552846f022612c425784931e8e04d41ce80450aee0efc17390dc955b2aa46c98aaa955320bc83e8ab322c22a9c54a8a89a14a1ec4392910a8d3b035c34e806e94f341f45599161154e42943d386ff15622a24531482f9562298c83e8ab3105e45845538a79155a16140f890a50f4e1bfc5444a7985b62ac4531907d1566458455385b1155e42943d386ff1fb229e41a382371552094a7ecd161154e04ec5588a6305c641f494d8ab2956b0aec9b74aa983e22a22417d07d156620bc55785b1155a0f5c55283b522c22a9c419d38921ad20be5588a63232641f4559882f14f20f5c556857527a520be8c9882f15522ad48b08aa720fa2acca7487a5214920be1e383d9106620bca9086410c3e4584553865708f6141430c84d71fb1464e1da8aa522c22a9c83e8ab31d522ad2544d1d7151146362228466a2c341f45598ab114c61334a268aa4a2a7016410e507da2a62a9c2698aab20fa2ac4531834b06a629e454a82e3299a044c2678aa4a2a741f45588a6309b62a941a58a79228b044c31b82e30276535492d507d9562298c55a86730caa18f431d8a79154e0b8c83e8aa509b222ac555507da0fa1374555507d8ce6195431d8aa71562298c31e8a79293e2ad2558cab1156619cc5588ab306a22ad483e8a790caa18ec55384dd09b62aac552851f08de539a88fc3510422447c186866322c2160288fc6150b012ac683e8a7915622abc2d88aad216e08041da83db07920f5c552911f154e20bc85187a70ea24d9455492a121de27a288fd32321452ac64668ab11559446e33c85e49563170455850ef821e125a83ed07d156618f4877507d85e60d0c88d907d155d446e4668c82a1df0d1489043fd8ad60ff42d5507d905e20cc31385b1155a084418683110b021614100866902124af41eb80f7154a0ec48ed8aa8a03704849314fd9894a2aac309901b09f22ad49ef92d70a3e3f6280dc517156a15042ee83f91fb1404631385d10cd93f662f485a9057e0b6c54a8237262629e21d8c61309f613fc1d894ae9f57195ca5a4f9d8eae1c944d84f8388b6106a7c0c51108813dce1af8f729eeb173c9a04341868244927b9c34122a93dae02c953e9d534c8c88c4e1785424e126c8c6311fb24432642cc8527c91ab60c9919284cb0e84226806300fa069c35a86ad0e864634351841104ca056c04a499581be119a4b7c05d238d) (ReplayFast.packedGroup 6 0x9841bb836d052a009c11d808900da27341a8825706620824421825f138d0a5613082950b4b0d4498b433180fe020c36242958b0e0984044807f010623b4198863d0b52169414a884b0f2e275c12f86c59e2600d406680850106419c6ee9064852b01fc04182091316090c14a45a58c1618542d2463d84c20cc403f8083255222ec476884b0b9e275c4f1825f211a357c9df433186860bcc4c588cd0c6d098613082d51c364b12130c08904c20cc442546379faa212a29fc0350b6e42543c4869e866302241308fee84cb052c7bb42639fe6163c7f34261a27602fc03f8025002a020413082631dde065433181090256507c1b690fd0a7e133c1328331117e22544be88f305d6373431b813b253d0cc619880250282225c468895b11ad0cc601281410662215445488a71d0e14940a68fc486630cc4439895b10dd0cc63188dcd1d0e1bf40a6870724b50996430889d118a247c1728dcd0f6618c419084cf027623fa131d13b016e13740e84261a27602dc0e486c5002a00940928261004a4cac1a981411cd5098605f802504c205041b6826284c30d2c1308f7684c73d6c0a68f3684c302fc1b840d18b1a163c9fa814d1f8501d602e808500fe01d4041808120663f9c786904d1f52412c81581d7019a00d407983a10d210226044942501a108b646b825f131d04c6131858d0b1640d2068c13104c208b406880c1017e275c4e6884b04ca23b412f85e1017e020c4f183710ba241a2132c0d1018202fc2f0924884c741ac2c7903684c30224a1282d522e1057e1b48eee81a30224a168130811304c404480d102be092c994415f8f2e4ca41248ea281a31e5c098808901a2030405f85e10662057c74d40d18496093c16d85810c0e448405f836d004e08ec8ec89cc81173bdc7a240898f2e04c4042807f00ea020c04080890c7a1f344eb929d11da3ab473b8e971c7a3abc7508e6304c2097c13180d1089a0e840d380f304ca02d48ba840f0d92022c0ae463d8262030405f863d0bc219cc2f34331817e03042f0802704760cc475e463d8ce618f20afc15f138e0cc62c783308c7b159431c85ab281e4ca2044c63d113e248c3ef82731046447c4bb92ad03e202248d9497780fe020caa240898c62021403f807503e2093412091032a62542c8378f1920e24764044482380fe020c45b825f1e26417c140902d049a41823efc89f0fbe08b441147df8ce6248c94e822d12ee0f943ef865492ef14fc41d84d5106e256e09d85251f89248e45f8923045a213a491c9dd00fe020c12f908d1e26417c389828121d640b4a0982111129227e33980bf004e1f7c32a86390476476447147df849a1f5620485848c7b275c952822d80fe020c7714131826208b431e94988f2f02fc89d836c8e83182c9c3463d8ce6030405f863d06a2195430586390bc2492c2f4824b061918f633980c10c7a195431c91ec8c7b009412783530c7a1d0426d8aa88e8301fc04081951b262a9231ec083049e01fc126829506a6091c05b84d5039218f4362c4db10d118f600a8025024a050431e87df100a1f6c3ea87f303ea04ec797463d80fe020477d8efd1e8a163c37585b50f121bb22a4cec90aee3b521f2c085010218241f28d26895b15041f2c50309fd08b6a129498826308b409883e5284a27321f2c22d026218f42c583e5284a12b495585c9109512b606080bf06e2178475943e5a84a26fa116c1310c7a08b4198435d817e03042f04331817e009c11d83751d1d08b62c789b70b1e17044e3415f817e030404185e102be3a5c2de8eb282bf02147574131817e057c098864106e904c6198835d045a04c40af863d017e0f9430984c906ea50942c3808500fe01d4041808113c6264c4eb8977095a12ac75f8e411cf63a7c22683a10b7a103c0d38ec1126a16646dc8e95135e0a94362854887cb16ac0af80bf07c90cc60af80bf010a020419887410a010cc60af8797066243f432b80c1010a020457f8507017e020c1ba837126564aac4df895b126a275c476884b0772097c74c4797817e0214040850309fe1d0630486130b560f9611b8374866343f406080850052005404083e523ee141c240879709f908b62c3863d018208b4198835d0e821e5e73c85408e8343f427080851cd20e84226807f1c7200a400a8081094a12041f991f70e660f9439f933b1cc90d760608df08663057c25f80c1010a009404081450a82150c19885032a765592116c15f010a020c040822d1cea3a7472e8e9f09c61e5a116c35d02be00941168141010a0ca4753422d82be1e5c31e80250e82103c11681450c820ca489089d6845b08b43cbc0bf06ea0214040864106520cc4ab286130a0244844c9422d874211342c380bf010212941f9873922ce08b41ba47418c7a0e84226815f0b0e0094040874107de1ce48b38141045b0c5c198822d1ce6138c74a47418742113401284110e82466c1f984a502850d7631e8e6d010a39a41d080811cae114c271807f1c72161c3cb841508221094215835d1f1239923cbc4530e82466c1f7435d810a39a403f8e3900520054212842b1cca136c1f2415f8c7a0d7444f929d02bd1b1603180d3233914fe060853f09a6150a0afc587010a01fc03a8083010238f47578e771d2e057c73180891d61057e26e80c109aa1502044c1a701e60e8422684ab09c646243cb8deb0e66)) (q (ReplayFast.packedGroup 6 0x3b541ce8ee10de63b3c125854890573b3c1278ed09047037c23446f184ea0b1a2d9c32d1da115262c5854924ce1e1c2d94267854e099c37885d8864f0c9c768481d80f64cfa277c4ef1033037c15490968b7b163437586ed0f1e20642de84c71db12066717880d88963b6a136c58d03a601ec0058ecd1c320ad4139826c83a70a84030879d231e074c0ed827304d23b32209c58d0ffe104a277ce37049a3b42263cedb0de63b5c8698ed31db61bcc76b83ab00d61634058801d054235346a5880d1d8a069c0d48ec31dba131c27884ef152a050c0a38017062e54bc11586ed07621d342128994901b13d476e81ab1d8646dc76848059db6161c15087ff003a01b415f86ab088e112c2248ed71dc23b74035879301da38b476947ff8006002c8bb47f980fa1114355479387f6117c949473d9da635346a5838106e11bee76f86f38546037c37982c70b16111c37d879314c51bee15180df0de60b1c2c587850b9216ca379c58b0546037c22386f70de61bec8cd873d0e9a499c1f885db132a11a41cd83a10a3e109476c94af1db91fce76782a301be425c76587f3047e3b423f9cecf1dbe0a8c22380df1d9200e403786950d3e1cf43a68f490b8626523f7c14101fa051c76281a90fd712fc76e47e9a39a3b123f2d25313411f7e1b48268873317241cc44c185aa4fe225bc4c1096e18623edcd7704f6353a3e6d52124b91ece3d989eb022627923d9c10d021e29923cbc51508711b9606c8ded08591b1606d87aa8c7b130c31bc14b1b011736027812c885b109c8c6441385521aaa1f2c3e50b1a163c71443e59bd2162c6ef41958226043c500415f88e2443c2724131a20a4aea045d35b0a9501d60908074811308dc12c407586ce144ca484027802a009c10e8263026100a62389582803b00a413f83e5003900a6044801d032a057c956401d81120654014801d00ea1f6c77d808b10c24aac40e885b04be221a045c3770b9901d60448029003a01d404580892276104c03f8081036210b41a18ef2885b022400e842c8b9b007405f807f01020dc47a5442d86863d62209c01d017e0db495342e7a14643cc846408b84fe3eca03ad13b0fd23bec462827f00ea097c4894075a2d220aa014c02900ea022a13fc07f01064aa203ac07f01064aa403a408b805206540448025002a049443987db10c6221c207863c8053021403f843b1b7210f428883d3002a00940938425011200a4323808104fe1fe44c28945131206cc087863d0b623d8476384030812137c069808b1c86129485f8ddc84ff021403f843b002a009421e8511024e19842f283b51b72109404480290c8e020413f8efb0c7a100c26f808b094a1134209427f8b9e00a43ff87ef26ca1d3c40c90a71fad065631b84d7032a043400a802505fa05b409280890c7a3bec03f86c5135206cc7ac8ec704fe10b437285cd0d521e440ab8e430d7a093412786ff05ce3d5a372cefb00fe3b1c13f8029010216c42ba86e51ea208fc77e46c5821a1b1231ec08500fe0204699863d1fba05d477c41958c6e022403f80810f2e179c3d981950fd620323d9c6370f2e179c17e8089004a0054092815f00e91e5e31b82fd011201fc0408797032a144c0af849f087e01d23cbc8050b822032209c96107421ccc39f85bb082518de01482fd011201fc0408015004a04ac0ca88690c6e020417e807f002a0094095819510d21e5c9d789548f2f0bf400a8025025601fc040819510d21b1631e85bb1df518f6042807f010234cc7a74637a75e1fba2f3c51107ba10fa044c0b7011207440e592ab07cb021403f8d3500e90cc603f808321a1098e00a8027066104c61b492c4811336e46c982d500eb25cc77684ae805301d4044813104c6179c4c9401da1fa007403f8029004a0054013812707ca04aa2f3d0fd010a020426f84b7097614021f2c5092765098e0988263102602241f2913b0b4b0d9caa18515126a3bb42e392b7137d0f96098808904c623b440989af00fe020444782e507ca0654777810906c6533448c43e5816e02240e892ab07ca04c495243e58262275a131c13113ae04c404489af036602dc0b681cb00fe020c04082631fa60f94476825f2552212a1f2c16d004a0054040888f024a04347a0433185aa087214ac65701820214040954084c7056c476413180ea0304014813109aa1002116c6610cc6550a098d2cb0b4a136c03a83fb011202dc0e8807f01020054012812b032a21a40428331052a08b4172826311b604c4473433190c223fc47d8fe111890a5603f8081002a0094095819510d208b418086ff0e3e098c13088db12923f844b442638fe61fbc7f087e484c306dc1bd422d80fe02040ca808510f61f6c4438131836e3bec2dd8f5e811313746dc808881a30b542f34089926a170c4eb407584c201d4a12834305e6262c8b84075852a098405f8027047644ec1b6807511da238c1a891d880eb098489d8295011201b403a89190262243a03ac295017e009c11d8261253a0224036808106ee0db41988131117618d4131822d07ca01d406889e287cb0984044806d016e01fc0408211061239e40e8819521e2204a116c0bf04c20a54013823b011201b412b8211041218da098c0bf06da009c11d80c1010a020c040835104ae082413186730caa18ec1f285430bc23d34098904f09c608b441d4331817e) (ReplayFast.packedGroup 6 0x235c20981650b0e207476680ad1da60c5c0e98377247d074e46b81d30592002c99c86f68b370abc15a8ecf1d9a235c40e44ad8f0e3b2a209c4ad015a0c5c0308ec3029a203476885bd1d8d10062cd8ed282cb3b6c01684130802227c46880611d8606ac2248165095b101c71b4165815a0c5c0308ec3029a100c7688ec71daa00ec2568ecb02ca16f67698ee10b370e143dd44ad853a3554766807b12dd104e056831700c23b0c01580c70886117c230823b1dba3b6c7708ecb035623440b2c407082638da056c0611d86017c14e80ad0886117c22c8edd1db23b6c0d5807d11a21ad43a68403085a3b52056c0ad0d721a6c2038e3702ca3b2c2568ecf0806478c76a44ad804a36920b2c4071c6e02b435c869b0d76459c14e813d095a3b3a09ed1df000e0892056c0611d8600b46a68d4b1da604f405680b10356068c0d38edd1d8e3b142a48103020a38dc0b28ecb097610042cd859724fe0fbe1f78ee08b370a7401684010b0e08ac376874d08d215142a041658572059209eced300c23b0c14e80ef005a007c012813d094a101c2008e370b0e05347638edb1b2a23443c9859b1d9616842f4459b8ffe1cd2256c4ad00c23b0c00f802511cd0596012801f01920184761802d1a9a352c0d581a3034e3b747638ec502ca040c2cd84bb080109b63fc8eca80c3018413685a39dc2131e15e8ed284db01841368ecf095b0abc769426d80c209b4765841585723b4a209c4131dbd09b640684151da6235c1368ede882b018406380bb01fa3b1414e801f004a02b405881a903423b747638ed31c5a152415c8ee11c6e3b2c1f790971dad0fbe2de8ede80c300942d18ecb00c225f477083ef1db212b476387a11d9e10542638ede882b009400f8061019212b4763927f12fa3b843d08ecf0896032c76985a31d9603f47628079082a074a256c97d1dc2203407e8ec503421054012801f00c2032406585a31d960a7401588fa882b105476b83ef1db2161c2618a94882b0fbc76c897d1dc2009400f80610192032c2d18ecb01fa3b14080829d005a164c22a84ad1d8e068420a897691f7207448f44ad819611462a490971c6d0fbe76983ef027e0dd21f7c8fb1dae25f47708451081a009400f80610192032c76985a31d9603f47628101053a00b4200858707de12b476e48fb92fa3b842d18ecb0b2623ea4bec025003e018406480cb1da6168c765810101fe0a740168d4d1a9654e42c385971dae23ec76c841d084a0dd476d8317088e119c6cc822a91f7009400f80610192032c76985a31d9603f4762829d089a0fbc76e841503423b1c2a492ed1c6d105603c8735062e380a1f7c0790352381c39a40618b463b2c49188fb1d9a076c22180fd1d8a01e414e80611dae117c2308edd1dc206a44a4879c80c3168c765892311f63b34221806101fa3b1403c829d07de3b84231845d1dba3b640d484e307421ad43a185bb08290fbe0ed844301fa3b1414e92e90b261bb440e873b03520fbc76e83a108b63b621f7c44307dd25de8ff841d0a0e13ea4b4ced712b7111c76d495588923b6a4a4c58d1dbd168e2d985a2928b115437d87ef9c6e1a1c2c58ede8b47040407f802b1a9a352c11d87ef1dae166e2cd85a30c311fbe08080ff005608ec07e8ec5053a1fbc491c8d11db5247e1388ecc8fdf1e1c71b8d4b1a9a246477084550b0e01e43f78686921f250409e8edd094a15042a988bf917e3b1a14ec90f053a3b8415188a68e6f1cdc09e429d921e0a74077802b123e1184231845d1dae3b7476c892304760c5c4a28ec30956250439bc73712c12516015890f053a248c2d9823a9247247c2c3845d1db2118c76e84611dae243c14e80ef1da60dd4901831723123b0a48fc29d003e009401580c904e23b3414f82dd1d9d24662cc9566921f3b2c1528ecd053a23ee015827091e70a748de48738fde0ca4769478fa3f2208a2edc1a510e5089e2c682a9044e1bb43a6878f0bb5239e43780c91c6e03ac0a68ec68d5f01ec35748d181b2037446848e385123b32209c2a90825235e06d80d711a33b1c2a48e36918b12ac1f848bf829a22ee3c38e36914f3b3c3fcc2431da116f6035801d019249bc15c82af1d9a3b2c767807b03b6229c06b85bd25dd176e154844308be11642ed8edd1db63b6406c87f90a4611a2454c0d912dd218623084008f4303ac86a46fb848a1bec76745498a921e1e1238ed08a9315242038ed68a933b2c76f858f08123b541ce87a11dba114c1f7873922ce1bac76685491da209341278ec910c23b3a2a4cedf080e3b6c2a48ed68b6b1e1c2da4861856e020c07380651db6218406448a7803a163c2c68ed71b3a3b82277c0df053a0ae415a8ecb1d9a13bc76486eb219e1bc244fc4bb1db9225e07f952c912b45ac037487b87061eea3f4c1ab03521fa2193c2b91a9a352c0158103064e1864961863f04750c9e01582b90b320c9c11d4873889242f2256c4ad0a8521be03280e901911e4e223844508923b5c76c8edd0f262a521d3c3a724d50cb6768832d1d851e8603280e708123b542038ed71db60e742238edf003a152423180c9053a0adc15d8ecd0f423b2a434c4bf155521860ea82a101be118c22e8edd1db201f4223806310c21ce48cd9167233e08940d581a9062e1fa63f48ec290c30e841f7885b8b1e3b7a42ac0391077036403745498812))) (q (q (ReplayFast.packedGroup 6 0x2b605689551db902b60b28ed709763b6c0f18e370162059476b8103000a3b2c2228ed9015a2a520e3c1651dae01846d841659db6040c0028ecb0542078c71b88d7088e216c976410580ba467c4b7916d236a001c09d8224800b10540028eda806708d4768400580d2040c15f81e31c6e3b7c00e80c90066059476b86f31dc2071c231845d04763b7476c8317020a0cb4255873712c2001439d869f107500ce0f18e371dbe040c46b8061048e3b5c2d0845f08b20ffc7708edd1db208dc1188145044e00ca123c5870886078c71b810311ae1bcc770846308ba3b7476c8d8b0e72466c37c87491046350c2a28ec703a20ddc55882cb1d9a09cc6bf423590e6089e0d58ec283d700ec37241039d9e040c76f41dba25620ea081c26d020600742c6858f1dc23b5c1588d9a8207078c71b81db00d201ac4918ecb1dae07ac7698ed104923b2401c806f0d2a040c43d8ee083d7076c0f18e3700d23b2c491831703d63b241248ed083d74e3c01c889483b709b40f58ee103c638dc15481db1b863b3449186eb22fa1a541138ed708aa4bb2113c1e31c6e01bc01d84031da9076e15481e31c6e110c49192ed1dae089c0ed8ecd0512075476441eb803a078c71b82b11db60324468846108ba3b5c76c8d8b0e72459c6ee80391d9208f476586eb11c5078e4158edb095a3b7c03081eb1d86078c11a8db11dad08d615084470b1e208c3a4919b236a427a0f5c2a111ae3b7c2a48ec70346101c76b84472345078e2a48ec700c2151c8f58edc83a7111c6d141c79dc2118c76e806311a2110c0f181eb1d923b3414f86af020a1fa20b2cecf11ae118422c8ee11db205940f181eb1d9249f4766416588b23b6422f8edd08c23b8446b80610476041401988ba820b06ac196403380ba01f41518443272a25bc94180330746432a081d17d22f24ba40079266815b235c4028ede80c300b40568ed702ca3b14030844308a6113411a8edc80c3248c08281031d9602b476b80611d860a740e38ec70346003642d800c838f071c15c8ee1048e074c76e8923020a040c76580ad1dae0184761805f053a007c0128549261638dc767916d064e1ce439d91670d3e04dc09e4327815a3b5c15c8ee103a63b7408281c708c60594762802d12c20fb476c839d09ea106c76a84330e790ae60568ed702063b2c2c98923020a0184761829d001a068c2288ec6838f040c76580ad1dae131c77085931da60abc76784ef1db5041649180ad1dae018476184a502063b2c0e98edd003e009408281a31d8e3b4c2a48553057238dc77081c71db620647678e0d070e544a0e3c0c7252504160e381031d96041418b8ed3015a3b5c42d81031d960184761805f053a00ac40e879d1d9a0754134923f1d920a24139837722ba3b3a082c0ad1dae040c7658105048e216c14e81030e6a3b2a0e3c1d31dba0594762802d00fa3b6422d81c6820b074c76e81651d8a00b4063810500fa08d676c81c789ea47fa082c1031d960184761805f053a467c8da81051dc20adc3988ecc820b02b476b829d0b2608aa081c0611d8622fc2a48e3702060ab415d8ee1015a3b5c3f98eda8207074c76e81651d8a041408180611d860a74077801f004a00ac6a68d4b124608d41f98ee11232091c231823b01920c5c35b81a31d8e3b4c1938541038e0dc21f9cedb07e638dc0568ed70ff21fca11acedb03a63b7449181651d8a02b476b80611d860a74252813908023b841f98e37029a3b1c2a982351db201f44a2440180c23b0c09c813b03a63b7449180ad1dae017c14e80ef048e118c05a86b9121d0fce05686fb1dad0ae62319292846b116c9cf41d383a63b2c11a88d7114d08d67698235062e00ac0e98ecb057208ec9038ecd00f6161c0308ec3035602b476b805f053a1ad439d88c4846b074c76580611d8606ac0568ed709560a7407789230d6e01ec1598ecc83a7248c0568ed703a63b842c980611d8606ac255829d0019074e0e98ecf00c23b0c0d580ad1dae12ac14e80ef0562248c12386b7046a0c5c76392851da5091e015807b123d08d60e98ecf00c23b0c0a68ab3049e38da0e9c0611d8606ac0568ed70956074c71b85491d8e4d4c76f41d391ae018476181ab015a3b5c255829d005600342c98ee103a601ec82d8ecc83a70184761829d03563b440568ed7095603bc35b814d062e1004763400da40a00341f9416583a6059477080611d86007c01282b11246239c0b28ee100c23b0c0d38079015a3b5c02f829d0886117423186b51db23b7439d83a109560fb20e9c2351da60c5c0e98374846b02b476b895b1d9e235c0b28ee100c23b0c0d38079015a3b5c14e80ef0d6e12942558edd08c615042a885ec83a7168c0b2c923015a3b5c22a81651d96164c0308ec3034e01e402f829d0d661ad48b3873b03a64ba4007813b07e5074e0568ed708aa018476181a7053a01e40b28ecb0b261cd20b2c92303a6018476181a700f202b476b829d02ca3b8476882470fdd059603c80611d86069c14e805f02ca074c05a86b9015a3b5c077802b057608ec18b89411dba118c48741d3815a25a20b2c0ad1dae256c491858700c23b0c0d38079015a3b5c14e8ed1048e1a1c71b40ad9da605940e98ecb046a381c05641d3815a01847618137015a3b4c14e81650b0e104c2cd83171da2074c8708ece85931ffc35541d3853a) (ReplayFast.packedGroup 6 0x273628d913c9397043450949c782b624824dfd3d106e126de1bd91dd23a91f363e6857e936b302c2e08c12935f17041c647cda46a08642c240bf817e54843e649a983fa082c01847cd8c8646043e6499586f61c7c39086ff0f5248ca4c7d13525752626518810f021a2ce24c2c10726f525f6aa6835892d33d944c08f9e92b717046484955836e4fd24a8cb5313f606dc58b494998aa170462f4945a7163122355c2eb0d5644324a0cb850b822e223f9c7f3189206c4523493b83e246ca49bc16f06f5248e0ac9250923f182c30186110c2e563a48cc0ff028907b630a860b0c22185c0f6956082c7058c27f490f8c5618945d748fb8c52189466248f3992e33da473c1bb0fdd05e62898178918b114c46248e38c5e50fa46bc419280923462258994910b00ac44248bf80ea5252226c44d25f50ba633d82e89177111c85c48a7806a42521fec63f07f90e260b7838890b7191c42d42178316085a44fc18102d12256032939a910f0d9ca944885802e54d243dc6212a6d21ce32b90cc90b7189468b482b80aa445a134c1e504d1207615b920e903318249c1480d8bba0fe4a054805823e04649bd47ff8a1a1fe61e984388fe706cc0dd8a1c8fd3436c89c438da2762c6c3f48b6916d60e343f7c37b23ba44621c6d13b16360e340dd8b568fd70dbc83b47e989aa2d1489d8b1b071a2d5c0dd838d16ae48745b547bb87ba556c2bf86130ad249b41ef93cc8d13147c34489cb22291ee609d83f28f4704ec3bc479d83ca416a3c9c639265208fc97a478788de18a432694610f4e1e943a8875922951de617587b88ec30da4909475d85d63fb23a1c62f06f24c3c338473d8212533a39dc3d325cd1c360d8837a89f312cc0aa86c10ec10e3626e8b6916d61c3433c8885110e364c2f291e709a2173c5a2838d169a1494349438d8cae140c2ac80eb0192117427e84f90c020e349a4866a8e73043c8a144c78c3e131a39bc1b10e6b489c85247318cf214342ac470d8cf2179426e8b690a2e173c3498b6a8df70f7496446f3a02a3f040a68eaa8ddf1e8c0a0438b8b8251a20c6c18d07160732376c07b0ddd1bae07581d08dcb195c97e459b8276166a366cffd1f4e053474646bb82b606c489b921723911ae6883831e8d6f0bac3cf46b5888e119a359c041077a2ab404846ab9b221ef43e186ff0e4a37340a4837a8d4f40bc88c42d188c60af435386ab22920d8c3598081235a0b42359c6a722920d8c0cf86a7266e4652357c4632a711aae7ec83708d4f142428791c08d0f185417d82f92965034633980d08b7b0f4c2c245b38b62189c8d543cf88b60f3a2d1c0190056049a184c30924f1168607180a88a93110428391ff0875113e227927a890720ec223932c86c313144b040fb81f6120a1a4c5c70b86343a174c36105d105a607b8168842f038c052c04f014905e610b851102f20d242e18c93099e31c21a4c1790a92127428885050a16129429e85a118f2324c63f84750a3206cc1a48b9721ca1d743bc94c6869331fc0d98669068a2cbc0868f63039a0d247be45a18b86085a2cdc10d02a2532c87f4345868a449210bc17909b634620bcc5490a0a1274288850b02f2341c4ec8c9119ea27740d9859b0eee1b4460a91370b8e2bbc0868d0f042e2daa2cdd4c7099a337a0bcc5490a22166c2e181790c52133463841798c9a142c282851119d2170c24e81b318f21e9c3d786d10ef644e427194530a2224ec49b817915de043410b8b2e8b37142c28285110a92170c63c8c7f099a4a5463842cb8cc21c3210bc217059515262888a290b86296a165c669059626d418944e58a964e042724533992e3422067c041019e05c4939815c89df19e485744c78cf22542256c5c70b8231d2250c20b2781117e0d8933088b3562c1009235257a5292228c11d062510ce0d892da882b0da40cc441387f6100611b85a887e7193c0a886bf0f5d0fbe1b2820922a90f3e1d291fe870b097c831401b805a006c09242bb810a01a415d93fe868332fc28f8ce4865b19f41b19240854b0a9440e4327a26a125a165c3cf07c61284a8e42b986ca0bdc08b921e853b195c283826d8c42561a123c367244908d62e38bfe846317046014227a3920564928913c83c744643d890ab0e4a173ca0c8378838f0ed475441658b82341a09ec6150c0e0cda081c20d265102b622480d30852138c0ae86cd0d921d0c353841100120242030c0dd228d00361af8340800b3b4c0f18e37001a3b0c768814d1d8e0e14a9580048067151c299400d806609b4002803301d63b1c76d8227094a130c25f8ed71dba111c0d2800d1da223cc7694033844e040c0308695015a3b2c11384a510b612fc0198edc80c301840a08ecf015a3b2c11384a5062e1fac15081e31c6e0014229800d034a3b1c93f883b027a00248c386ec801b0014065800c815b01842d981408067114c8bc83f0800b059476b8005015a117c0198edc815b059476b81e31c6e00140e38ec31da602b40d38ec5010201ac0d58edd1c5a0fba113c0610285040e2618ed6800b08c47668083015a059476b806b0206001476582a103c638dc46b805d044e467c03e8ed908b2032415b8ee1046a161c3ff4235800a3b2c4a48808846302b408180051d960a840f18e3711ae017403d919f044f078c71b8edb0d3202c476a816508063b5a058c03b1075)) (q (ReplayFast.packedGroup 6 0x4141a187dd0fc2071a0eec1050fa2077418d880e83bb1f443f884bd100e099408281c7214a1e9440092d503ba0d0c3ee813b0fc120063e887f1214a1e9c3a8826522521fb20eec1c7035e06e43f6846f0c661f14082806b00d2019c032805b0222042c96a814f02920d0c7338e5b0fba0fac1f481dd044645d23e8c265017207243e881d909ba071c25e806b00d2019c0d88801129e255c49e92ff038e42943d786bf097a253c31387c7003e004c09380b903920414035806900ca04ec09a88a10686219496a93cf197e390c7a98f5d07d23eea400c1c70362099405c81c9003e004c09387d103b2137425e806b00d2043c7a98f5d1002272440fc58f1ec9200608781c7036204149d792810e7222941a1886a8fa304142a2851d8ab60d4426f42658172072425e8105038e01ac034806700ca136c26b818303b20d0c13288b312da2724315813b03763e4472c8f992786194428e8e1684cb135c0ec818309b602e40e4810500d601a4033834304ca22e44ba93252601099608281c709ae0764313818306861f4440082650fe204ec0dd87e1a2121f82132c1c709ae07640db82649003071c32687af0ef61f7441e91148fa304141a181c7042208243e881b7117a22bc2e4881e8fa320043e848bda502071a39ac61709450c861718631277e1ef43df93d90dfe1c2c8898320897b041439a84bd0636274a25ec105097a0c6e1a8831a897b1cd408285c100d201ac3a086e7137612f493488cd06a921ee10482468e6b1cd403580690b52173c43d88bd26a24d0c28b86930b82276245ec06900d616a42e788bc90f71cd4034806b0b52173c43d88bda15625e243dc06900d616a42e792f726a24d0c4e088198a2e1a4a3e5c1bb0ca11cd6034806b0b52173c0e390a50f621c943d287590e0e1e9c3a886290b0e030c033806521561cd41b988bd02763fb4731831d1f8617dc25884531c2e0de239ac06b020a01941a1818311222574089840b08de1e1a379d55521191abe1b48292897b184c304806b00d216aa132d45d264d089e1b49218820b089c0e3806b00ce019400f8013020a0994245812b1c9644742a984d1097a222c4ba81131e6a3de42558f7c897b1344a26806500ce004c00f848b0256392c0d684bc84cb04140e3806700ca007c00982650d5e04ac725911d035a134439a893c8d5f04140c144bd8e6a21aa132c105044e255c0c1c4cd09ae156a082c18300ca019c1328947020a403c03486cd018655a489e83732b26273c2c986af0de5099600f88c10026060c9908127044e145c13284df0a1e4d2a132c51704ca01ac03480671032497a132c0650306019c06187ca820b060c990810900ce019480780690d9a230411381c70dce030c4ab826503b2137c0dd8f971cfe12f428b845303564d0c082887b0f970dccab441058f9e11b424887570e4a0df43e582a1020912f60338065128e486c25e877525f2429c45c910d13bd099633c88c103064c8400f8013024e143c98f86210dce19aa0c1c227017207440c1826509a225d2132c2271182060c4ab8265021206b496c81c68d1f19e4136462382a2534c35e41838306188c18b81ad038e030c1b988f502761fbc4bc41838172060a311c0b903a213441328109035a23040e38623123e2294450868f0c99099605c81c924c6030c1b6806504ca23d60338fb8918302e446084d703a1230611381c7018a019c0329321201e133426b812103b206ec7cb88c112ea12ac2a089469183019c0ec81bb1f2e403c94088c10c47188c97c48c1923e19343d7877b114a1f7425591388d1f1a3c894489982420d9c936885d8c2e0c3a3f3c62b22810c6e26a84dd0ab5089e98a80c30172019c032837309ba0744ab441c79236071c11384dd122a189426888fd09ba245432687a70ea201ac03284d711ee11bc18d885d0226102c3c3c3b509250c6e28786790dce18841b384ef245e23d49f08908844f071c035806703b20c6c48a86250f0e23f432687a70e221f9c28b851b12021424240925f1182089c44c47e7863644f448a478783b20314252851f0ab615043c388f70242147c32881ad1e790c6e0ec84d513560c6a0e3c7e7038e23f426a89150c4a01ac03284cd0c9a23dc3d3810f0ea2125c674c3b50815071e67484dd00d6019448a84d70816071c47b4ce983b2147c18d94e51229247e314862b11490ad615a891e99cb171c5ec4cbf83724f0c06b815699270bac1728afa98ff00b400f8aad1c16455263cc4290f2131d632f85e498e30acc1494b498102032259fd497167e2d220e9c42f00820e740e9937d077d2e5e03b807d1df10ebe278845b075d11560ad91ce87e311541f8490f8c52243a5b5d0a10945121e32b86190912121c01849858c2626125b4c44b08d109961328ea296af01bc453803700092d3622e841c968b037c21647b780f21eda59fcb5b0a4a2cfa58dd46319fd2bfe81786489567428c85493be956303540668f008a1b19e428685ed087a039453147cd8f9a558c95e4aad8686498a552c61708fa11fca71824694cb116c8a7802d2401298e21e936d0871291ea6c94da946317242e384ae924305644904a2999e6170c63b46b98d720dea500cc530b8231724f5c25d06b527966e687030dae06cc89b49e3a57606cc882892a931f044c4c749dd8be64c2233fc1bb250107e633f86dd03f1) (q (ReplayFast.packedGroup 6 0x2c25e8003038e022c13287af0d7e054401b806f0d2a45f4115910911bd099625e808b0172019c00f8013214a428c4b688b3099a13441a7894f03a204ac44081131e5907de00580030116041405c806b00ce07dc13281d11f32385c7ca82491f1e075416290a5214638aa162d1e5038d0996001800b03ee12f40e3808b09a2135c4b6894f214a18a43d287591c46385c9e141f7838e022c25e81bb037206bc0ec82c909a20a844b6868d2149002e00181c7011612f4035806700ca399c0fb81bb03b2134426b896d129e4294314846f0f4a1d642588453001507de04584bd0172019c03281551cb21b040e887b109a242944b6400b80ce019468f806b1cce000c0ee81c70dce00840dd81b9035e076453c82a50a1e0a841548e5d1cc6397c73887df21cd000e035806700ca000c733858f1cdd000e0e381f70376076426b81af03720414045806b00ce007c0a78003001600e41328f3906123e8a132c4d104c9002e0ec84d709a2022c0ee816d00de1a5c34f86a30dbe1d348b2800b058a0994082806b00ce007c0098f39061204ac7d182fd25190b160ec84d1011602e40358067002609cc053842504ca11ac7e3426588a60fac4b28978801701ac033831a8007076426b81050116071c313864d0f621c9432381dd02da01ac03380030016099417682c506373ba42c78eea858b0b141bc42ed80d6019c7d1858f1f49099608284d7001601bc34b86a303ba05b40e38067003e0c24002824900ee023c79982c112dd002e0828067003e00e401a800506123b9a001c1dd03b2143c26b808b038e189c32687b10e4a1e9c3a8878104ca16442c7800b0006001c01c803b0af60bb40458647020a019c02d919f22da46d4112831706aa3f6c4a5846f0925002e0ec84d703ba143c132859309a2022c313864d0f4a1d64037869522fa1db418d896f00161f1c3e49247044a11bc559853109610c6e04581c70c4e19343d8872505db0a841bc426583ba0414373806b00ce007c6c38f39263e0c240c38fa31f1a00e403c896f05420aa47db90e71f9907de04586270c9a1ebc35f80b900d6019c0a88155006e07dc7cc81d10aa615147e38fc901b211240ed41f78116189c32687af0d7e05440aa80370172019c2c7936b03a215147e7811181b2111c0ed408b897a04140e380b900d601a403381f704ca022c26b84cd030607640e88975068606ec98088b88117041425e81f704ca071c06180b900ca022c4ab81130222042c445834311720c6c17681d10646052c1b68e80864701ac034806725fd0bb608284bd03ee099404589570222042c089888b068622e431a87cf00d601a4033806500b613444ba846f02760ea47d68e5b07d23ebc06c86910ac20bb419143a9820a12f40fb826512ae022c089888b068622e42688975027611bc2a281c70222042c18d86350f9e01ac033805b04420ea47cc84f90966154c3ad8fc71f921d4406c8449227e1a441db90d68753041425e81f704ca255c045811311160d0c45c8221027611bc0e3811102160c6c31a87cf00ce016c1f485910b1e1a0c34b83a910763f3a1d4c3431172055435e86b711d10c6e3e7806b00d2019c032805b029e05240dd81b9035e399c72d81d90442088c26888d312e9099618d810483ef0c6c4e4408b820a0c6c0458105038e01ac0348065003e004c0dd81d909a225d40fb814d027622e41a1812b261a391a0fbc957038e022c0dd81d909a225d4237863303ba143c0d681f70e9e1d6425882298a2e4d2a0fbc4d1225225d2045c08b03b2134426e895712ea07dc45c813b0c4507de04581d903ee154c08284d109ba25d44ab806b00d2007c00983430256222c11486bd02a209947b684ab1edd09961a1888b08de18cc035806504ca102c7c283b50b12124c3a7868b05ca23a2132c58f1e8d08a63a892f083ef022c0ec84dd09a225d4082806b00d2007c00981f711720d0c095868083ef01ac03480672601022e0e3854503ee022c2a783a90efd07de28e8104811702e42a281d1020a01ac0348065003e004c252808b20063d4c73e830902563fd417e80391076120c34b800f0dbe07dc09bc5c903f5022e26a87cf017215140e881c7020a01ac0338065003e004c1148e831f323d74184812b1fee0bf41a18039117220ec11181370d2e22a436f84491b420a0c045422989aa1f3c05c854503a20414032801f0026111c2c78f65061204ac1a188b9044608a47fd8e89007222a2114c4d5117202e40e88067026e3e7a0eec4bd038e02e40358069003e004c0e481dd09aa1334268812703b209940db82291392255c08786819ea6207c7ae422983ba13440ec8265038e06dc26684bd04521a0431392288d03043c4a7422983ba13440ec8265038e06dc00f8013099a049c05c81c900d601a40328e431ea63d743e29239222a153c22980d90fa2385c34084f3278618ac11447d1836e163c96d47c58172072403581dd09a207640e38265036e007c00984cd024e3d740348f53097a253c2c7843284cb077426684d50fda203c13287d725aa4eba132c1dd09aa203c266810509a2076425e88070c4e071c0dd94610c9a1ebc3bd854f08921e943e2801f0026049c25280b9039201ac034805b06861f7413281370fa2052c06c8f531eba088c8b647d18fba429c05c81c900d601a40328e831cfa164c9df881484cb) (ReplayFast.packedGroup 6 0x80e1b284a3011611fc23e8215040600c2259c0d91bb9129e05e81c8885710ac2538429084e3c6a253d079085e3c7a215cf21210610ac83d448f853e40c2243c1f108d511ce0dd92eb0eb911ae9109421044d01ae1b4806a88b34734a45441b82422ab220bc5a3062502a607280a887d707c41f4c2d5044d000e0018b6a876f000c24343a9800626121d3c00310550e460018aa4869f000c4d4434580061f3205fc003017d0cae00188048647000c3dd431d8006375a18dc0030d0d03ee00180fa8633000c1d3430980063daa176c0031b1d0b66001952e859b000c91a42c980064c8a162c00321350a66001930a84cb000c22c42478006221a115c0032a7d08a600195248447000c66141fb800654720fbc0032a41077600194e283b3000c92641c780064af20e1c00324dd069e0018d948307000c8fd41518006070a09bc0031c5904ce00190c68193000c0644031800600c2088c003214104161978140818b06c40868e8681870ca40a340b986f2097415f92c0815f3ed41a2406b81420a62034d17b052d019e00194fa80cb000c08e95268043000c0508227059a0b6428a819d1692546420b95490056453200fc8970285000e001802106a6007a010c00305b60084001806900ca0d3412c40218042000c0358065015e007c1a388510c5619343d387a50ea2429c3ac818310ca02e419584df19d201ac033848f08da132495c88908173000c33e862b03061344432886b08de4abc09d87d729ea12c2057c0210172000c05783470306178a05cc02100d201943af4021817200844dd40b980d601a4032840b04aa0f4c10689310b96211a010c0b90ae2000c03580650042102c99382d722a502e6001834d0ff502be034806504b102b60898d6a81171cd4189405b8242091c30b926c804705340a48d1c803f1fec001400b824249b2004c5052455000e00484d1097a02b44b6800b020a077426b808b038e008c3d386ff00b6000c0a48751127a4aec99a8343114a088c18c8133029a06bc0dc87b10e4a1c440b680c300ca007c467836d211a0d64726837902ba0c243658e8b0df21bc2056c00300b6052400484d70116041409d80af015a16bc46440af811612f400484d100461e9c3a8800300b6052489440ad91420d0c432405b897a002426881c70116489c011c64d214a189c4b64009838e07640dd80b903a2000c045864703ba00242ad805b004642943d7877b015e12ac056854c815f01ac03293031d0502b604581d9038e06ec004855b03ba191c02d8023214a1ec43928003027202e40e8800b00ca111c1bf929b238e26047b24023811604140e3834325022292004c1c703b206ec05c81d10186019400483711d0100262528023038e07640dd80b903a2000c0ee816d018a01ac0a580af015a1b7436f91790d861a5c45380091ec2408c80f8f0512c2061c8128fdf25ca069c009c0f30025002626684a5020a01ac00f883b001200e40858f5d06123fda085c44707d902be001814b038e07640dd8995011502b6001814b099a12940e381d9037602e40e8800b020a007c05780ad001e001c0ea84831ec20c247fc40ad8016076405c81d1038e06ec01184cd0006052c0578105003e02b408883091ec2111c40f810a82233fe4223810b0b1e3fea085c4cd094a022c25e8e2b0fce253a056c0ad001502be082806b003e3d741848ff703aa02b601c81371b41008e035806519d1002e001808b0c8e07740e380b900d601a4032800b03b207440dd90031cfa052c7a990050046400401d839d0906129402dc4df0242156a011c0b903a201a40328e7d00d6400c0458647020a007c24f8ccd2012137c18482fd094a3fd401c8855064a120c34b85b1001e1b7c0fd400b83ba143c00581ad0452019403480030016053426b81491c8e4c7c9a781dd0a1e1b9c02d8e948017000c00581dd0a1e135c3738069015a02bc085814b00463d4c8038dab263e016e2a8866a804715140b680c500d2008c2a9905d1ede06040c58feb1e22069c0798035114e44fc34a842508521b0c02d9056821701a40328e7d0aa63a52057c0030016077428784d709a2151404584bd020a1b9c0348065035612ac4b6893d0c4e19343d38751015e052c0898e7d1a5221ac1c89126815f4aec297876f233642e41f68473092502b62a2816d018a01ac03480650046414c74890030296154c7b690550302062c0d58fe91e1e03cc01a88a7015a44fc34a9051084a1b0c02dc41b002713840ae400b80d601a4032800b088e11247489055029a154c801400b80d601a40328e9320a6053422990050aa64172001c06b00d2019c0018fad0016111c7d7400b80d2019c03280031cb604140e3800b0372007c0dd81d909ae053c79883091f4200e4037869f0e9a11a47d7400b8116002c313864d0f5e1afc034806700ca000c72d806b1f5a02e47c8815103a200dc2a281111f5d002e034806700ca000c72d806b1f5a12f405c805b1012002c1328f910f4e1ebc0e885530ea21afc26884d71f5e3ec40a8896d129e036422384a7006e042c2798691073a123a005c4bd00d2019c03280031cb6071c0458105003e004c0dd814f03b23cc426884d7025625b41a190a511661e94383831c8007071c04584bd000607dc00581bb03b2134426b896d129e4294314846f0f4a1d6471184530961002e0fb80af0166)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x530c2c2433d85ba2034064433b86ce493a04cc01707c602642b643379912172c5734099aab6187400e857f0c26183430380988637170c2e284ae827f2bbc336833d1656501c237811513da171451d40bf80b200741008265002e02fc1eb8111027e0b2e08c926c827f016405f88770c0e0f5c85b8585003a099400b8201022251f4016831b0676164c09f84a30cc21b7416585ed137e092419b433b80b202fc43b860707ae161400e826528fa00b418d84cd0dba0cec12682490d811b7611e82410d8317a4430840a817f016410080bf05aa5194106829320b617a2249c06515590cf635b87a722322bba05fc64709be016489d801d04ca00b400b831b027e0cf41a180be867b0164323849316565134a0340bf817e4972163c6b72259001e1638007067a1bda35bc751092e501a353c8610bc9177e8f980e52a8d08e632085df0472169a336d1190f4e2384a0345eb8bd62cba249c3d3276216f41f092e71082159c2a486910f2e0074191826522760c6c26f866d0d264d3412684928d27434c25d95028a9310ec2a4844108ba5042348c0a32342551a336c4df1082159c303860d0c26187409f84c3112a4d32328c2b304a517ae2e1838c8b2703d409280550ad916269fe82968adb00742c2858107c60b322adc7b30b8a2cda1e6c3cd0afd07662c283cd03b1124e3219571017f02fc1b841cf817a073a0d7d0e92a2901660d784d700b10bae57285cb190d048ea268b2880b301640d7849309a2216c17586792276007488d85ed0246156c2b685888ab7156c61341238562048a2adcb17015a2f3a249c2eb035e515489d80590b26158424985eb0ab6288c2e589ee8ab706c42ad45eb8bd6335a249ca9f0b963072175c1af28aa28c402c81af0ca2134433c913b003a446c2f682b10cda0bac091c34305e60d9c63f9183047a048a175c85b0b620bac66d8b67092632da175c6790bda0afc88d85cf27861a4c0d682ea8adb482c2b6466d835e19e42f680590ca213442d89455227630a461a849316320d0c17991832162092c14492b31a5919460d7945500b21584518459389a206ba2b6c6250cf2446c2f685cf057e19b4a7e93c28ac319e488d93db0a19147654a9479088112d69f39428890b171c2e08c88883743a424241b98b92170457341afa27614742b681af096a33fc622856108362d4c2668cc7214a1e9c3d887110e4a2ffc35387ef06f242ac71381b90ba21eaa2b0c51d096a44ec62281af148a133439b8cc6896b15b4313851d22761a4447381af0ada147489d8bcf099a30cc2b084b508362c5a25ac51f0c4e0b9488c854f0f4e1e942c586510dfe1d6488984b48ac344ec5e78627143655fc2b041af8c8e137c252856d0c4e147489d859317fe33fc4cc899d188a329c05687ef227a42ac5a981b1035e06e42eb85d5148a1dc44868aac8b2715b4313851d2276164c348cc550d0f06ec914459391ce164a2d7d1190f621c943d387110d4e1fbc1bc8e27215606f42dc87aa8b27189c89d8bcf184e02b42b0cb1707de15822b6c51d00b244ec6278d0b11ce33e228ec5b1227601642b68c471a0618944cf88090fde44f4855864d035e06e422b87b10e4a14741bc456d8b620164348856d1822133442d864d0f4e164c343456d91ce16c489d805917a216bc2b646918b6201643488cb7289a1a1a348c8e70c4a16c489d805917a230a4056856c8d1b171c646468796ce0fbc2c8c5c915d515b62e48b1907de2a822adc62527860afc6c945518a0619aa2a6c3d900e2102a27fcb1b19c5104e482845b07fb11ec282816301ee13fa19cc641066e0ce411c92d28693187c08882d886330ed486b41658692321a091c37129350226091859080b3190400e823702ca0ff402c834705b6153416b82530112012c10e856d0aa102661d384a280b30594320823707f64f942a884130d0e52ac3a0860d0b9e177c15e80590a2e1a4c2ad801d019201cc18e840b099a095418c86e322a6026407681ad09a2145c3468c2f189a044c7a1468d803a032418e807304aa102c26681f10632454c3718099212603b202cc2370d0e0fec00e939d058a0c74038825500b2102a2c4c589196917ae65a873914a505962f581651b26007411b831d0d0f17741fc85a88bd700741a382db05ae4164044804b068e08dc32094e10a9a17ac10e416582ca1a1c15e91e88d0f059434382bd0d170e342e08b408d0f53940b28687057a26ba343cb63057b0d0c15e455ba74a0e320b2c1650ab61a0e61985c1186d156e2ad816529ca25122adc94902cb078c2ad816515121a022adc55b19fd1a062e08cde8c670b940f88df88c470e2c2b045eb80560be4a9e45e3878e00c22d7c5750d4d124e23781130c5242943d3875109264f3a0fbc5130c2e07dc1ec92368b37147c3e544938aee124a2c9c6ff0aea475a2c8c11b00610e5e8eb839706f11626a268b628ac3537454f455b837626541bd81130e4232d43d490a5099a335a15ec2370c820bcc19b83711ac60af4044840708011536179800d0a9a03d419d4551846e52a22a7c51f0d2515360ee8f728a634efc297c5eb06f1147615185c9231d06d613c81b50dd90e4603a839089f3028428a819a85d7145c39842a585d6189455990a325021e9c3d287b11e2e069438887070e4a115c846831f06f2036c15244f38ec613aa25ec1b30b35) (ReplayFast.packedGroup 6 0xd341af862104120b4c4c581ed0525026632693c30f4e0afc368942305350046008872f0781022e1eb92e680d3007404c8069013e0d9404581958a26048410183d9078e08240fd408b80b20264034808b013e0b542608341058a53aa088c3d70b09027e045806901320164323801d05aa0b5ca3285ed0bd21cc4376820b03fa04441aa809f032a04649368409156a09620cac09928ca0b54323805901160b5c37681fd0bd2007403485ed0e62082c04f87370cc252740f885cf069e0f1c00181090c9a42ac3d387c90dfe0c0c2f5409faa46198432c819521d2027c82d8588813f187c26683d10c8a5454001409785421a72045c0690132016416a9455012e133428883d1227651942f4890f1a56173c04f82090116042419b806d0c9a1ebc35f90ab1442055a04fc09701320b54034801d0a220f44220809f1a560164266890f28ca44eca2a947d0c8e12140f881fd0e6a000c2e08109279e0e3204bc09905aa01a430f94650bd20c6c04b820909820cdc0f6887b23a1025e04c946505aa17a418d85dd0bda198432c956f05ae515403480590c8e0074242820b03fa0d5410780970191083e00e84cd0c3e47440ca81cd04b2051c2cc859f2a2a392a0cac12500620f1c001406981320654034820f0e6f546416a92c1058b17a4a2f85fc841f01a40ca809901420da416a831b0bd101a604c82d7058a01a40ca836900b20b54104809b0bd2083c2e7949d0c9a1e9c3d887110e4a42ac3e487370b621f3239bcc0d26363152162c09900d2065400e945501361304ab782b304e200ac7e583fb05890b2e392931a80d302640ca836900b2191c16a8731059602ec04b806905351cc616a8103041a0b5c37642cb8132065416a836900b2191c16b85e90b9e1cc437681f121560b2c5b385b116c51cc604c82d50bd20074ab785dd01910b2e02c82cb0e621c143d8864d0c56189c5dd4731a3ae504c5bb46eda60e355414946e78b821cc2250d4551f95026e1b4809b09410d0616a836506821302348c1030e76177a0cac09905aa17a49f38663032a1304104841720b5065604c913b27ce198c09480590c8e0d5404c82d50bd2173ca2a81cd090a07c48558194890b31c498343419aaa082425741958dda28840ca8f58866f31c412a431b85aa0a6c14b81fd2abd0b2e2d88484838b32c49fb8a4e827f189c39b409986361a4404c813f038a2bba107c01d0681071618d8691013204fc10780590b7a07c4108949d0dda5164a184099803a144c43b83d70132184c16582cc827f1a4430e831b041e016400e83370cf2446c6c991ed057e118c230845d09a247bc0e287ff05be493c13283e306ce0ed409f43378d220c6c00e875b066d1a4ea5d83418422091a19bd13b066d0cf61a0851b1991071e0e3857e866f1a4c02c820f293a19343d2833d28d60cdc8538707165619bc3d585af23e91a4e348831b00b200744209305059a21042b386070a2a1fe41e9864709be1a4c1f1945f0bd247fc2e788190f891a4610786e70efd0c6e10786910ac22bbc10786910cf21f2c2f6911b23da118ca9184d70ac21f3c85b82db076a07249a5850309a20c6a3e7c20f0d2219e43e585ed223647b42308561057e135c00e826505b60f8c1da84d1027d1f362e08d148f97083c348856119051f2602c8bc10b622f123e3d52329ad1476266851107a21474a7547aba77e17442c694a307191dfe3bf85b128911dfe0dc8d0a8d231a44577869122760164107949d0c9a1e9419e946b0e0e0cdc3bf8ab3250217442c681b72b3228523bfc64d0f621c9402c8261140a170c5074691a276083c02c86910f561b042d8877f17891b063608bc08f57083c34886e7a2761eaa348c01d04ca16f41e9802d0a9315240288690872b0f641e38228841f1b9ca3e8394823b18748714065823a083c0ff806483eb0e340fa93d323ae2de23e2c4812a0651ca373c7c5072a4b2499483b503e208443738aee872b1f14641411d86ce460c18a811d045101961b3806504520c3a1bac3952ade0dd235bc1090d6d08c61188bfe8f8b44ec9d880590f771dbc3d5877f8efe25223d5c1e30c4519b63a890d7280d0c6e336940708e211bc18d8cc08eff428c3d290a711b20afc2f485cf277e512c360476f8ede2a042e08a848edf17142e48bbc8ec70154018441785ea105a3afd44d13e51d6e1088741848e160430a94ba8e6f18a43158baa866f1cdc19b85c3155e0b9c5ef45df85aa5194973820d0bbe0a6a2c4c58905251cde5e185c51505081e103811084db0b7c136473586de191c0e683550e6240349e98950854b19fc1524731970a2ed44738bc0854b31141528bfe8df318ac4b546f7aa06084a378c6fd0e0e4362376cb3b27a62e8a373c6e70bee19b2373d1191bf22caa36fc5c514cd1b762e2838c82c7140c0b146c19a1e2b9460682e784be0b9a2b6c1a523490ffe2ee83ff0b5112be9f78254894f51949eb44938562096219ed54b095e170c55142138402084c01840bf8ace15a40444059817e515402c80bf0cf2479c88d8d93003a0804132913b005a0cf42b68211092645548f6866908c6129c2ac456d80b202fc6c9911b003a0994016867923ce0cf4268886107c60f4c1da913b057e135c09fc85b005a19e48f68463027e4b3c44281ad278615b46178b1f0b2730ec7f08bd48adb19b4a7c940687c7)) (q (ReplayFast.packedGroup 6 0x8b6034864f0f4e083c09a822d15ee2e6408989dd234e2dc2116c1350272083c32384df045a1ce43af8629045a11bca2a867900d2193c3d887250f4a1d643d387510a1e1dbc2f682bf06fe06b49a58517133612c41f381490f0e0f8a116d4552879083e17082b9041e07d410885bd0b8a170c553420f85c204e415c820f00d2170422f8a36841f188415c8367041e07d410890b70b020f6c3068247067620dc1168fd0841f016c15c90a30f4e1c442e083850e6e083a1c2c2b90bd50b8632382b921461e9c38886ff026a137ca2a82e129a21b7a170cab7268a2f9215cd0a305c20ae43d38751070a0ff618c90b6870b18ac09d90a30f4a1d64170846f0962145c71184530f5e1afc09a80690c8e00dc26f87390cf212d201bc64709be19e401b42e18c8e04d415c84df28aa2af40aac2110b7a501a01bc54502764b3c0d687b902aa051c01b8fcf134a076a15cc64706aa01a41c24139a91e01a432487a70ea204d409c8b7d16fe0ae402d92f115e50ae6034813916fe04d45be846f170e4ccc170948f0c921e9c3a892af1406227415c85c10d262e121f9d4bb048d0ae609c948f026a2df457980ad16dd04e6a4780690c921e9c09a82b928aa04e41f98211216e16f41da866d0b86305a19dc62106750fce15c94550c4504e6034864706aa0fcc100838502710fce323835500d21cd41c2c13b028e3efa15cc1351f9507d63488195a56e0ae41a2413995322f2c1378384826b04e422c813f09ae04d45c48687176d04d60ca83d725ce191c03484d7027207d409a81cd0d820e460d8831a826b116409f80690c921e9c09c819507ae4b9c37f8513040e04d489185c515064ee453a41f58b8a29da0cac139032a2ef41ba945507e506560ca813908b204fc2e084d70d0e2ed20efc5c1086628320cac9410273167c09c83d7040e4b9c0ef8323165504e62cf845900d2135c09c81f5285604fc1b488bf032a0e441e893f08723144c32485c1162e162462741f58272135c2cf8459027e01a432487a70dfe31441c88aa30cfe002c0fa4391922653fc28980690c8e0da40ca83fd06aa3efa09cc59f08b204fc0348649072204e425485e30cfe157c2898412895319fc005420f95924d145f841398722135c2cf851308b204fc323836907fa22fc0ca83550b361a7403486490b821e94107855f027250ec2018fbf095241fa34ec59b0a2601a432487a50b8204e410785898abe16222cdc59b07a217ae2e08c6a8b3701a432485130b36157c209c58902710e462cf8459027e01a432487b10e4a1e9c38886ff0bd619fc005838d06ea504c2098ae080170e44005467f87a2320a2f5c4d70b3e144c323836907fa22fc2f5819506aa01a409d8fbe832b0da40ca45eb8cfe332a2cfc0690b3e0f5c97384d70d3a1cec2f585c5216e2a744f384bd14c11cee32384d7039a0f5c85b858506aa07c480993d3057b06c415e46c1a02642dc1aa469d80d2167c32384d7039a1fcc8098355042204422cfc59f0d3a1b04a1547359532172461946c18d3a167c22c813f0b82135c2e2868715b11a762cf862308b204fc03486490f621c9426b87f306f5167e360864700d2116434e859f06aa135c0e68731869a404a360c5c10d39167e1b28209258e0514360859f0b8204ec13687308d8308241b286c10b824b1c0a2813b09ae1cc60e6834d1f3d1b0609f826d0b821a1c663469d8d3a01a4323835528aa07343f990128d3b01a41b28209258e051434e94ff04da07343f98f9e8d3b09b431fc7f3250117ae2e28a988bc701a432487a50b361704107c20f16b9081e10882068b3f1704619459b8b8233422ccc3dd0b0916263d386ff0f4a448ca1d45838b8651fa05fd2550bce02fc9aa450b8b8a2a3a18dc31b140509b633c850b06de09b2010c369004111fe06f8b6880671124019422381ba11fa103c22300ea081a164c0bd059113260168884879b159c1e644af80f22e5a242c32f123101860d2806080670694019447f834a476a191c5e706450b2606082c888b3016c169c64706aa0b4a1f9cb89175a2edc2cd8bc882730e3453785c30b822ca41e88d2a826b191c1aa806909ae193c3d7877b071a2bcc57b8afb0376531c57c847b026a49b41eb93f2826b404c32787af0d7e05b4084818b03020fcc0ab8f231fe204d409c88a72ad60572209c6f318110dd6034864f0f4a1c1c2e4837487fb20bc22c43d9977a0f3e2e48a84878350249e9420f85c6083a1baca85159a1d74548435f8b8a1eca1a7c7f30b820d361a681b1279625121a6ca1b037629121a0c1b317050c6e0dd8a0a857b06ec4fc42a580ae4312111c0750445086e0348a5b1792117c62f409f87fa1074097841280b70a9402d863f07f652ac260956f04e1016e15284a1054a027c15283ef041201a41b7821b07a2016c26b81cd05aa17a42e790ad1442407210dc2a504120d94260827f05aa0acc10d84ae854b233489d82bd05490c0e30b847f08fa077418842d386de01a483b42a5854a0d7c1a68374854b0a9433c8c83223636e42f685dd06390a962c380690c461dbc15285c1058b172496e8ada854b0a94360428fa1a60f3c26440898112077418a421b90f6016c96382f507b2178a107c7071fd9082e331829283bf077c9e9810903e249b43098582840f048402d926d0436081a101c5d1156507b6147922c813f) (ReplayFast.packedGroup 6 0x1ec4392864700ea026454280ad141e06c41bf82bf05a608446c98b89141e06c40e682831ff502b603a800b006e22dc3ad82d281335194106810303ea0b9a03ac00b006e2ef43b78069001600dc5c480750866283a03ac2d5001600dc03a8209044e51c203ac00b006e2e241c6807528aa2eda03acbc90b5e2de201bc03700ea0264056800b0b0502b633c8db90a1a364c88d91e705ba11740644099a8aa01d600580750132160c17080750f7502660058037039a01a4323835520260c6c1c8834080eb002c01b8075013207d403481de813307d49cb4075a8ca002c01b80690c8e193c3d386ff00ea0d540e682e702061704398407583e208342e08a0d28ee2bf201bc07509a200da03ac00b013201d405682110b02185495883f2815b002c3b78075801601d204cc099001604d42e28a7b289a297204cc00b006e191c09c80750996170419d8b9e80eb191c09c86e680530e74241400b813202fc005802900d218ac32487b10e4a1e9485386790a62086a014c099001618fc05f400b817e02b402d802900d218ac04c86490f4e1e0401b8367001601d41088581216e18541da831305c21ada03ac099005202b405f807506ce18840348c8309de0dbc710407580d201d403482c4801701a423c82070996002c03ad2dd19f5002e00583b500ea0484103836719060f7c1e581fb03e215ec2ae81b8817f02b401480690c56026432487a70ea22a8c05f8a1d027e30ac0878497076a172485b8c50827f00a404c8aa3015a188c108858507ba552a05fc0ad013200a4489875b0c4502b601480690c56026432487b10e4a1e9c38886ff006e0e3417182ff015a133405f86f329a22faa05fd4d1158102b61c690ff02122a8ca68941518563144930954a805301a431580990c921ec439287a5214e1e9c3889465005202fc0568209263618fc33c85311829048e0d78126817f00a4a3282d500d218ac04c86490f621c943d387110c8e04e40568209044e4c6c1c240ad85aa01a431580990c921e9438387a70dfe191c1aa838d05c6504c0f88253043e0c7a014c2d500d218ac04c86490f4e1d4437f8037015a2874497838d00b613040fa8c51017e30ac2e380291842310429c85fd0bd102fea3282d5013201a431586490f4e1bfc0568a1d125e0e34104829b010e1b441368c490fe61fa428b817b02b22414620815b17a502b604c8037015a016c1c684cd289a30aa056c0990c8e04e462882d528ca315c0568209044e4fa2056c647071a0b9c17181f10b65026631580ad024602641088585076a07d409f8069017e17142e182e1280e0b1c08789e8817f084405f85c50b86117c4f4413f815a048c04c82110b0a0ed40fa862b027e01a432487a70b8a1d4454b90ef13cd04fe0fa8211017e1714aac41238c8e0d5403480ad024600dc266812906be3dfa091c0990c8e08340818122815b026409f90a30f4e1d440568367042242dc2c083b50c2a532418940ad815a428c3d7877b0f4a429c323809902720804137806906aa418c2e285b90b764efc8459085010a4ed422e91ff27da0f8418e80311b26540c28b921b15b902b604c8647027202b410885810c2a4ad41f940ad827e026432381390c56171454380ad14c104fe04c864702720b4c103815482730834081820f0247519417340998132048c02d85c10b8a2b7c1018ae4824701a431586490f4e1bfc04c813f29a229b204cc1230412016c2e0831928ca04fc16a813903c606c4315810f0131078e526820314a504e611385c3190e080c64041238b820c6485187a70dfe04fc2458069024628b487f81388247170418c813f00d20b54091822703e2078c9c48b628247170c0914319827e18ac03485c10c921e94853831900b6313c62a85d125110c66034862b0c921e9c37f94d1162d0b9e16a86ec827f04fc09a805b0b8232bc1018cb48573170c5ee413f827e2af409f80370c4601a431586490f621c942e084cb0a160b9c8858ad8827f01a431586490f621c943d386ff026a4e4c2e08b35282643fc0f88109145a11ac630413988be27ea09ac4cd006f04d409c8375006e2e845d68739141e04fc10888b70e8104fe1ba803702722eb409a8ba10e72283c5de85c717260f3c10483e8806f04e409f8319159a00dc1ba82e10b9631ba09fc375006e0844034805b027e04e432487a50e0e04d415c8833076a161218cc375006e0844034805b027e04e432487b10e4a1e9c3888365063230dc98d8bf2863304d409c837500b601a409f86490f4a1c1c01b83d90f4e1d4418c92e687b3327415cc75d17d500de09c82b928de01a41ba805b027e19243d28759026a1e9c15c8abd0276388c23784b108a6145c3a892af0f5e1afc01b9426870b30242e38be086eb04e409a838d06ea51345d0437582720e3409a80690c5619243d386ff282607c41ba864706aa137c2c293290cf25404a5c91e704750dd609c813505720f641c680690c5619243d386ff06ea534465842b98c8e04d415c433ba89a2bf2116c5c1173d083e95b8740827304d4107822d094204e43b782e1842216f209cc20f0272170c5c7413980d204d4107822d00b604e4250813f0c921e9c3a883fd0edd0ae6a2a84de827304e4034822d00b604fc32487b10e4a083c09a82b9140e06c41bf82bf1b261a1c5ce42b985721cdca1e42b98b862e32123c2ad0475))) (q (q (ReplayFast.packedGroup 6 0xfbc017805b148d00be170802e80e3090419a402f81f600bca1280fb005e0fbc038411782d6343207dc3430371028e79d8e508113001471d814b1dc901c6a00805b80b60fbc0b140678882013c0518439017a4eea02dc05b05c2016c85b805b0422058c1a1925700ae0bcc8c1913b00ce049c07a89c50465019e02d821102c60d0c92b80570236160410782cc80b7016c0b181f5190609fc12f84d102c6097c3218c8305e607d489d862100e22ab41b3811723061454aa18067078a0fd43cb94c50cb24b82038c25f1906058c02c81f50c860bcc31087c700e2022411480fa81131884091407180320f54038840b1a8e022207dca630c860bcc31080a308820f140ee85a301f6049c10480f5051d0776310912524ae197420d81dc84bf320c0b181f504be09fe80d851c84bf320c89d8fcb0cf2446c2b0951f2161048e32d866902464492044c3f50111091e1cc82ea8453021405b8a628413235c2b7887283eb44ec1a1800a837308240fa81b8841300bc1a8913b0016500417081b98372515411441e3849e17b20dcd13b005e0d4400582c703c644ec0178351041208a4260825d001606ec1bd871f0e2242340dc4229a27600bc1a881de841344ec0178351001626d20f1d13b005e0d440f1420386be080c0dd8a4884070d7c50f41ff87a23e020f1c00b140106e61018bc6828b0b1414d8e54805f00bc1b283670cd2198c0dc820903c605142f6924b05ba4f6c53141e38422160430a8310828b00bc1b381e3041244ec0ff86e30452137426a81cd028a10247254229a27600bc1b281de83ff078c20481b909b600bc10484cd0c8a44ec1b384d703c60f1c32e862106ea0e5418183110c3207fc2b741e3805e0d9c33183650cd206e40f185ed08820b748dd91a10146006412341e3805e0d9c89d836f06ca06e410490b70cc6097c88d826d08165314038831120ee007411493db03c509b623091ec84bf09b43f54209805e0d9c12f830b0372082424f825f805e0c2c89d83650b0a097c26e81de84bf00bc1b3825f0b460c2c2c281b922760dbc1b286690cc6091c8dd840723ce110411d907720e628c40e6834d202e3bfc7ff90190b1e074a12fc02f061616141b2913b09b6077a0dcc02f0cc606e489d8365119a077a104c5a30812091a0b5cc0b04be2b8a044c56f096d00be89d802f0c4219e41b78089041213bc0b5824b0bd9082604482110412320a044c089005e18841868611249d01960638372805f022489d802f00ca550c28a827e805f00bc1048390805f0bdc017940d05490bde1e490b6854b44ec0ef420586762ba20f1c617040900be89d808903c60a9401785152a8601941d18438805f0224017806504ff09fc107402f83c611840178d2105ee448431c85e1080e124a17bc02f20b6130418a42a5810a0eac03241e3a2760dbc04482f70a2a078c16f9213087a546403f8065079a077a0f1c2f70112078ca5886052241078e044913b05ee0214032800b083200bc82d84c105c20a941b791c120ea17040f1433d8b8233ca17bc2f7223e4484305898b19050c6601c84b285ef44ec17b80890632019418a898b0c2e18541d984092b190c6600585a4862b44ec189c00b28010bde17b8089010a0194017905b09810bde04482f72306084464142f785ee4dcc044808500ca0e9489d840b00e6011c8e0850929190bde3058089010a01941d28899067a182c044845d0f8a107a173c31305cd0a4e9fd8292854b002ca6d424784b6091c12b420f92e6209a0fdc84b04be23b20efc00b148d02260fd84dd28aa02220b1d13b001502260fd808902c6084404481fb22761884005867929b2509c311838503620a920b1d13b0c420c5418681df041e042430b861105ee013c03884ef0816002c9ef816306810c3e280944312ed07ee89d836f039a02241878209042207ec125913b06de41dc2f6831904db28c413641fbaad207ec1838ca086bf06cc0d88c4a861f0224186841703be0c3c107426d86de0734136430f80e2096c12b82ad04760c3c305833da242137a187c3fb0815022626b808884db0d348064089811244ec19e830f06be101c204826d0cc253121afc4cd05ee05140e68e4a867b02241048211093e127419e84cd105e44ec1b7835e86eb0dbc1ba4089861a185418a849f297a02241c8c2d50ca21302044c315093a127c044833da3760cf2044c315093e135c89d836f061a0bd4963840b04ae096c167823b07ee0dd404443858cae15421a0c42b0682289a1bad29d06bf0734ab4434197c62e5463b86bb18450cf62208c8286771714689431ba94213ea18cc661237610242204313867a33c428c8cda85cf0cf468142d3992e14cc479851919c10b1e9ea8d04858b25a40a78f3e854b29446768c0b21f632ca14dc9811cdd09be5678af084db2174251421f915225bc0668f208437086c2c6858f2101086e81f858b2091083e8628314840f335467685251a21081630a83b2840717045df41fb861a0c3c02a90c283c74e6468c41df854a0c520dcc63906a219520d7d3550bce0f742889553088201440018205014602f48ff90de82ab089c03582ab2b1d04fe3138629186904e64d089371b9904d608185de824344544919258823331849fb93dc817f0f7400440ad8cae140c3474075823e046416640379a5608aca8c400b80d2002c01b8b890c9e) (ReplayFast.packedGroup 6 0x1cc746805d2086112406587450f6e1b346918fe480e7410c065846880df410c8228449019601dc0378fa700be06ac3be839680df410c8228449019602f405d80b700e63ff407387a11d1a40e401a878f00dd0e667468035208611249b7407380ee410c8228449073201cc03043a384e60a0413b9029241e40c21ccd04301960e5e3a28465072b10bc1c8c403207901ce02e80731d190dfe7b4837f20810e1682180bd084a10a4a43904086ff05b40b88fe501ee4d721bac6cd029e12fc1b2d47b1ed10d7e69f8f68832f3ff474686cd029e065c7b443519ade35b4335419d833a0974908434986d247544db87a70f6206b4388872509f20de415f815913d64b02187c20d026909f636986d721d61c8c1878304840b081460740b984fa04246e686fd0dfe46c438f80b91c4d09f628a80a106d248840ce81ad12410816102834884cf14841334205840a09f48eb950b0dfe1c7c1b283751a0109f610282bf04fa389c388871f06ca364c680427d83e209f2102c20518b20de41cb871f03e21c44713827d84ba09f4574835105fa01ac1af4365840a31641bc826114aa0dfca85828306c90dfe1028c5906f209e41b2cae906d20d941a8435f840a31641af8b6486eb09e4a2a8ae886e702841b2871f0dfe1c446e693bd13410d961bd8379035a0afc27c822702b224ea1afc0c514a90d461a88c8a840b19ec9f38204859b043449781b305990d462e18d12869300bc5b2434782c626221a1c02f07190d0627a8f82820f184c30a81068677127c666433180324582195c64700b244ec1aa42d19c3a0b4218fd08508523c8a187c28306fd0b66a42800a852744046e642138c620c7ca8b910c83fb0b8ca6641f7837644420fac7510dfe07d20e7c10d13c906be2d889b7276e1724856933d28b6036c0d28a4a82731c943828719027104be9da8421276a04bc5a685e8825f0b6c0fe81af03ee4dcc9da80850dee07f40d7812f23964ed40fb841d039e092c1248e4a83fb160496b93b5083a492ca068569035e13dc0fb9373026a02f42c283db2a6647ccaa49400835f06bc0fe8580835f4ed430994af035e0c3a0fec1fd276a2d320fed3b5010a179420e866108b613ec244821283ef021433c85ed0bca047e22e831c81370a4c666402780d2058c32081f702c608dc19585a7004e0cc404d926d023e538411c861f05b20b7c19d837081370cac0b185710c1e11f40fe809b069107f60b1860f046e0cacab285130c3e0d0487381fd080e09520fec57103fa320a198c02703ee126419843418ae20da464143318ae2187c0b1832b046e559404d83a305b210146a3402783ee00bc2b88026865700bc2b8832b004f009c1988c828657184c289832b094615ac0b1857106824a8426684030802173c2e085c718fa31bc2a78c90868315c404dc09b190507de0b1851303ee184c1e8843f065649b20fbc3d103ed0cee1a3867b1c2223ba0fbc61f046e07dc307861708f60ceca7541f7846e55940fb84071a8d07de289843f0c3e07dc30c433ba5be36d219cc6a708150cdea4491ae843b0794017821c8637147c237847711c50c561b782de81bf037c8c78d8904e61094023419f8dd6067a188cf611d0a052c7cd409f8b7a027a186c599013d0c2e8d483048607118c21142f78056005c10e42eba07e114c822426f84f609ba14bc059215907ee0fd89d68433358c14b41d99a221154605407587ae01d42bf4031aac600c410c81d8826304c449542a58c860a92170c115248a0822166d0ed02fd0b1e52c811519710b166959519076a103487b42b786d23eaa0adc15b169d0a9617d957283ef53840fb429baa1e526a14ac50508f60c6a149c2f3230a495a147c055043909fe29284e6845f00ac17c822f2a79027628a809d26ad09c66ba88a684bf19ec859425b81ea5302120cdcd0e7a2682104c15b254507be09d8cce823300bc09a820902322ca41208119026a082402c8a2303de2f72120c119026a08245118b290df22e4208cc02f026a08242e181631812046402c93eb19a6293c1728629021a44c2119c7a70f621bfc3888725027108a63d287b1214e1c94297866e823300bc1148119041204d42e18a4f099633ec0b281b70fdd0466104813502324faa114c02f026a44ec1048b171436043437c8b8500b220d45e74211a8ca0daa052c0a52a91082601782090b8e256a104c5c702c6016489d91d50f4e1ec437f87110e4a17041c68c21144a04e45f041f5822a0c142bc849483df043441a408d811a103c79541dd85f60ce20e3c02f260d071606e85da819f06840674119823207120dcc081010a13f209ad329013f027c09a836902c604f616a84a7066e07bc09e82b7272104d60888585026a0f6c1da809f00d21604a8086150c0e071c30e84c90a120a540dc41c7a6c6193a09ac09f0a1e07d40ee8d930cf20da415f85e523da118c9a584d1035a216c9e19550814b013c052409f822204d40178069280e2cac0e3809f0b8a500a03ac61300ea49b20fac16305b60d1c3ea825a827b0acc2c095631b0a04f20f6c02f1655077630e924f0c1a16020e3c1150be24eb4324409fa82e27c200dc01b013d029614980a5017609c20dcc2cd076d06be33083b082d701440f641238c2a0ea208dc109017f02fc0d740fb99fa29440db8c5280b70b340e3402f805e50940dc402f8372)) (q (ReplayFast.packedGroup 6 0x1b40d680fd05d640fc0a78f690d9a03d406a8143094a00bc19d903d0076131485c40138d3e229a000c0ed002641140198ffd2086151c22480cb00ee05a423287470e8a1d2c35186db003e088c0488001007e00d403090291d1a092c81c82c10129007e02a8f6900663ff400f816d02e201ba02ad043002641140198ffd0a8e1124065803d02ea00a481e838523c20242019c033017a02ec0c180eb1e1640e402b80550d4a02ec05e81831e16039c7468035003e410c06591b918f2024c81e9041084a4b8a02ac0551ed202ec05e81831e16039c7468013208a00cc8cd814b1f4e03fc0a180e1094a40fc02e896100e5015600f8013208a227c7f281a9006602ec05e81831e1601dc0738e8d006a03ac81c904300264114224821f053e40ec15a9030803f138400f809b1fca0294785817102e63ff47b480e701d602ac02a8250815700cc270801f01363f940528f0b02e63da407c8013120a0712052c0130066185c270809b09f6141c33489051fca007c0b680e31ffa05bc7b480f90156173418382f50149026e00f816d237e00ca00fc0130066042c785801f1ffa039c746809b00ba40fc05b80e11f4e041483e80e91fc904161d886c681d3039c7468033237e06040a58f6881c303fc6d840b78026017481f9045006606a40d58fe51f4e40ec19792648137007c7fe80e702163c2c009809b208901ce0399040803f042c78590430026411422480330196151c81d801f1f4e00a40cb903c805310bc8f08d9e803f03fc0824013803e03a405b8ffd0066038478581e5024e40f482180e11e1603a40198029016e3ff40e08d9f0d421b0c81d8485237e53bc7d380131fc9079e203903e81d3007c0b68127207a02dc82180e901c240e4785842f1b3e1aa43a688d120920b4481d4127824e102474641e582e246fc7f241c1834640ec2428fa6824f01b400fc0b7005200cc30a860b1bb2376c00f86cc816f00a405e929280af09cc1408277205240c40f3826a805300a402b84bb207d015e02b903d01c23c2c0209043085e129445d87330e7e1a8c05b4029894a015c81e90431d1a12ec81f803b0051015e81d84bf1f4e00cc02b80e7032e3ff202bc03301763a3407e814b1ed203e402b849f024e04ac0e082f306d907160b6802f0259065e0a48f69005e03e419d41698862410a05bc0e11e16039c7fe8d3f1ed2032c048819702da05c4270806f82d23f92019c0332086032c037903f02163c2c05b80e71ffa071481e842f00821ad43a4874723361cfc35188bb032e129427094ee838b102405bc10b1e16410c037903f088e3a3405b84250066042c78590430852410421788312079065e0658d3f012211341bf410b8066038407180fd9ffa0dd4746406f80de03b60f28f0a80df00cc201903d0976410c065842f00de40e407580e91d1a03f43da904901da2a54216904081db40f4821842f010e00cc0658dd91bb6165c0769041088a11942a294be81fb3ff43a386a307520d7a076c4f1075e4304a49406f8066100c81e9043085e021c6ed8dd9017a12ec15f84071d1a03b405b85530a7607ac225904120922a5427885968067410c05e80bb208a112401985471ffa039c0c18e8d1e1601bc05bd043019649c4453406f8066017481f80bb017a410c82285471ffa060c1ca8f0a80bb02ec05e9043208a151c7fe81831e160174820806f017602f482185471ffa060c78580eb20720e8c05d80bd2086151c7fe81831e16039c74682710f21017682185471ffa03ac81c80bb017a060c78580e71d1a11241d0842900ba31e435286a123361c9c4b085190821017605d83a28067411402e903f03ca3c2c0198ffd01ce026e0398399208101ce0738e8d006a410c224913f00df410c05e8425085e521c81e403380ee018c82181c50066410c224806f1d1a03a481c829f206201cc3a4874723361cfc351809b20820e842148961089e10442558fe509c2458c7d3409ba086026c6d3879d2051026e212842f169a0e9481e406fa0861124065806f0e9210c4232406f80da06b482180b71bb2376c8cd86cd029e065c7b480f528f6129432184b91176042c81e839b00ae127c1d3809a80674124037903901d23a340758ffd00c6410c07e8d430e921d14184876d0bae00cc366814f094a0d92184d19b07e223142528fa7029e0d9207ecffd00ee0714821406f80ee018c8218449019602f46ec8ddb054611fc0e287490e8e1d147fe86990d461df43db80e700de06ac81d8fe51d1a0e647d38035208203f49af8425085e0504555903d06664b34864830883cb0394070825880df3a3442a902880bb410c822844900ba01bc82083ab03ca3c2c07080e51d1a40e4151807320921d245a68699086a0e5a0f2d045208611240f286a90e9a01ca0f2d04500ba01bc82083ab016e0ecc74680e901ce40e47fe82a3053e41248188b4d084a434c6d38d3f0a0e40a47b4929103ca1d8a1d9d043089201cc3a483b18d32229a1d4c06d076101be821844900de1d243a386990e7e1a8c1d4903901ca03ac0748f0b1ffa10a469f8f6907631b34261947a8753410c14f903b07523c2c1d8903d114e101474643b18aae367c27084e302da45bc7f243a9a062410c0708e8d10aa40a4134c28d04d10e5e058903c80df410c065846508523c2c0728823207101768219045089201bc78580e101c6) (ReplayFast.packedGroup 6 0xe342e88b6c80d719e41e993b109a2011c2de405f8cf217b402f85550492092c358922f052201ac1e990c080d7155433c85ed00be092412586b1245e0a2425382db005e0dac035806f00be19e42f68249047a0b6c2f291e709ba05441b884610bba01cc02c907680e741dc8ec820480df19e42f6805f0512129c16d84dd062501ae33c85ed0aaa154c02f8db90372092400e808500fe02048449087210a3fc418f84e3124d018600e884b1026275c49a808d1325017e26e8d930b0a4ca416a83d3013e500202ac33704d5014e28b928e809b55dc187404b82b20d6a024c04f01ee061c09240478bda092c2bf94c5075a0ce2022c6130afa128a020d44d196900fe28a836901420674035403d88061e4a019c0330ce600f2019ccab02c62fa40198ca91956016465693b70b720a5a01ec03d27ce2aea01ec5c5195100ce0178b32805b0d9c228401f9bf6229a00bccb9021e2962009c0bb0562470a008c7490f0a16da007c0d92255003617186f121fd0006821800d002600447fe80010aaa072a006c01f0a8a004c007903f088e00340088ffd000237646ed802d1d1a0364019915b0b42511c7b48425002e014c0a58465207a3e9c3a4839d0286466c25283ec8067376c6ec800100223ff40098fe2805b3f8c8dd401f802600447fe80010395004e00680111ffa00040c9801303a237646ed83812075004e00680111ffa06440c98012801f101c00680111ffa003c7b4821722b6062c20180011bb2376c00f84371fc5007e10b87950871003e7468403207a03640a58fa70986050c555802d1fca003c8a88a9510c24114820904909c6109c2ab94f10f69003e0088ffd1d1a052c7d384c3028e050c006807f00020fe40ee81a704b10036007903d003e00347d380111ffa00046ec8ddb08123a340a58f69006607248cb86ea806700447fe800f207a007c006803d1f4e1024746814b1ed24a1c24f803f065a00ca01fc01f00223ff41c9800d1f4e3764000800f207a00f42048e8d02963da49438ddb031e072a01ec335002245cc7fe40139bb2376c6df400d801e40f42048e8d007a00447fe800d1e16007c0a18025007e051c000904700b2004c8208045043616a410284dd1bfe0a6a009c429002500f60078390801b003400f80111ffa40ec0a08025070e01940d3400d894a007c007903d1e1600447fe8643054a01047b4803d001a05b4823801d00b201240d38dff09a6012c81f8047295647c4102904108ba086a025c46122350126785800f207a007c020800d02da3da401e82a5094a1bbc17c80e1008f411c00e8001207e47c4820822b009a3a34192821b008b0ac422e90d4801b3da40088ffd0002378c0e484d3099600344c48059208d0106007903d005e03d419d401f801e40f42048258802700d441d86970d46034c048913f02da15140e5400f9e1610bc02083b5001e007c0098045010a410421d839f077a00bc2458025002a218c09581131ed10116746842f01a600447fe803f24e202c2009c00f1d1a3c2c3978012803f003c74690391e160ec421786a50e921e446d388d104e609dc8149049103a40c2007cf0b085e010400f8015002e012c81490470aee011481c8da70dc21a940078856808b079c217804100223ff41f3839d03a60efc10d8729053245e482288bb095612940a18fa6803f411c00f8f0b049640a421780450e5a4dd41ce81e6808b10bc02080d30d4a0a1c049403f889611248248299208900ee221831c803f411c0178f0b085e0ed406980111ffa000481c8253003e3f9401d84670e8e1a8c6cf816d0396072433e85ec807700447fe8001088e1114224903f208241141d583410f2a110200fc01d085e034c000801f11a2119c824844305da40ea00fc42f0082034c3a487470e5a1a8c6cf809302da05cc13982771ed240c4094821d091615c41e14011803e3a3401d8fa702923da42038409009240fc81e9043073a111c01780dd008e3f9407980111e1605c421780291b3e00fc06780450a8e1aa40af90390e9a2d12008c03b1f4e05247b4801f1d1a0124204903d2086101c81f839d005e03740238fe501e601e422381a300be004402a8045803e3a34204903d2086101c81f839d01ba411c223824b20524dd4396874908cd00468238001084a029c139804504964a2c008902920620ee41dd81d703f1011681c825301be0a34247401184964a2c8149031008a15dc0eb801080ab01e481c825301be0a7c81d82692061011e07b8125025605b40c3848b1e1600fe21786b2807700ec00f8e8d20862aac2528d23081221a481f903d208a22ec8cd87491a8500ee00f8e8d0076102481e8055004a101c8219047207e0e740309045007e011a030c0011c06016403081372075018681f9049043616d4933404780aa101c81f80632086111c06e8101081240f47f28f6902de068403c81ad1bb2376c822854700523c2c81d814706663c0c023903904a6037c14f82a3206241241468d82808f4114823802f081240f47b4824b205215dc02391d126d216f45164047aa0649b402384150cc2143c32a84de808f092c02385150b7a4d2c27f405d8556015e145826a80ab102481e91eb208a101c821903f028600fe06e84a51176466c3a4879a8077007c74680f5005e2aa42668142803f06b4036814f0d9a3da407a8db1003d00ce0178128803f)))) (q (q (q (ReplayFast.packedGroup 6 0x40c485894d241a13644ce410380f201ec99481f126f10406057807900fa01ec3f1880b01fe1c543c185c126ee200c4049329263207c49bc87d881ff02bc03c807b06b61f8a07ec0af102200d448b80fd135a483436791b101fe23aa057c0af11d600d40578917005e2234080884900f201ec9c6814326f21c4408481f10e3e11ac49985c313a9040608180af806a04040574111822607f2085c113006502be057807900f6042c41f8829104a0d6c388871f2215042e08585c511c9042e085807900f60d6c388871f0b8a442c488410b8b8a269a057c111015e042c03b807d00f63c54792952b0385044615b80af021612bc03e807700f63c540638dd48217042c0578369043201dc057807b1e25042e15b923d022202bc03c80771de902be1b48fab02161e34339918b014201e403e80af11e2265c49c895f24121dac2e3871913864e340ca8892815f0da47d5810b0f1a19cc8c580a1024e04943a78775015e24942e1898c815f01e403e84e90a361dac3b487190f8203e446188f9271a4434238885f015e226a093c07900fa01ec4c1806b006643e41ad410b8ce6042a092c07900f646c4092835b11a904968d890f500f201f403d84e909d6490c478410b83120da430d810b0cd504060808369021649d2088d3c72299042e03e807700f6195c3c681111aa6042c6ac41118f1a474c8bf81111b0a0b7a088c78d22be01f403d8d7d1bde1e645328df2820300bc33a84d909a6040408888668203040400289af10fd04060898143104a00140804111927e232c9c687130e161d74a0f88a28203044c2e4814311b900d601a84dd0201042e9e3914e820b041436990eb0ea6042c08a91c482174abc436410580f201dc4e84101806a03f607e8005137903fe9c68104806b04440808035132201e403e802f111a2784274876b0e3203fa01ac02f024e00d4085815b09b61354092415b8ed61c649c6814989b6232a085c4db10cd00d6085807d09aa4cac436803510a5049e438812712c6133c4a1811311aa050e929938c824f21c409384db1285049e7f088d4824b01e403e9209213a24fa088c101135a260c26a896708ea01e403e802f09d602343b58719271a01aa085c113248d0406080810b005e01e403b8111011a01ac3fe938d0e2e1b5c91184db0065044616b8111023b1f4c2e2880a82234cac03b81110b8a0e3416688b482234cac03b881b059a2082085c3630cee186c37241018cae0404408850913aa170408e89bc82030404082c02f111904060808849020717144ea410182020ba44ac410180f201dc91186cf236203fe9c688ea81fb17044ea40f9837624aa079c02f162103be0178b0281db48343ec40d381a60212051c0a3062103a60ad8b0a80e3093403840e79aca359c33540e38b823362070c02f1685037e52b8115196d037666a81d919d9034e6e6806a819f19cc9f340cd805e0d52065c495021200840f89384817b016432540bb80b2193a05bc7550bf100f633992c9007a3e2a058c1bb243902ae08789e2813f4ca404f40a9821a51b2052c8ab0bee539a04dc65927cd025602c91d48127558c068905b094d02462e88e60810b020433d808481030e349bf809116aa040c040404789aa011c2de40918122024c02c942516b1024e5ad8b1500d6024c57d93bf0f7e1c2c3de8711239205648468635010209cc988959927ea036c11081ad057a519427c86f50b862c9a049c06b19262c5457d8b5b0c6a0244040887510f217542eb858d042609ccacc86b90e16069439091a506f102460468b590016161c0468b5925a21ec439287a5214e2d6c3168b15010209cc43a8879052e44ccac083790baa175c2b6408d8ce602169f380818dba29aa018c3cd006101ae118806b005e2c1ca84808501023012042c085013e0834046408580d602145ba406b811a01ac16b8bcc80d701ac0498033005e2c1c02c80a517fe172404d8a8d0f4e1e0437f809503ea07c450982ff0bea0242052c0a927620292054c08d00b23004313864b0f4e1bfc3c08093006600bc583809503e20c1417f81150bea284c0488bff2aee02965ed85c3180502560178b07012600cc04a85bd17fe02940fa8a12814b1d4437f80211a5604241da8494812b2f6c09a82348127024c04a8230813701648ea8c06812b136c6028059005e2c1ca3e8111180207c4313830a812700bc58388db01262ffc03a89ca8127136c602802f160e01642e48a8d0212193c08687a70f62284c3c08725004e30042ae85c70122121c5ed40918af6171c1da8d2b17b5023654685c51805021601783c1160d020626d84d500662d7c5f740478ce60f4c9d8804680e7051c7de406ba84a3012030cbf51d0e30e2014c0d30051017e034820480ab44ec62940358ece52da008c10d149100166c98011265215949648403000a182411e85aa800b017c00285031b2619e42ac85372aea0c72008c0050a06017c33c85590a6e47b2002c0730cf2017c26884dd259e364c26b911b00d615c4017820128aa04a402a80a90102001400880771bee092412782430ace159496b809f10c2018413280ef010a033401a8b570a7e1a547c28f871ece4d847b840859ca639141378e4880233df47bd8f7f1eb2350c0348010810300bc2ad40738cf2446c6c98463056217849948565047a529c03980c10a8501cea77813280df) (ReplayFast.packedGroup 6 0x372c01c8e0f05ba0ab42528059040a029c2618e010b16384c15d8e091c0a03641b040a78c060dc492e402d842a00b2051c5c10685024e4db81ad048100d631280bb0f4a429c3d386ff00b2475c89993b7052e00d40f9826681034ebc040848d019502262e0944d0719020602c923080cb4f8c6284047a89a2af201ec06b14920044ac28ce680230044042401b803619cc00284d5018252fc099401b89aa056ca1282db0126191c0028571007a006c0238125014616142018409011202040329513211e16dc3c28749014e3a0c6a18eb8814f16dc3c4869f0a7e2ac48c88f088147056c0498047024a006c33986470ae2092412586550c0e15fc2018ea520fe14fc78e4089a1323aec29f8f288037056c16d80050dd6006ca1291ef02b5020633991ec803708040ad82cf284a00f411d82dd05b600bc15f80930ce6191c002857102be09249ac824f0b0a184c2b383b50b7a136c1ed80a7025e47b486581072a1a006c0a48081284a051c3238571014605142a380890a7e3a02083c1470b7a0ed401786470ae205a4083810902922cfc040814303764a5caa74169876a00bc323857101ee052417380a3028a02042c785471ffd057e0ad86730caa181c2c0824b284a051cab4415b8ce617b20a4cf271d6214fc8484143a902164c04f409985ae026209ec093041a04f416b84a705aa0acc0e3413d841a519409e40c181821502037cb6d0c5a02144ff8b1d00de2552093c5d1052d0246316809081c755dc264834481c303840a18c6c81c303840718cd1024e55dc51c81491936056c9fb86730409056e9f381268293038c668859901c633441068127824e2b2a0a1c5c319b1049e2e28cd8813f50dc04f91fd041a309a04fc127185a47f404f8c26824f30ac8fe8c270126011ca0d4081806602040358113064d04960b580e52532161201ac035035d047601a8770816b00d405a411b806a1a12082c0350dd1040e01a918e82031bec1ee92e70646147207fc1b3036230f207ecc730b8633aa076c64b0f4e1bfc07e8305023603b207ec64b0f4e1bfc8eb8a1127ee2f9a076c0690c961e9c37f91d717f202f62e18bd8812b083404f407d805e2d4403e8cf709b613545fe8ca51fc2331203ec07d012a2b5c2e28cf4812b01a404a8cef017a3294076957727ee290a076c095061e33ba05ec09519de133447d80bd026a07c457f8bfc817b133447d9577148655fc5fe40af82264eaa04ac5c119e901f60178b5080f753040944079931201641a34077821200fa00dc01b025100d601a85c100ee1e9c0574077805e1c440764035806a01dc1bb800b00fa01e403d89db012a1e9c388810280fb00d4034807d0f161ea4327407d806a01dc1bb800b01fe202405e80fd006a01dc1bb800b0aca4ca411c803500d201f403d917b025e41b205ec03500ee0ddc00580ff101204042f785f5017a1e9c38893b100f60d5c46e4101806a01dc1bb800b01fe202403e807b0b7e173c08089c3020a1e9c04a410580f201ec388835b11b9040601a807706ee0b6207fc03500ee01f403d862726ee02f44e187a70b8a170c00286d1109a24e44d99577241a205a03bd13b00ed03f62e1892881db0e349c688e480ef02bc03b87a6815f00d4056c0690c9d01de388802f028500d60568035005e217c07f80fd00ee1b4c875892f284a226a03bc0ad006a00bc42f807701fe043403c817c815b02b405780ed005e206a076c0af015a03fc07e807900ee06c408681770da643ac4979425104102be080802f01fe03f405781b1020a021407686730dae1c8c4d8410581fe06c408080fd00f201dc08681770da61b5c8758723125e0c14082828329050416a1288ac8203040407f80fd00f201dc0d8810d0b9205dc36990eb125e509400288b0820300bc07f80fd09a6041426c886681ff02bc08e80ad815a02bc01a807900fa01dc07f8997102e2474092895f08e20402092c0fd01fe02bc40b8035123a02b44cb807900fa01dc267897b08ea04060d884f281ff03fc05680fd00f201f40928983024e00cc08086cf21ea13b42678966820303fc0928101006a241c03c8077036205ea093c48b024d050e42f938d1185049608080fd015a04940a480050285052603c807d131a48242768953099625c20a1c07900fa17044c3920909b22532092c0fd015e01e403b876b0db21c6400281250b8205f426c802f1459049603c807b02070d6c47240ff815a02bc03c807d0206205c3fb84e90ed61c6407f4103806a02b407e807900fa01dc0818997123a06dc279847108ea257c267897a820702b40178103241a04943674103815a00d403c807d10be240c274876b0db202a2056c0ad11e202bc0568817015a03f4081814309b226ca0a1c0ad00f201dc4af81490e2e1b5c9118142829302b40a44103815a040c90686cf236205269c68143805e224a081c035123902b601a807900f6040408188e512220d6c38b86d7241a269c05680c50719040e07e8103028619cc03c807b06b621642e1829d118d050e081938d0286170446e414382064e3401a88c3020201f403d800500d6483436a85c30f06231c9bb93b11011040e08080fd00f201f403b807b0e2a1c5c3c186d70b824ddc404815b0286488c081814882b700d498c890b241a02b44ce4143815e00d442f80ed10fe0014042410381fa00d403c80772446)) (q (ReplayFast.packedGroup 6 0x2d2c58983491649017601a804d004500fe01a802300d233ac8ea912f2a0a1e9c08481f10e2200fca27403baa0a553a01aca2900460cf4676957715a900ae3d887250f4e1c441bd83790d8a0d5a011c02309ae00ec01a8023005600ec011802f000a2d2a01dc03b006a00bc0b180bb0f621c9402e870d13ed017601a85c90046513426b9455157100ee01d803480af006c5d94035806a13740114035805e44ec5208c43169e06c40868e8717f500ae002944d1945008e017803500ae008c4fb808500fa1a2426a8b3c804700d4a128057006a01f40118a3d14120b8c0fe88ab0056133c519402380fa017c01a80731762008c5d284cf173607d438f805c804704340114073a752015a02fc057006a006c51f93a91765017602b8bb104c2282202bc05d2276015c5c08035187a28640178b13097a133c618405da276015c50c802f1626027c08a81cd025203fc1b78f5a80af509401ad13b006a310c01dd13b005e2c4c50c93f7013e310403485c30b82306461f84cd0df60c3409f81f101d900d689d802f006a021451e8ce7001602ec119806a806b00d401d8bf90b8a1a44545403b806a2fe42e08bf6806b00bc01a89f7169e06dc03489b700f900d601a81f123ae1bfc38f803b04c2290201dd1d70e0a1ec40564035806a03145204035823216f40b1803b0fea28fc2e4807d0b8200d201dc233017500e60578776805704340898a2a80532be409d8779160900961a98072804712f4a3a87770dfe37345b9401f803632f200ec5bd27620f4c1e6854880330c5c0054015805e2d8a009c0dd14a1003e0ab80af0d7900069d0800f00020074707400f8002020c333801d00fe186c121824f0492379c6a28df51ab64afc0fd801f062e058a000c0150c36187c310800f0002093c0098019025201e46b08d1d029a00940618d688033003c000824f002a199432f861b0c3e18840b680191a4a00ac5558d1f004603dc0c384df0676346c86085451a6e102c6a08559005242ec2228d3c805700041278243003234a40078013002a19942ff85fb0cce197c30d861f0c4248ec0cd93c501ca137c2ac802b0b4e0c0c15880c88057186c31091511a72163c19582048033003c000824f0026092412180150cca199c30f8621003236a46d5803b00ae53040cd802b007203646e040398072186c6db8383019a0c5c6fe805d1b59015e00a861b0c3e137c31093c50cca197c07b8187067635448608dbb0aee1cac6de83410ab100ee33286671ac206640a58aab1ae5006600780150cca199c0a6814f003206645558d5c8033003c000814d01aa05b41248243002a186c30f8621007635dc26f80392322151434b869b0d461b6c02b80f7030e04ac6a78019011e09cc3ed94891af5015e6bc80d502da19942fd86030cce186c30f86212982066c6b8802b034206fc1bb80cd062e0cfc6fe82af00ae35ea01dc6650cce187c3108aab04b5004e00a86650cce197c30f86211b8e351402f814f1b1a0d4455580f500f5000630d8e0f001e0054009803b048a00040598205014e0c72059c0691c1d004e00780150076004c2ff85fb048a537c437403b9b661994333865f1a6202cc0a7947b01cd003e2ff85fb00760c74007858707f238042d59445047a091422e8dcb1a62382418c8e04801f03ac01d861b1c1e01a418e8443040a029c000823d048a372c69882db03a238242a2800f10a9029e2c7858d1c021184709403b871e1bac1218d570bfe17ec01d80130b560fe40a8403b8c36029c10282430a8a093c12480c7020e032c01d8d290b1e1634097831c819737242c7858d1b9e032c6e9403b81b2215434f874d0075041e6f2858f0b1a389471980cb856211842f0403b807611a2063c0cb1a8a00e418e84431c6203640ed40a78486186c1c780cd062e06b415f861d00b202ec6f387b10e4a38c405382a906fa42ac4a440c182c60b4a059c0b31b01017e0a6824f1a89005616d861d0c36005416a81de802717fc2fd80c70025009630d861f0c42363403c8d5c802b017c33286670cbe187c310823707fe0c7400a8025003a4c74a7b812d06a102ce698814d1b65029e70780cb049e4d1c6a2917d00721a5441d405f8c3a188416a805f010601fc00e82631ba237d46ad827b06ba211442788430ba238d202fc05f063a0b24099936680bf02cc053861b049e130c7078e010002163c02f40b3814e186c16d80b30182081408381f104ae36bc08f8601063a0b24099925f0652387a08fc0a70c3602cc0608205020e04946948039023e0c74099c46118e9047e2528ddf07ca379406c8361023e3782092c2db014e186c05980c1040a041c0f882571b5e163c092832909863852097cd3908c23522092c61b016608142c6858f014e0b6c16e80c1020e07c412b8daf0bf6180c19f81251c5204dc9b341258cbe179432f826c820f0b540658107049237242c7858d1b9e374c230831c820f199430e86670cbe187c31082571a62000417b858f24f2380431e80e6816702cc03480cb9ba2092470740b385b6029c0f882571b5e01646f3831705aa07546a2861d18ea38c42e780d923221a5434f917d0e9a089405990ad08ce109412340c185aa187430d8621003a098c8c98dd0814f090c12282ad0cca199c32f861f0c4234c4053823b003200ac09580e7028218da053c243048a186c16d8d31047a) (ReplayFast.packedGroup 6 0x33540168c0b0c5e0024629802f16c20b9401b86710f7a1f0c388872506b20dec0d68048806f00bc5b082e50c5e14240b684e11372145c29680370dfe1c4418082ff06ae0d64078804303ae05640ae84fb0d8e11b408d879f0ac6343201bc52d0a560024629862f005e2d844dc871f0f7a0dec1bc866f01b60a8c05a86c9006e1f9408984d7196500de0d685172a0600bc5b0850909c205641c48905052653041b48116805b002402f8c528013195c28483630cf60022008c28504fa4e9a000cc85099a302c027864319fa028405c8b6105e600b402e800d0cae12040088161006e07a4000404f977e302c0178cfd16c2013c28d95792626440c3de87c303e20a0c3888ae328ca0b2a027cb6106ee003435585090902145c27d804f1909017e67e80b119a9013e5b081591816314c02780b923660a0c571405d996602ac1628a5080af04543f2404f8e1e2682024cc0b0dfe3734284810902b21054523403f805e2d8201ec3692ab900a6341801b005230e201ad1d71b9a07c403b40298d0600d401488ff00e900d6005802f162202ec3d386ff013e044c6e68bca8053285c0148c3b22321e9c37f809f021e1d4424885f7060203ca014ca170006046400581f101761e9c37f802f28ee2c42000c00102a900960009370804700042774021800242d2009c0010d590046000887280130004335400389b6135c00484cd0a7a000c060913b06de033483a400989ae13341e881ff005e002402482948007004402c851107a210fc26694eb0046004c004800321a61532009c00107a2004402c8023005e004c0ff84cd22760cc424d804f279203d401093e705aa17a482d859d0416102c8a48070804304040ff802f0a3a46eca33828f046e0952009c01101761e9c37f80590a220f4421f802f099a135ca75809d0046000c00980208047196470881e31a8d004e26b83d11a560c8c00884cd0a2210fc89d802f013a53ac0ff80bb0f5e1afc001810900920a5486986230376004a001c0010012128c00190d30c12185c117840b25be4e42010c10901a5004e0ab806d0815004689d802f0042135c26d84cd00460b4c29e800d07a2144410181cd0026128c7b1846d0022139420694ea80270004017802109ae136c266802305a614f410181cd1b8a0f44810851108820424027802521ba019c97380130ae6409a012c00d005e181c3208841040a004c037803d00c2531c3bb85790b59008e01084d7099a0f44004847b004603dc14a4023805e4f2402781fe804314441e8843f09b601d46958a46801b008426a800c803f11bc05b92f0801b008400d802109ba00bc03e80210046003459e802901190036010800d09b6008c00f807d004a2ec45d28b9b063617242e7934114fd0096010800d09b6008c00f807d004a172416b8ac4804b0b8c0128c95105a1c247f640258a7a008409d8024801b008c03e800d004230c461e8b131702147c979803e804700340108023265630c2011c07d001a00840118c3d162600d401fc4db013d00d608989a280474cac010401f804232f426d8ca3005e2d2c7f08bf6801b007c0068021005e006c5a5401f803e033c010401f801a17240178a68801b008c2e4803f0a8a01f4010803505c6003445584cf003d00d601a805c807f015c01f802109b2018c0104057807e00d401080790036015c02f8ca280f300d403e800d1761017e0108113007e134c778801e80bb015c010403f8b92008e01184d50041008e01a807f037601f401181f1007e48745d2403f85c61c02011c02300ba01fc03c851300be0da401f837701022e9465e81fd021201ea040c07f0376487403e407f80ba01f401080351762136c006407b8b8e319c050819f044d01e603e800d173607dc5d2405f80ba01f4568805f158a07dc55c84db0041017e02e8021099e509402f405d8042017403c84d3158901e602e803514fe0b8c0108fed09b21c244168ab880bb00fc011850f05fa017403d85c100f101ee256805d80ba03f2006c00d0042442c38e90a7277e173ca06400d92fe00cc8a294d102261bf437f800d214e1c7c9df910d06f20dec15481a508ae036c08e40638036338a02fca7f15720444568405d80460da4287837317ed00fe00d8020806b5094010c07d227600d4005805d0b8a0174011805f00c600845fb957701790086031802300be00d405d87a70dfe01ec8eb8dcd03e204240108135007d01ee031802f00be01740118b4b2aee5142031c5c100b9017e89d8a9b006a01644db80bb0f621c941bc80db10721e948539133034a0a5c151805d0ba6040a02ec05d006a02ec3d887250f4a429c3d6871b0f4e1c4437f8059062e189489d802302da31045fc8ad3136e0de414b9133034a0b041618457005e018c1c6827523ad00ae8eb82e50055017602e8ceb0046017c289913b28ae00bc620807980460da45fc83730719017e02f805d00f22fdc017803501761e9c3a886ff0f0201640118b0501022f9a03cc05f00ba33945fb405f806a02ec3d887250f4a429c3d6871b0f4e1c4437f8059062e1894011816d00f226dc1bc82972266036c0d282bf0546115c031825d0d5e07c48eb805e80f344ec620405f805e017a031c35706b617d417882ef02ba1b2c3648773020a02d42ec80630b2901ce05d87a70e221bfc02c862501261984114405f80ba00d402c913b0046))) (q (q (ReplayFast.packedGroup 6 0x2e84000801b045900761a580008033509400040178c5a18bc070401582160212007c113001d00462b992768013033c0004003803600060008015000204f403040018012000c000869080070074000c0010022000cabb806c802355dc008803680070f4c9d880030b0a01940f88090800300bc000400d8a3e0292003c5090019001632b800c8003005c0b6805f000617142e185c100560164000802d01360b5c0028099000e00c4034848905f649a403240178032000c2e285c30b8200ac02c95770001001e0068067000e0b5c008802a800f013402e804f000e1dac3b487250e321f041ad835912fa17cc0f085270a5219bc2dc82a706f606d41bc400782da013410880030b8a170c2e0802b00b2000404d8023000e0214104804a80231714001400b89ba0014004c0030b820002003c2d70d220da401a4003800e000c3488003002e010c03a40038012015400180168013171c0004007804a014c0058049007e005c0038045036e0054017838d0022042405f8008804b005c02180750011005e013804300de003400b8009002a141c01d802527620f4c42085bd00ca11042b481f100a218b402d95030a2e19c43de86ff23ae0d0a012c017007600240028045008e002c024805304c21c7c37f95890685005e02b869100160124012804500ae014c0db806f001a009c030850704c2487438f872300821b443bd8481002e048202bc06f001a002c02480430a120da4071806100760dcc1a1402580de003432b802500760d0c005804900a601bc006804700c604e402b875702b214d4894804080df0d0c023898f0075001e00280088003001c000406d800e50ca034c00700dd019e00380e8802f001c00b4065800e0812031c007058d01860038c8480bf001c447405d800e222202cc007165901560038c8e80a7001c52c404f800e2c72026c0071615012e0038b388093001c62e4047800e32e2022c0071a09010e00389d68083001c66e403f800e2bb201dc007182500de0038a92805b001c5b6402b800e29c2013c0071a31006600389fe80170b5c0038a47000e002c33d8d972801005600394008017001c609802f000e0e340058a5905ca043418087030dae001468281b3039e05fc0069401010e1414aab400b800e2964172810d06021c0c3bd87550dae346465c92f119ba001468282e1015244e4006815900a65002004ca47000f0054005800700060462003c0090016000c0038c82801307c4003800b02c601640138019005615fc022817900760022015c3d700150066013816301761e9c37f81f102120c14004c1ed000f01a4a2a8015227607340048027023208341a682d5003209cc809900b047e09348048e890542025c06b8006804f000c0054015a27600bc004800b002a022c1b480030a2601a432787a7004e4fac37f87110059005600a800b0006320a00ac00b0006083c03a800b8016025400a400b805600dc0058009008100de89d800b289a0124019402ba8aa00560b18015289a002a00ac01528722b0a00ac0bb001600542e2913b013e00ac5f54015a80e005456093b1024e2afa015c7a70dfe00aa00ac047001700bc0058a6f009600bc004800b13f6005401f8037162d00fe00a8f75215500de16a806923aa00bc6c9803f0109002e0258691009600bc00580bb0f621c94002913b006e0212005c00b005e010c5954015805e0e34539804b00121a4400a404b809651540258005005e29ba025d13b005e00240258b09005e01341c685c514bd012e0178009009600540269430809700bc004804b162e0134a17404b8c4a00bc042800929ca193489e89cd0fde42ac3d387b10a2e148c290800d037a1c443928f930a12540c1bc82a304ca21f45a08103110609e4025404991ce027a021c01d04be210201bc38d0b8a27f41308a60806b22fc03a402d82ca024c032402785723022004c5c7001200dc01a802d00860da4266802705ae01a46128c17183e47543d290a70092131c60d851f20223082024c657184200342929010808700d42e08037005a002461082e9005e2f84006816301761e9c3b28037099a00d40218b2f164609fc4fa4043806a058c08c86330175002601a895b06ee002c03491d50f621c943d290a7006a00dc01684cd04e617044968c6f22660dec1bc82970a5a14ac06d8008806f00dc0b1403f8f621c941304037805e022401b81f1006a171c05d87a70dfe2c848eb8bd6806f00b401a811906d200dc0179455007e027c2e38b2118ca01cc5eb403f806a00dc01780bb0f5e1dec3d387510b8e010c00692bb022600fa021c035005a00dc08c802f06d214242e080bb0f4e1c4437f805917c20e346108093192100fe597808501f22c3a01bc2d7005900d60168003006e028c0b180bb0f4e1c4437f80350b8200fc2d6811317d500fe01683eb006f00b4a2a913b0006028c17e812902c601640e685c1166e1fcc7b2402da27615c401686ff02c602ec2e4802f07161704537802b152100b63d380ac80130a8c081400180aa00fc0048d1118160b940008cd5040e18bc3a18671057e1ef43e186ff0e2204e48eb835714a207c412e82750d5e2b8a000cc0b001200341bb802d0002294407d89c6800300b4688800129b500b66058009001a132c4c78cb28013302c0048a51018a00fa004ca47005a002462986571a220094000402d9a22) (ReplayFast.packedGroup 5 0xa6011812900c23d9200ec029000e008c02780190b8201448a2801c8067008c28a803c805300dc011804f000e02bc013800b00b20134a0e80288027016466b400d80b2004c003803302264514014800d00b200a417194cd0016333a019c02300b200d4003801305c6013c0068c9f1fda1c2438586ff0e4250548858ac328aa00ca01ac0230026000c00380590072451401a403999ae00340144035809e003465a4031804600640018bc100862e7c02c8ba903ee002c5da401380460064001801f1782001c5cf8013015e1ef4944400d80260c82003c003000e006402c800b010a011c3458023010a00640068afd15ea0c6c2e485cf00ba2972003c0090082000c2e48048800b0014003402da1fe1bf48538013277d00ae0118b9f001a3262012c1bb0072152a00ec0590051004e2e780270bc90006000800b0095000600580010a2a000c0048c8280030004009801d00560b7c02f4013804a0004016801d006201640a3805500b617b4009809d1eaa06340c282430882100c09185aa805b000400e8062804b000c641401f800200742b880090edd006e0058017804600ca000c01900060002003c00700bd0006000800b004600d4012802f0036005c014804f003e1e8ca4f8064803f0214029804d0aba007a00bc01b005e002c0118017010a00cc00a82e3275245140339441146a171c2e483b518d234ac5634017806a006c0178025002e008c0dd800d242a146c01d8c9916624ea4016403b805e0034088868a8037008c01a800b005e006c5cf8043176a2ea40fb8afc8037008c01a800b003600a401f804f063617242e7805d0089006e01a800b005e006c04280b115ed006e01a80230016006c0198ba71fc201aa00dc027003617249f38a7c803707dc00d4035806a002c017805900760214023cb47160211cc586403b806a002c011805900762ebc64f8111199d00ee011803b17463f845bd403b8046002c01a9145006611cc5f64035806a00a4000c057000100d601d8025005e00d402380370aba007c034c023009d00f6050803d07d1019e5da8ef1198d00ae8ac802a80cb44ec0774063a2760c52000d1210001018689d834e80bf1d84000405d81a2000202dd4b10001016626a800080af18ec00040558c720002029d13b188d014689d8b88805344ec014404fa276027a026d13b1889012e89d81cc809344ec58b4047a2762c7a022d13b14ed010e89d8b84808344ec530403fa2762e0a01dd13b171500de89d8c54806b44ec62d40318ca60002008c575002100b600085c90b82171c3398ac118c600140108a2e805744ec0e840278ce60002012d3170001008e26d80008037)) (q (ReplayFast.packedGroup 3 0x19a007c003003a002c02c8017016200ea006c00b001a003c02c80e100360084017800319f2001c00a801e8043000c28f802f000e009400e401b80d202c400b400f801a00bc0038039001e009c02c80e108de12443ab870521fe00645e2400f8036003c0b3859100421a3200dc0031a15003e001801900460164005802f000e006c0078113015e06ec03386bd02a6007c0f78bb8803f00b400f401b8006002600c80590036002401580348013002401e4023800600bc00e400d805e003200ac0230029009e01180de8043009c010403f804e3e7201ec023286900ee0118c988073008c65b4037804632ea01ac0231969) (q (ReplayFast.packedGroup 2 0x2b3200ac003005e001c007800d0016000400b8113002217042e48c7b005200cc56d40138036005400980191791006e00780590d01005601780070026451401b40138b82003e01780030016001c00e800f19fe00d400992f1037600fa007c003003a001c0078113002a044401840158006001c00580590032) (ReplayFast.packedGroup 1 0x30012000c00a802f003a004c003800f001a002c02c8001004206ec08985c9002217040988029000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29896 : (runProg 6 (evenMask 217) (s29896,get4 s29896 0) p29896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h31 h46 h54 h64 h76 h79 h84 h93 h100 h104 h108 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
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
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s29896 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4098,Z7415,(R u1 Z3 1)⟩,⟨(R u84 Z894 84),(R Z4951 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1817,(R Z5567 u93 93),Z1817,Z1817⟩,⟨(R u121 Z2952 121),(R Z6542 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4294,(R Z7753 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,Z5216,Z1088,Z1088⟩,⟨(R u121 Z2121 121),Z5738,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3318,(R Z6784 u31 31),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z428 65),Z4438,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5326 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2347,Z5845,Z2347,Z2347⟩,⟨Z3566,Z6939,Z3566,Z3566⟩⟩,⟨⟨Z679,Z4622,Z679,Z679⟩,⟨Z1635,Z5435,Z1635,Z1635⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6194 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3776,(R Z7138 u31 31),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4195,Z7465,(R u65 Z26 65)⟩,⟨Z932,(R Z4990 u127 127),Z932,Z932⟩,⟨(R Z1922 u117 117),(R Z5604 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6596 u31 31) u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z293,Z4330,Z293,Z293⟩,⟨(R u7 Z1135 7),Z5242,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2180,Z5761,Z2180,Z2180⟩,⟨Z3372,(R Z6830 u31 31),Z3372,Z3372⟩⟩,⟨⟨Z485,Z4518,Z485,Z485⟩,⟨(R (R Z1364 u28 28) u31 31),Z5363,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2409,Z5964,Z2409,Z2409⟩,⟨Z3616,(R (R Z6996 u28 28) u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z707 7),Z4654,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),(R Z5469 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2658,Z6272,Z2658,Z2658⟩,⟨Z3840,Z7202,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4235,(R Z7591 u28 28),(R u1 Z42 1)⟩,⟨(R u84 Z999 84),Z5034,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5628 u117 117),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z3059 121),Z6728,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4370 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1184,(R Z5273 u117 117),Z1184,Z1184⟩,⟨(R u108 Z2223 108),(R Z5792 u117 117),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3439,Z6882,Z3439,Z3439⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4558,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1421,Z5384,Z1421,Z1421⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6010 u104 104),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3665,Z7053,Z3665,Z3665⟩⟩,⟨⟨Z798,(R Z4690 u127 127),Z798,Z798⟩,⟨(R Z1736 u36 36),(R Z5498 u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6330 u104 104),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨Z3885,(R Z7256 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4264,(R (R Z7643 u28 28) u31 31),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1038,Z5195,Z1038,Z1038⟩,⟨(R u71 Z2022 71),Z5711,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3202 126),(R Z6754 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4403 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,(R Z5299 u117 117),Z1235,Z1235⟩,⟨Z2295,(R Z5816 u127 127),Z2295,Z2295⟩,⟨Z3491,Z6900,Z3491,Z3491⟩⟩,⟨⟨Z632,Z4590,Z632,Z632⟩,⟨(R u126 Z1541 126),Z5406,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2522 57),Z6110,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3724,(R Z7077 u104 104),Z3724,Z3724⟩⟩,⟨⟨(R u1 Z828 1),(R Z4731 u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1757,(R (R Z5538 u93 93) u117 117),Z1757,Z1757⟩,⟨(R (R Z2877 u117 117) u127 127),Z6426,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4066 u93 93),Z7308,(R Z4066 u93 93),(R Z4066 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4103,(R Z7421 u116 116),(R u1 Z7 1)⟩,⟨(R u84 Z901 84),Z4958,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z5573 u93 93) u117 117),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u121 Z2956 121),(R (R Z6550 u28 28) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z262,Z4305,(R (R Z7766 u28 28) u116 116),Z262⟩,⟨Z1103,(R Z5224 u93 93),Z1103,Z1103⟩,⟨(R u121 Z2128 121),(R Z5743 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3326,(R Z6791 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z440,Z4446,Z440,Z440⟩,⟨Z1328,(R Z5334 u93 93),Z1328,Z1328⟩,⟨(R u126 Z2384 126),(R Z5852 u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3574,Z6952,Z3574,Z3574⟩⟩,⟨⟨Z687,Z4628,Z687,Z687⟩,⟨Z1642,(R Z5439 u117 117),Z1642,Z1642⟩,⟨Z2617,Z6212,Z2617,Z2617⟩,⟨Z3800,(R Z7170 u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4203,(R Z7491 u28 28),(R u65 Z30 65)⟩,⟨(R Z941 u20 20),(R Z5011 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1928,Z5612,Z1928,Z1928⟩,⟨(R u57 Z3021 57),Z6650,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z297,Z4340,Z297,Z297⟩,⟨(R u7 Z1148 7),Z5260,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2204,(R Z5770 u117 117),Z2204,Z2204⟩,⟨Z3380,(R Z6845 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z489 u76 76),Z4531,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1373,Z5367,Z1373,Z1373⟩,⟨Z2417,Z5978,Z2417,Z2417⟩,⟨Z3632,Z7019,Z3632,Z3632⟩⟩,⟨⟨(R u7 Z720 7),(R Z4660 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),Z5475,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2662 u116 116),Z6294,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3860,(R Z7218 u31 31),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4247,(R Z7596 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z1007 84),Z5040,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1986 7),(R Z5634 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6736,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4382 u93 93),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5279,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2241,Z5797,Z2241,Z2241⟩,⟨Z3446,Z6887,Z3446,Z3446⟩⟩,⟨⟨(R u12 Z547 12),Z4564,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1427,Z5390,Z1427,Z1427⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6026,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3691,Z7057,Z3691,Z3691⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z4702,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u100 Z1741 100),(R (R Z5505 u117 117) u127 127),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6350,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨Z3939,Z7275,Z3939,Z3939⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4276,(R Z7659 u31 31),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1070 u93 93),Z5200,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R Z2055 u36 36) u56 56),Z5718,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u126 Z3209 126),Z6758,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4414 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1245 57),Z5305,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5822 u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3503,Z6910,Z3503,Z3503⟩⟩,⟨⟨(R Z650 u93 93),Z4596,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u126 Z1546 126),(R Z5413 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2542 121),(R Z6134 u31 31),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3739,(R Z7097 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z847 65),Z4926,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1779,(R Z5544 u93 93),Z1779,Z1779⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),Z6446,(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩,⟨Z4072,Z7325,Z4072,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4115,(R Z7450 u28 28),(R u1 Z18 1)⟩,⟨(R u84 Z905 84),(R Z4971 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1893,(R (R Z5580 u93 93) u127 127),Z1893,Z1893⟩,⟨(R u121 Z2960 121),(R (R Z6564 u28 28) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z269,(R Z4310 u127 127),(R (R Z7794 u31 31) u116 116),Z269⟩,⟨Z1119,(R (R Z5231 u93 93) u117 117),Z1119,Z1119⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5749 u117 117) u127 127),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3339,Z6811,Z3339,Z3339⟩⟩,⟨⟨(R u12 Z455 12),(R Z4455 u117 117),(R u12 Z455 12),(R u12 Z455 12)⟩,⟨Z1338,Z5343,Z1338,Z1338⟩,⟨(R u126 Z2391 126),(R Z5862 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3591,Z6968,Z3591,Z3591⟩⟩,⟨⟨Z692,Z4643,Z692,Z692⟩,⟨Z1651,Z5458,Z1651,Z1651⟩,⟨Z2629,Z6240,Z2629,Z2629⟩,⟨Z3818,Z7189,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4211,(R Z7568 u28 28),(R u65 Z34 65)⟩,⟨(R u84 Z947 84),Z5019,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u54 Z1940 54),Z5617,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u57 Z3031 57),(R (R Z6682 u104 104) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4347,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R Z5264 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2212 u44 44),(R Z5775 u117 117),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3386,(R Z6853 u31 31),Z3386,Z3386⟩⟩,⟨⟨Z493,Z4546,Z493,Z493⟩,⟨Z1384,Z5373,Z1384,Z1384⟩,⟨Z2425,(R Z5990 u28 28),Z2425,Z2425⟩,⟨Z3642,Z7040,Z3642,Z3642⟩⟩,⟨⟨(R u12 Z770 12),(R Z4670 u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u65 Z1704 65),Z5481,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2668,Z6308,Z2668,Z2668⟩,⟨Z3864,Z7224,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4254,Z7612,(R u65 Z67 65)⟩,⟨(R u84 Z1017 84),Z5045,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1993 7),(R Z5639 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u108 Z3107 108),(R Z6743 u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4388 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1217 120),Z5285,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5802,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3452,(R Z6891 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),Z4571,(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R u84 Z1435 84),(R Z5396 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 Z2486 108),Z6042,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3708,Z7068,Z3708,Z3708⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z4707 u127 127),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u100 Z1749 100),(R Z5516 u93 93),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2836,(R Z6394 u116 116),Z2836,Z2836⟩,⟨Z4054,Z7293,Z4054,Z4054⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4283,(R (R Z7735 u28 28) u31 31),(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5206,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u57 Z2089 57),(R Z5724 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z6763,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4419 u93 93) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1254 57),(R Z5312 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2332,(R Z5831 u127 127),Z2332,Z2332⟩,⟨Z3525,Z6920,Z3525,Z3525⟩⟩,⟨⟨Z654,(R Z4607 u117 117),Z654,Z654⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5422 u93 93),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2560,Z6170,Z2560,Z2560⟩,⟨Z3754,(R Z7105 u116 116),Z3754,Z3754⟩⟩,⟨⟨Z864,(R Z4933 u117 117),Z864,Z864⟩,⟨(R Z1790 u36 36),(R Z5553 u93 93),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u57 Z2940 57),(R Z6476 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4086,(R (R Z7360 u28 28) u116 116),Z4086,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4120 u127 127),(R Z7454 u31 31),(R u65 Z22 65)⟩,⟨Z909,Z4983,Z909,Z909⟩,⟨Z1902,Z5600,Z1902,Z1902⟩,⟨(R u121 Z2964 121),(R Z6580 u31 31),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z289,Z4318,(R Z7830 u116 116),Z289⟩,⟨(R Z1127 u118 118),Z5238,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u108 Z2164 108),Z5755,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3353,Z6821,Z3353,Z3353⟩⟩,⟨⟨Z473,Z4464,Z473,Z473⟩,⟨Z1355,Z5347,Z1355,Z1355⟩,⟨Z2402,(R (R Z5871 u117 117) u127 127),Z2402,Z2402⟩,⟨Z3596,(R (R Z6992 u28 28) u31 31),Z3596,Z3596⟩⟩,⟨⟨Z701,Z4649,Z701,Z701⟩,⟨Z1658,Z5464,Z1658,Z1658⟩,⟨Z2652,(R Z6256 u28 28),Z2652,Z2652⟩,⟨Z3825,Z7195,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4221,(R Z7578 u28 28),(R u1 Z38 1)⟩,⟨Z961,Z5024,Z961,Z961⟩,⟨(R (R Z1971 u104 104) u118 118),Z5623,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z3046 121),Z6714,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4362,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),Z5269,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2219 108),(R Z5784 u117 117),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3427,(R Z6864 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u12 Z500 12),(R Z4551 u127 127),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1390,Z5380,Z1390,Z1390⟩,⟨Z2438,Z6002,Z2438,Z2438⟩,⟨Z3649,Z7046,Z3649,Z3649⟩⟩,⟨⟨(R u12 Z775 12),Z4685,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1729,(R Z5493 u127 127),Z1729,Z1729⟩,⟨(R u54 Z2723 54),(R Z6316 u31 31),(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z3880,(R (R Z7248 u28 28) u31 31),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4259 u93 93),(R Z7621 u116 116),(R u65 Z71 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5052 u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u71 Z2016 71),Z5645,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3195 126),Z6749,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4394 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u120 Z1224 120),Z5292,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 Z2280 108),(R Z5807 u117 117),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3458,Z6895,Z3458,Z3458⟩⟩,⟨⟨Z599,Z4583,Z599,Z599⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5401,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R Z2504 u104 104),Z6080,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3716,(R Z7072 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4718 u117 117) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u100 Z1753 100),(R Z5534 u93 93),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2848 u56 56),(R Z6410 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z4059,(R Z7298 u31 31),Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4287,(R Z7742 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u54 Z1080 54),Z5211,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u121 Z2112 121),(R Z5731 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6772,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4431,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),Z5319,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2342,Z5838,Z2342,Z2342⟩,⟨Z3550,Z6926,Z3550,Z3550⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4618 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R Z5427 u93 93) u117 117),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u54 Z2579 54),Z6182,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3760,(R Z7130 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R Z887 u20 20),Z4945,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1797 100),(R (R Z5562 u93 93) u117 117),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6500 u31 31),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4092,(R Z7406 u104 104),Z4092,Z4092⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4099,Z7416,(R u1 Z4 1)⟩,⟨Z895,Z4953,Z895,Z895⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z5568 u93 93) u117 117),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u121 Z2953 121),(R Z6544 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4295,(R (R Z7754 u28 28) u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u54 Z1089 54),Z5217,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u121 Z2123 121),(R Z5739 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3319,Z6786,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z430 65),Z4439,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5327 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2377 126),(R Z5846 u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3569,Z6940,Z3569,Z3569⟩⟩,⟨⟨Z680,Z4623,Z680,Z680⟩,⟨Z1637,Z5436,Z1637,Z1637⟩,⟨(R Z2611 u118 118),(R Z6196 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3789,Z7155,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4196,(R Z7469 u104 104),(R u65 Z27 65)⟩,⟨Z935,Z5006,Z935,Z935⟩,⟨(R Z1923 u117 117),Z5606,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3018,Z6632,Z3018,Z3018⟩⟩,⟨⟨Z294,Z4331,Z294,Z294⟩,⟨(R u7 Z1139 7),(R Z5243 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2187,Z5762,Z2187,Z2187⟩,⟨Z3373,(R (R Z6839 u28 28) u31 31),Z3373,Z3373⟩⟩,⟨⟨Z486,Z4520,Z486,Z486⟩,⟨(R Z1365 u28 28),Z5364,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2411,Z5968,Z2411,Z2411⟩,⟨Z3618,(R (R Z6999 u28 28) u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z710 7),Z4655,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1689 65),(R Z5472 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2659,(R Z6276 u104 104),Z2659,Z2659⟩,⟨Z3854,Z7208,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4236,(R (R Z7592 u28 28) u104 104),(R u1 Z43 1)⟩,⟨(R u84 Z1001 84),(R Z5035 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1977,Z5630,Z1977,Z1977⟩,⟨(R u121 Z3060 121),Z6733,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4371 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1196,(R Z5276 u127 127),Z1196,Z1196⟩,⟨(R u108 Z2224 108),Z5794,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3441,Z6884,Z3441,Z3441⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4559,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u84 Z1422 84),Z5385,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6020,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3670,Z7054,Z3670,Z3670⟩⟩,⟨⟨Z799,(R Z4691 u127 127),Z799,Z799⟩,⟨(R Z1738 u36 36),(R Z5499 u117 117),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6332 u104 104),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨Z3886,(R Z7258 u31 31),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4272,(R (R Z7650 u28 28) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1041,Z5197,Z1041,Z1041⟩,⟨(R u71 Z2023 71),(R Z5713 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3203 126),(R Z6755 u31 31),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4404 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1239 57),Z5301,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2310,Z5817,Z2310,Z2310⟩,⟨Z3498,Z6901,Z3498,Z3498⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4591,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u126 Z1542 126),(R Z5407 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2524 57),Z6112,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3733,Z7079,Z3733,Z3733⟩⟩,⟨⟨(R u65 Z840 65),(R Z4732 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1758,(R Z5540 u93 93),Z1758,Z1758⟩,⟨(R u120 Z2913 120),Z6428,(R u120 Z2913 120),(R u120 Z2913 120)⟩,⟨(R Z4067 u93 93),Z7309,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4107 u117 117),(R Z7442 u116 116),(R u1 Z13 1)⟩,⟨(R u84 Z902 84),Z4959,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z5575 u93 93),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u121 Z2957 121),(R (R Z6552 u28 28) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z265,Z4306,(R (R Z7768 u28 28) u116 116),Z265⟩,⟨Z1105,(R Z5227 u93 93),Z1105,Z1105⟩,⟨Z2136,Z5745,Z2136,Z2136⟩,⟨Z3327,(R Z6797 u31 31),Z3327,Z3327⟩⟩,⟨⟨(R u12 Z444 12),Z4447,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1331,(R Z5338 u93 93),Z1331,Z1331⟩,⟨(R u126 Z2386 126),(R Z5856 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3575,(R Z6961 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z689,Z4631,Z689,Z689⟩,⟨Z1644,(R Z5442 u127 127),Z1644,Z1644⟩,⟨Z2619,Z6224,Z2619,Z2619⟩,⟨Z3805,Z7176,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4204,(R Z7492 u31 31),(R u65 Z31 65)⟩,⟨(R Z942 u20 20),Z5013,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1931,(R Z5613 u117 117),Z1931,Z1931⟩,⟨(R u57 Z3022 57),Z6652,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z298,Z4342,Z298,Z298⟩,⟨(R u71 Z1158 71),Z5261,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2207,Z5772,Z2207,Z2207⟩,⟨Z3382,(R Z6847 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z490 u76 76),Z4535,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1374,(R Z5369 u117 117),Z1374,Z1374⟩,⟨Z2418,Z5980,Z2418,Z2418⟩,⟨Z3633,(R Z7025 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z723 7),Z4666,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),Z5476,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2663 u116 116),Z6298,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3861,Z7219,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4248,(R Z7598 u31 31),(R u65 Z64 65)⟩,⟨(R u84 Z1008 84),(R Z5041 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1987 7),Z5636,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6738 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z334,(R Z4383 u93 93),Z334,Z334⟩,⟨(R (R Z1208 u20 20) u56 56),Z5280,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u108 Z2269 108),(R Z5798 u117 117),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3447,Z6888,Z3447,Z3447⟩⟩,⟨⟨(R u12 Z548 12),Z4566,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u84 Z1429 84),Z5391,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6030,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3692,(R Z7059 u31 31),Z3692,Z3692⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z4703,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1743,(R Z5512 u93 93),Z1743,Z1743⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6362 u28 28),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨Z3947,(R Z7276 u116 116),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4278,Z7672,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1072 u117 117),Z5201,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z2056 u36 36) u56 56),Z5719,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6759 u104 104),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4415 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1248 57),(R Z5306 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5824 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3505,(R Z6915 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4598,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R Z1547 u93 93),(R (R Z5414 u117 117) u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u121 Z2547 121),(R Z6136 u31 31),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3741,(R Z7098 u31 31),Z3741,Z3741⟩⟩,⟨⟨(R u65 Z849 65),Z4927,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1782,(R (R Z5547 u93 93) u117 117),Z1782,Z1782⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z6460 u31 31),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩,⟨Z4080,Z7329,Z4080,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4116,(R (R Z7451 u28 28) u116 116),(R u65 Z19 65)⟩,⟨(R u84 Z906 84),(R Z4972 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1894,(R (R Z5582 u93 93) u117 117),Z1894,Z1894⟩,⟨(R u121 Z2961 121),(R Z6566 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z270,(R Z4311 u127 127),(R Z7795 u31 31),Z270⟩,⟨(R Z1124 u118 118),(R Z5233 u93 93),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5752 u127 127),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3341,(R Z6813 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u12 Z456 12),(R Z4456 u117 117),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1339,Z5344,Z1339,Z1339⟩,⟨(R u126 Z2393 126),(R Z5864 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3593,(R Z6973 u31 31),Z3593,Z3593⟩⟩,⟨⟨Z693,Z4644,Z693,Z693⟩,⟨Z1652,(R Z5460 u117 117),Z1652,Z1652⟩,⟨Z2632,Z6244,Z2632,Z2632⟩,⟨Z3821,Z7190,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z35,Z4212,(R Z7569 u31 31),Z35⟩,⟨(R u84 Z948 84),Z5021,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1955,Z5619,Z1955,Z1955⟩,⟨(R u57 Z3032 57),(R Z6686 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4350,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),Z5266,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2213 u44 44),Z5777,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3388,(R Z6855 u31 31),Z3388,Z3388⟩⟩,⟨⟨(R u12 Z496 12),Z4547,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1386,Z5375,Z1386,Z1386⟩,⟨Z2426,(R Z5992 u28 28),Z2426,Z2426⟩,⟨Z3644,Z7042,Z3644,Z3644⟩⟩,⟨⟨(R u12 Z771 12),(R Z4671 u127 127),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1706,Z5482,Z1706,Z1706⟩,⟨(R (R (R Z2689 u20 20) u36 36) u56 56),(R Z6310 u28 28),(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R (R Z2689 u20 20) u36 36) u56 56)⟩,⟨Z3866,Z7232,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4255,(R Z7613 u104 104),(R u65 Z68 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5046 u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1995 7),Z5641,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u108 Z3116 108),Z6745,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4390 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1219 84),(R Z5288 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2274 108),(R Z5803 u117 117),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3454,(R Z6892 u31 31),Z3454,Z3454⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),(R Z4575 u117 117),(R (R (R u12 Z570 12) u28 28) u44 44),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨(R u84 Z1438 84),Z5397,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 Z2487 108),Z6056,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3710,Z7069,Z3710,Z3710⟩⟩,⟨⟨Z811,(R Z4714 u117 117),Z811,Z811⟩,⟨(R u100 Z1750 100),(R (R Z5517 u93 93) u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2839,Z6398,Z2839,Z2839⟩,⟨Z4055,Z7295,Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4284,(R (R (R Z7736 u28 28) u31 31) u104 104),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1076,(R Z5207 u127 127),Z1076,Z1076⟩,⟨(R u57 Z2091 57),Z5726,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6766,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4420 u93 93) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),Z5314,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2334,(R Z5833 u117 117),Z2334,Z2334⟩,⟨Z3545,(R Z6922 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z657,(R Z4608 u117 117),Z657,Z657⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5423 u93 93),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u54 Z2572 54),Z6174,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3756,(R Z7109 u31 31),Z3756,Z3756⟩⟩,⟨⟨Z873,Z4937,Z873,Z873⟩,⟨Z1791,(R (R Z5555 u93 93) u117 117),Z1791,Z1791⟩,⟨(R u57 Z2941 57),Z6484,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4088,(R Z7363 u31 31),Z4088,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4191,(R Z7458 u31 31),(R u65 Z23 65)⟩,⟨Z910,Z4985,Z910,Z910⟩,⟨Z1919,Z5601,Z1919,Z1919⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6584 u31 31) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z290,Z4319,(R Z7842 u116 116),Z290⟩,⟨(R Z1128 u118 118),Z5239,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u108 Z2166 108),Z5756,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3355,Z6822,Z3355,Z3355⟩⟩,⟨⟨Z476,(R Z4466 u127 127),Z476,Z476⟩,⟨Z1361,(R Z5348 u117 117),Z1361,Z1361⟩,⟨Z2404,Z5954,Z2404,Z2404⟩,⟨Z3613,(R Z6993 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z702,Z4650,Z702,Z702⟩,⟨Z1659,Z5465,Z1659,Z1659⟩,⟨Z2655,(R Z6260 u31 31),Z2655,Z2655⟩,⟨Z3830,(R Z7197 u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4224,(R (R Z7588 u28 28) u31 31),(R u1 Z39 1)⟩,⟨Z969,(R Z5025 u117 117),Z969,Z969⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5624 u127 127),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z3047 121),Z6716,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4364,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),Z5270,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2220 108),(R (R Z5785 u117 117) u127 127),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3428,Z6866,Z3428,Z3428⟩⟩,⟨⟨(R u12 Z503 12),(R Z4552 u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1391,(R Z5381 u127 127),Z1391,Z1391⟩,⟨(R Z2449 u79 79),Z6004,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3651,(R Z7048 u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u12 Z777 12),Z4686,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1730,Z5494,Z1730,Z1730⟩,⟨(R u54 Z2729 54),Z6318,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z3881,(R Z7250 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z88,(R Z4260 u93 93),Z7622,Z88⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5053 u117 117) u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u71 Z2018 71),(R Z5646 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3198 126),Z6751,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4396 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5294 u117 117),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z5810 u127 127),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3472,(R Z6896 u104 104),Z3472,Z3472⟩⟩,⟨⟨Z609,Z4584,Z609,Z609⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5402 u127 127),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2507,(R Z6094 u116 116),Z2507,Z2507⟩,⟨Z3718,(R Z7073 u31 31),Z3718,Z3718⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4719 u117 117) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1754 100),(R Z5535 u93 93),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2850 u56 56),(R Z6412 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z4060,Z7300,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4288,(R (R Z7743 u28 28) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,Z5212,Z1082,Z1082⟩,⟨(R u121 Z2115 121),Z5732,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6776,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4432,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),Z5320,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2344,(R Z5839 u117 117),Z2344,Z2344⟩,⟨Z3551,Z6934,Z3551,Z3551⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4619 u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R Z5430 u93 93) u127 127),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R Z2584 u58 58),Z6186,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3762,(R (R Z7132 u28 28) u104 104),Z3762,Z3762⟩⟩,⟨⟨(R Z888 u20 20),Z4946,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u100 Z1799 100),(R Z5564 u93 93),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u121 Z2949 121),(R Z6516 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4094,(R Z7409 u116 116),Z4094,Z4094⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4100,(R Z7418 u104 104),(R u1 Z5 1)⟩,⟨Z897,Z4955,Z897,Z897⟩,⟨(R u100 Z1848 100),(R Z5570 u93 93),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2954 121),(R Z6546 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4298 u117 117),(R (R Z7757 u28 28) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u54 Z1092 54),(R Z5218 u117 117),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u121 Z2125 121),Z5741,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3321,(R Z6788 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z431 65),Z4442,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5332 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2380 126),(R Z5848 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3570,(R Z6941 u104 104),Z3570,Z3570⟩⟩,⟨⟨Z681,Z4624,Z681,Z681⟩,⟨Z1638,Z5437,Z1638,Z1638⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6200 u31 31),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3795,(R Z7156 u116 116),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4199 u93 93),(R Z7474 u104 104),(R u65 Z28 65)⟩,⟨(R Z938 u20 20),(R Z5008 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1924,(R Z5607 u127 127),Z1924,Z1924⟩,⟨(R u57 Z3019 57),(R Z6634 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z295,Z4334,Z295,Z295⟩,⟨(R u7 Z1141 7),Z5258,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2189,(R Z5767 u127 127),Z2189,Z2189⟩,⟨Z3375,(R Z6841 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z487 u76 76),Z4523,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5365,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2413,Z5970,Z2413,Z2413⟩,⟨Z3619,(R Z7003 u31 31),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z714 7),(R Z4658 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),Z5473,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2660 u116 116),(R Z6288 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3858,(R Z7213 u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4240 u117 117),(R Z7594 u28 28),(R u1 Z45 1)⟩,⟨(R u84 Z1002 84),Z5036,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1981 7),Z5632,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3069 u127 127),Z6734,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4372 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1203 u20 20),Z5277,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2226,(R Z5795 u127 127),Z2226,Z2226⟩,⟨Z3443,Z6885,Z3443,Z3443⟩⟩,⟨⟨(R Z543 u76 76),Z4560,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1424,(R Z5386 u117 117),Z1424,Z1424⟩,⟨Z2454,(R Z6022 u116 116),Z2454,Z2454⟩,⟨Z3689,Z7055,Z3689,Z3689⟩⟩,⟨⟨Z800,(R Z4695 u117 117),Z800,Z800⟩,⟨(R u100 Z1739 100),(R Z5502 u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6340,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨Z3899,(R Z7262 u31 31),Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4274,(R Z7653 u31 31),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,Z5198,Z1044,Z1044⟩,⟨(R Z2052 u36 36),(R Z5716 u127 127),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z3205 126),Z6756,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4407 u93 93) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),(R Z5302 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5818,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3500,Z6902,Z3500,Z3500⟩⟩,⟨⟨(R Z647 u79 79),Z4594,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u126 Z1544 126),Z5410,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2535 121),(R Z6130 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3735,(R Z7080 u116 116),Z3735,Z3735⟩⟩,⟨⟨(R u65 Z843 65),Z4921,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,(R Z5542 u93 93),Z1763,Z1763⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R Z6430 u104 104),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩,⟨(R Z4068 u93 93),(R Z7322 u28 28),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4108 u117 117),(R (R Z7444 u28 28) u31 31),(R u1 Z14 1)⟩,⟨(R u84 Z903 84),Z4960,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1871,(R (R Z5576 u93 93) u127 127),Z1871,Z1871⟩,⟨(R u121 Z2958 121),(R Z6560 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z267,Z4307,(R Z7779 u31 31),Z267⟩,⟨Z1108,(R Z5228 u93 93),Z1108,Z1108⟩,⟨Z2145,(R Z5746 u127 127),Z2145,Z2145⟩,⟨Z3333,(R Z6808 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u12 Z452 12),Z4451,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1336,(R (R Z5339 u93 93) u127 127),Z1336,Z1336⟩,⟨(R u126 Z2388 126),(R Z5858 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3579,(R Z6962 u31 31),Z3579,Z3579⟩⟩,⟨⟨Z690,(R Z4635 u117 117),Z690,Z690⟩,⟨Z1646,Z5454,Z1646,Z1646⟩,⟨Z2620,(R Z6226 u116 116),Z2620,Z2620⟩,⟨Z3806,Z7181,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4209,(R Z7503 u31 31),(R u65 Z32 65)⟩,⟨Z943,Z5015,Z943,Z943⟩,⟨(R u54 Z1934 54),Z5615,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u57 Z3029 57),Z6664,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4343,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),Z5262,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2209,(R Z5773 u127 127),Z2209,Z2209⟩,⟨Z3384,(R Z6849 u31 31),Z3384,Z3384⟩⟩,⟨⟨Z491,(R Z4537 u117 117),Z491,Z491⟩,⟨Z1375,Z5371,Z1375,Z1375⟩,⟨Z2420,Z5984,Z2420,Z2420⟩,⟨Z3635,Z7038,Z3635,Z3635⟩⟩,⟨⟨Z758,Z4667,Z758,Z758⟩,⟨(R u65 Z1701 65),(R Z5477 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2664 u116 116),Z6302,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3862,Z7220,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4251 u127 127),(R Z7599 u31 31),(R u65 Z65 65)⟩,⟨(R u84 Z1010 84),Z5042,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1990 7),(R Z5637 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6739 u31 31),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4384 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1212 120),(R Z5281 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5800,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3449,Z6889,Z3449,Z3449⟩⟩,⟨⟨(R u12 Z551 12),Z4567,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u84 Z1431 84),(R Z5393 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6032,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3696,Z7061,Z3696,Z3696⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z4704,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1744,(R Z5514 u93 93),Z1744,Z1744⟩,⟨(R (R u54 Z2795 54) u56 56),(R Z6368 u31 31),(R (R u54 Z2795 54) u56 56),(R (R u54 Z2795 54) u56 56)⟩,⟨Z3966,Z7277,Z3966,Z3966⟩⟩⟩,⟨⟨⟨Z141,Z4279,(R Z7676 u116 116),Z141⟩,⟨(R (R Z1073 u93 93) u117 117),Z5202,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2083,Z5720,Z2083,Z2083⟩,⟨(R (R Z3232 u61 61) u64 64),Z6761,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4416 u93 93),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u57 Z1250 57),(R Z5308 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2321 u61 61),Z5826,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3506,Z6917,Z3506,Z3506⟩⟩,⟨⟨Z652,Z4602,Z652,Z652⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5417 u127 127),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u121 Z2548 121),(R Z6162 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3750,Z7100,Z3750,Z3750⟩⟩,⟨⟨(R u65 Z854 65),Z4928,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1787 u36 36),(R (R Z5550 u93 93) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),Z6468,(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩,⟨Z4082,Z7332,Z4082,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4118 u127 127),(R Z7452 u28 28),(R u65 Z20 65)⟩,⟨Z907,(R (R Z4975 u93 93) u117 117),Z907,Z907⟩,⟨Z1897,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1897,Z1897⟩,⟨(R u121 Z2962 121),(R Z6574 u31 31),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z271,(R Z4312 u127 127),(R Z7821 u116 116),Z271⟩,⟨(R Z1125 u118 118),Z5236,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5753,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3351,Z6815,Z3351,Z3351⟩⟩,⟨⟨Z459,Z4462,Z459,Z459⟩,⟨Z1340,Z5345,Z1340,Z1340⟩,⟨(R u126 Z2394 126),(R (R Z5865 u117 117) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3594,Z6976,Z3594,Z3594⟩⟩,⟨⟨Z699,(R Z4646 u127 127),Z699,Z699⟩,⟨Z1654,Z5462,Z1654,Z1654⟩,⟨Z2637,Z6248,Z2637,Z2637⟩,⟨Z3823,Z7191,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4216,Z7571,(R u1 Z36 1)⟩,⟨(R u84 Z950 84),Z5022,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1957,Z5620,Z1957,Z1957⟩,⟨(R u57 Z3033 57),(R Z6710 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4355 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),(R Z5267 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2214 u44 44),(R Z5778 u127 127),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3390,Z6856,Z3390,Z3390⟩⟩,⟨⟨(R u12 Z497 12),Z4548,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1388,Z5376,Z1388,Z1388⟩,⟨Z2428,(R Z5996 u31 31),Z2428,Z2428⟩,⟨Z3645,(R Z7043 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z772,Z4675,Z772,Z772⟩,⟨Z1712,Z5488,Z1712,Z1712⟩,⟨(R (R (R Z2691 u20 20) u36 36) u56 56),(R Z6312 u28 28),(R (R (R Z2691 u20 20) u36 36) u56 56),(R (R (R Z2691 u20 20) u36 36) u56 56)⟩,⟨Z3868,Z7235,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4256,Z7615,(R u65 Z69 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5049,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1996 7),(R Z5642 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3119 u116 116),(R Z6746 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4391 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5290,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5805,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3455,Z6893,Z3455,Z3455⟩⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),(R Z4576 u117 117),(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨(R Z1443 u76 76),Z5398,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u108 Z2493 108),Z6060,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3713,Z7070,Z3713,Z3713⟩⟩,⟨⟨(R u1 Z814 1),(R Z4715 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1751 100),(R (R Z5520 u93 93) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2842,Z6404,Z2842,Z2842⟩,⟨Z4056,Z7296,Z4056,Z4056⟩⟩⟩,⟨⟨⟨Z194,Z4285,(R (R Z7738 u28 28) u31 31),Z194⟩,⟨Z1077,(R Z5208 u93 93),Z1077,Z1077⟩,⟨(R u57 Z2095 57),(R Z5728 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3302 126),Z6767,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4426,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),Z5317,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2336,(R (R Z5834 u117 117) u127 127),Z2336,Z2336⟩,⟨Z3546,(R Z6923 u31 31),Z3546,Z3546⟩⟩,⟨⟨Z663,Z4614,Z663,Z663⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5424 u93 93),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u54 Z2573 54),Z6176,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3758,(R Z7119 u31 31),Z3758,Z3758⟩⟩,⟨⟨Z882,Z4941,Z882,Z882⟩,⟨(R u100 Z1793 100),(R Z5557 u93 93),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u57 Z2946 57),(R Z6486 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4089,Z7398,Z4089,Z4089⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4192,(R (R Z7459 u31 31) u116 116),(R u65 Z24 65)⟩,⟨Z915,(R Z4987 u117 117),Z915,Z915⟩,⟨(R Z1920 u117 117),Z5602,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6592 u31 31),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z291,Z4320,Z291,Z291⟩,⟨Z1129,Z5240,Z1129,Z1129⟩,⟨(R u108 Z2175 108),(R Z5757 u117 117),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3357,Z6823,Z3357,Z3357⟩⟩,⟨⟨Z483,(R Z4467 u127 127),Z483,Z483⟩,⟨(R (R Z1362 u28 28) u31 31),Z5350,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2406,Z5958,Z2406,Z2406⟩,⟨Z3614,(R Z6994 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z703,Z4651,Z703,Z703⟩,⟨(R u1 Z1663 1),Z5466,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2656,Z6264,Z2656,Z2656⟩,⟨Z3833,Z7199,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4226,(R Z7589 u28 28),(R u1 Z40 1)⟩,⟨(R u84 Z997 84),Z5029,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5625,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z3048 121),(R Z6722 u31 31),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4366 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),Z5271,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2221 108),Z5790,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3433,Z6868,Z3433,Z3433⟩⟩,⟨⟨Z519,Z4554,Z519,Z519⟩,⟨Z1392,Z5382,Z1392,Z1392⟩,⟨(R (R Z2450 u79 79) u127 127),Z6006,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3661,Z7050,Z3661,Z3661⟩⟩,⟨⟨Z778,Z4687,Z778,Z778⟩,⟨(R Z1734 u36 36),(R Z5495 u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2735,Z6326,Z2735,Z2735⟩,⟨Z3882,(R Z7254 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4262,(R Z7624 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,Z5193,Z1023,Z1023⟩,⟨(R u71 Z2019 71),(R Z5648 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3199 126),Z6752,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4399 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5297 u127 127),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z5812 u117 117),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3488,Z6898,Z3488,Z3488⟩⟩,⟨⟨Z621,(R Z4586 u127 127),Z621,Z621⟩,⟨(R (R Z1472 u30 30) u61 61),Z5403,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z6102,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3719,Z7075,Z3719,Z3719⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4720 u117 117) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1755,(R Z5536 u93 93),Z1755,Z1755⟩,⟨(R u120 Z2857 120),(R Z6416 u31 31),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z4062,Z7301,Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4289,(R Z7751 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u54 Z1083 54),Z5213,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u121 Z2117 121),(R Z5734 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3306 126),Z6780,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4434,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,Z5321,Z1288,Z1288⟩,⟨Z2345,Z5841,Z2345,Z2345⟩,⟨Z3563,(R Z6936 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4620 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5433,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨Z2596,Z6188,Z2596,Z2596⟩,⟨Z3763,(R Z7134 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u84 Z891 84),(R Z4948 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1805,(R (R Z5565 u93 93) u127 127),Z1805,Z1805⟩,⟨(R u121 Z2950 121),Z6524,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4095,(R Z7413 u28 28),Z4095,Z4095⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4102,Z7420,(R u1 Z6 1)⟩,⟨Z899,Z4956,Z899,Z899⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5571 u93 93) u127 127),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u121 Z2955 121),(R Z6548 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z247,(R Z4300 u117 117),(R (R (R Z7761 u28 28) u104 104) u116 116),Z247⟩,⟨(R u54 Z1095 54),(R Z5222 u93 93),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u121 Z2126 121),(R Z5742 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3322,Z6790,Z3322,Z3322⟩⟩,⟨⟨Z436,Z4443,Z436,Z436⟩,⟨Z1322,(R Z5333 u93 93),Z1322,Z1322⟩,⟨(R u126 Z2382 126),(R (R Z5849 u117 117) u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3572,(R Z6950 u31 31),Z3572,Z3572⟩⟩,⟨⟨Z683,Z4627,Z683,Z683⟩,⟨Z1640,Z5438,Z1640,Z1640⟩,⟨Z2613,Z6206,Z2613,Z2613⟩,⟨Z3799,(R Z7161 u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4200 u93 93),(R Z7486 u116 116),(R u65 Z29 65)⟩,⟨(R Z940 u20 20),Z5010,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1925,Z5611,Z1925,Z1925⟩,⟨(R u57 Z3020 57),Z6644,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z296,Z4336,Z296,Z296⟩,⟨(R u7 Z1145 7),Z5259,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2200,Z5768,Z2200,Z2200⟩,⟨Z3376,(R Z6842 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z488 u76 76),Z4524,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1372,Z5366,Z1372,Z1372⟩,⟨Z2415,Z5972,Z2415,Z2415⟩,⟨Z3620,(R Z7006 u31 31),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z716 7),(R Z4659 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),Z5474,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2661 u116 116),Z6292,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3859,(R Z7217 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4246,(R (R Z7595 u28 28) u116 116),(R u65 Z62 65)⟩,⟨(R u84 Z1004 84),(R Z5038 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1984 7),Z5633,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,Z6735,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z332 71),(R Z4379 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5278,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2233,Z5796,Z2233,Z2233⟩,⟨Z3445,Z6886,Z3445,Z3445⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4562,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u84 Z1425 84),(R Z5389 u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2463,(R Z6024 u116 116),Z2463,Z2463⟩,⟨Z3690,Z7056,Z3690,Z3690⟩⟩,⟨⟨Z804,(R Z4696 u117 117),Z804,Z804⟩,⟨(R u100 Z1740 100),(R Z5504 u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6342 u116 116),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z3935,(R Z7273 u104 104),Z3935,Z3935⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4275,(R Z7654 u31 31),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,Z5199,Z1046,Z1046⟩,⟨(R (R Z2053 u36 36) u56 56),Z5717,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u126 Z3206 126),Z6757,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4408 u93 93) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1244 57),(R Z5303 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5821,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3501,Z6903,Z3501,Z3501⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z4595,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R u126 Z1545 126),(R Z5411 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2541 121),(R Z6132 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3737,(R Z7093 u116 116),Z3737,Z3737⟩⟩,⟨⟨(R u65 Z845 65),Z4924,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,(R Z5543 u93 93),Z1765,Z1765⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6442 u116 116),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,⟨Z4070,(R Z7323 u31 31),Z4070,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4114,(R Z7446 u28 28),(R u1 Z17 1)⟩,⟨(R u84 Z904 84),(R Z4962 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1879,(R Z5579 u93 93),Z1879,Z1879⟩,⟨(R u121 Z2959 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z268,Z4308,(R (R Z7780 u31 31) u116 116),Z268⟩,⟨Z1114,(R Z5229 u93 93),Z1114,Z1114⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5748 u117 117),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3337,(R Z6809 u31 31),Z3337,Z3337⟩⟩,⟨⟨(R u12 Z453 12),Z4452,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1337,Z5341,Z1337,Z1337⟩,⟨(R u126 Z2390 126),(R (R Z5859 u117 117) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3589,Z6964,Z3589,Z3589⟩⟩,⟨⟨Z691,(R Z4636 u117 117),Z691,Z691⟩,⟨Z1649,Z5455,Z1649,Z1649⟩,⟨Z2623,Z6236,Z2623,Z2623⟩,⟨Z3817,Z7188,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4210,(R Z7513 u31 31),(R u65 Z33 65)⟩,⟨(R u84 Z945 84),(R Z5017 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1937,(R Z5616 u127 127),Z1937,Z1937⟩,⟨(R u57 Z3030 57),Z6672,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4346,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),Z5263,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2210 u44 44),Z5774,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3385,(R Z6850 u31 31),Z3385,Z3385⟩⟩,⟨⟨(R Z492 u76 76),(R Z4540 u117 117),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1379,(R Z5372 u127 127),Z1379,Z1379⟩,⟨Z2423,Z5988,Z2423,Z2423⟩,⟨Z3641,Z7039,Z3641,Z3641⟩⟩,⟨⟨(R u12 Z764 12),Z4668,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u65 Z1703 65),(R Z5480 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2665,Z6304,Z2665,Z2665⟩,⟨Z3863,(R Z7222 u104 104),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4252 u127 127),(R Z7602 u31 31),(R u65 Z66 65)⟩,⟨(R u84 Z1013 84),(R Z5043 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1992 7),Z5638,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6741,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4386 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5283,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u108 Z2271 108),(R Z5801 u127 127),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3451,Z6890,Z3451,Z3451⟩⟩,⟨⟨(R u12 Z557 12),Z4570,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1433,Z5395,Z1433,Z1433⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6034,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3707,Z7062,Z3707,Z3707⟩⟩,⟨⟨(R Z808 u79 79),(R Z4706 u127 127),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1746,(R Z5515 u93 93),Z1746,Z1746⟩,⟨Z2825,Z6374,Z2825,Z2825⟩,⟨Z3967,(R (R Z7285 u104 104) u116 116),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4280,(R (R Z7734 u28 28) u31 31),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5204 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2086 57),(R Z5721 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z6762 u116 116),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4418 u93 93) u127 127),Z387,Z387⟩,⟨(R u57 Z1253 57),(R (R Z5309 u117 117) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2323,(R Z5827 u127 127),Z2323,Z2323⟩,⟨Z3519,Z6918,Z3519,Z3519⟩⟩,⟨⟨Z653,Z4603,Z653,Z653⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5418 u93 93),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R Z2556 u117 117),(R Z6164 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3753,Z7104,Z3753,Z3753⟩⟩,⟨⟨(R u65 Z856 65),Z4931,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1788 u36 36),(R Z5552 u93 93),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2939 57),Z6472,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4084,(R Z7334 u31 31),Z4084,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4119 u127 127),(R Z7453 u31 31),(R u65 Z21 65)⟩,⟨Z908,Z4982,Z908,Z908⟩,⟨Z1899,Z5599,Z1899,Z1899⟩,⟨(R u121 Z2963 121),(R Z6576 u31 31),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z287,(R Z4316 u93 93),Z7822,Z287⟩,⟨(R Z1126 u118 118),Z5237,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5754,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3352,(R Z6820 u31 31),Z3352,Z3352⟩⟩,⟨⟨Z472,Z4463,Z472,Z472⟩,⟨Z1341,Z5346,Z1341,Z1341⟩,⟨Z2401,(R Z5868 u127 127),Z2401,Z2401⟩,⟨Z3595,(R Z6983 u31 31),Z3595,Z3595⟩⟩,⟨⟨Z700,(R Z4647 u127 127),Z700,Z700⟩,⟨Z1655,(R Z5463 u127 127),Z1655,Z1655⟩,⟨Z2651,Z6252,Z2651,Z2651⟩,⟨Z3824,(R Z7192 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4220,Z7577,(R u1 Z37 1)⟩,⟨(R u84 Z952 84),Z5023,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1959,(R Z5621 u117 117),Z1959,Z1959⟩,⟨(R u57 Z3034 57),Z6713,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4356 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),Z5268,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2217 108),(R Z5782 u127 127),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3425,Z6863,Z3425,Z3425⟩⟩,⟨⟨(R u12 Z499 12),(R Z4550 u127 127),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1389,(R Z5378 u117 117),Z1389,Z1389⟩,⟨Z2429,Z5998,Z2429,Z2429⟩,⟨Z3647,(R Z7044 u31 31),Z3647,Z3647⟩⟩,⟨⟨Z774,Z4676,Z774,Z774⟩,⟨Z1717,(R Z5490 u117 117),Z1717,Z1717⟩,⟨(R (R (R Z2692 u20 20) u36 36) u56 56),(R Z6314 u31 31),(R (R (R Z2692 u20 20) u36 36) u56 56),(R (R (R Z2692 u20 20) u36 36) u56 56)⟩,⟨Z3875,Z7241,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4258 u93 93),Z7620,(R u65 Z70 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5050 u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1997 7),(R Z5643 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6748,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4392 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u120 Z1223 120),(R Z5291 u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z5806 u127 127),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3456,Z6894,Z3456,Z3456⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z4582,(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5399 u117 117),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u108 Z2499 108),(R Z6068 u31 31),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3715,Z7071,Z3715,Z3715⟩⟩,⟨⟨(R u1 Z817 1),(R Z4716 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1752 100),(R Z5532 u93 93),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2843,Z6408,Z2843,Z2843⟩,⟨Z4058,(R Z7297 u28 28),Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4286,(R (R (R Z7739 u28 28) u31 31) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,Z5209,Z1079,Z1079⟩,⟨(R u57 Z2099 57),Z5730,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3303 126),(R Z6770 u31 31),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4430,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),Z5318,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2339,(R Z5837 u127 127),Z2339,Z2339⟩,⟨Z3547,Z6925,Z3547,Z3547⟩⟩,⟨⟨(R Z673 u30 30),Z4616,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1606,(R Z5425 u93 93),Z1606,Z1606⟩,⟨Z2576,Z6178,Z2576,Z2576⟩,⟨Z3759,(R (R Z7128 u28 28) u31 31),Z3759,Z3759⟩⟩,⟨⟨(R Z885 u20 20),Z4944,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1794 100),(R Z5560 u93 93),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u57 Z2947 57),(R Z6496 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4091,Z7404,Z4091,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4194,(R Z7463 u104 104),(R u65 Z25 65)⟩,⟨Z917,Z4989,Z917,Z917⟩,⟨(R Z1921 u117 117),Z5603,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6594 u31 31) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z292,Z4328,Z292,Z292⟩,⟨(R u7 Z1132 7),Z5241,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2177 108),(R Z5760 u127 127),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3359,Z6826,Z3359,Z3359⟩⟩,⟨⟨Z484,(R Z4468 u127 127),Z484,Z484⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5351 u127 127),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2407,Z5962,Z2407,Z2407⟩,⟨Z3615,(R Z6995 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z704,Z4653,Z704,Z704⟩,⟨(R u1 Z1666 1),Z5467,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2657,Z6268,Z2657,Z2657⟩,⟨Z3835,(R Z7200 u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4227,(R Z7590 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z998 84),Z5030,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1975 u118 118),Z5626,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3058 121),Z6724,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4368 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,Z5272,Z1182,Z1182⟩,⟨(R u108 Z2222 108),Z5791,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3437,Z6871,Z3437,Z3437⟩⟩,⟨⟨Z535,Z4555,Z535,Z535⟩,⟨Z1393,Z5383,Z1393,Z1393⟩,⟨(R (R Z2451 u79 79) u127 127),Z6008,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3663,(R Z7051 u116 116),Z3663,Z3663⟩⟩,⟨⟨Z782,Z4688,Z782,Z782⟩,⟨(R Z1735 u36 36),Z5497,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2745 u61 61),Z6328,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3883,(R (R Z7255 u28 28) u116 116),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4263,(R Z7634 u31 31),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,(R Z5194 u93 93),Z1032,Z1032⟩,⟨(R u71 Z2021 71),(R (R Z5649 u117 117) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3200 126),Z6753,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4402 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u120 Z1228 120),Z5298,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R (R Z5813 u117 117) u127 127),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3489,(R Z6899 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z625,(R Z4587 u127 127),Z625,Z625⟩,⟨(R u126 Z1539 126),(R Z5404 u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2518 57),Z6104,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3722,Z7076,Z3722,Z3722⟩⟩,⟨⟨(R u1 Z827 1),(R Z4730 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1756,(R Z5537 u93 93),Z1756,Z1756⟩,⟨(R u120 Z2858 120),Z6422,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z4064,(R Z7302 u104 104),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4291,(R (R Z7752 u28 28) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u54 Z1086 54),Z5214,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u121 Z2119 121),(R Z5737 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3317,(R Z6783 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z427 65),Z4436,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5323 u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2346,(R Z5842 u127 127),Z2346,Z2346⟩,⟨Z3564,(R Z6937 u31 31),Z3564,Z3564⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4621,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5434,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6192,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3764,(R (R Z7135 u28 28) u116 116),Z3764,Z3764⟩⟩,⟨⟨(R u84 Z892 84),Z4950,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1808,(R Z5566 u93 93),Z1808,Z1808⟩,⟨(R u121 Z2951 121),(R (R Z6536 u28 28) u31 31),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4096,(R Z7414 u31 31),Z4096,Z4096⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29896 ok29896)
