import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1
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
private def s18946 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117021358502264884) (lf 155653) (lf 155653)) (node (lf 57727112241161) (lf 7453367386077380771848) (lf 57727112241161) (lf 57727112241161)) (node (lf 1827034) (lf 8781532975879558823974) (lf 1827034) (lf 1827034)) (lf 3391851)) (node (node (lf 1269899) (lf 1103490769484300296) (lf 1269899) (lf 1269899)) (node (lf 26941055115281) (lf 972886380558991372) (lf 26941055115281) (lf 26941055115281)) (lf 136904835916005) (lf 136348770959400)) (node (node (lf 14563942551) (lf 1103512761596231716) (lf 14563942551) (lf 14563942551)) (node (lf 35738356211759) (lf 6493974572352735019030) (lf 35738356211759) (lf 35738356211759)) (lf 136905775456441) (lf 819749700650844204)) (node (node (lf 10805829789) (lf 828744803935240200) (lf 10805829789) (lf 10805829789)) (node (lf 98531217785703672605851654) (lf 8560036935707285307424) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3309863) (lf 116560446799912))) (node (node (node (lf 1335431) (lf 105558888218688) (lf 1335431) (lf 1335431)) (node (lf 15771984035) (lf 6124985642184786214924) (lf 15771984035) (lf 15771984035)) (node (lf 15504007331) (lf 1044936280431722544) (lf 15504007331) (lf 15504007331)) (lf 3449251)) (node (node (lf 647215) (lf 1103469879568367636) (lf 647215) (lf 647215)) (node (lf 169328347856932) (lf 7453205263087864905748) (lf 169328347856932) (lf 169328347856932)) (lf 13503516619794991923246) (lf 116561118552128)) (node (node (lf 972878685320429704) (lf 1103489673596534846) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115691421873) (lf 8560036930209727168534) (lf 106115691421873) (lf 106115691421873)) (lf 3227907) (lf 128653330300980)) (node (node (lf 15235080355) (lf 828750301493461000) (lf 15235080355) (lf 15235080355)) (node (lf 12175328513094792527882) (lf 828753601907441700) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 3211569) (lf 125358956118056))) (node (node (node (lf 4630683653) (lf 14630436936) (lf 4630683653) (lf 4630683653)) (node (lf 103915728511141) (lf 6051252709085342334988) (lf 103915728511141) (lf 103915728511141)) (node (lf 61029942616135) (lf 1071964475802632260) (lf 61029942616135) (lf 61029942616135)) (lf 10470088744)) (node (node (lf 1812111379) (lf 1103489670912180246) (lf 1812111379) (lf 1812111379)) (node (lf 105015642742935) (lf 828759098391920660) (lf 105015642742935) (lf 105015642742935)) (lf 2007267) (lf 14228185174)) (node (node (lf 103914386186381) (lf 5460866824533992112136) (lf 103914386186381) (lf 103914386186381)) (node (lf 5570601027) (lf 7305766419586253045782) (lf 5570601027) (lf 5570601027)) (lf 3293453) (lf 14631010376)) (node (node (lf 94569074278532) (lf 828753600028393480) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449862223) (lf 891813892295540772) (lf 7449862223) (lf 7449862223)) (lf 3522881) (lf 119860995915820))) (node (node (node (lf 319495) (lf 1117018066141511780) (lf 319495) (lf 319495)) (node (lf 4228243495) (lf 8560036924712169029644) (lf 4228243495) (lf 4228243495)) (node (lf 8781695141208057757862) (lf 1044953873959944260) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 136349911933048)) (node (node (lf 14295474325) (lf 1103475377931894816) (lf 14295474325) (lf 14295474325)) (node (lf 12685041835) (lf 972886381095862292) (lf 12685041835) (lf 12685041835)) (lf 8121147479) (lf 1035953267681312868)) (node (node (lf 6375596059) (lf 6124985639985762959368) (lf 6375596059) (lf 6375596059)) (node (lf 1459205866317692932) (lf 7010501423015074758682) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 3326231) (lf 128657491460202)) (node (node (lf 88859811084653856798556166) (lf 972874285662470152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47834326425623) (lf 7231916401692590342182) (lf 47834326425623) (lf 47834326425623)) (lf 3277139) (lf 5771952180)))) (node (node (node (node (lf 286731) (lf 1026920777310076982) (lf 286731) (lf 286731)) (node (lf 57727649128457) (lf 972886380290555912) (lf 57727649128457) (lf 57727649128457)) (node (lf 778273) (lf 972888581327110182) (lf 778273) (lf 778273)) (lf 3162479)) (node (node (lf 9887652990688889487364) (lf 1103509461182251016) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702701) (lf 6124994653782087483412) (lf 11879702701) (lf 11879702701)) (lf 1925227) (lf 1116987274648551468)) (node (node (lf 12416458901) (lf 134704671277094) (lf 12416458901) (lf 12416458901)) (node (lf 12953575599) (lf 8560009908611962896406) (lf 12953575599) (lf 12953575599)) (lf 1121531563521933496) (lf 1026915283510263852)) (node (node (lf 1335331) (lf 972859992011096072) (lf 1335331) (lf 1335331)) (node (lf 126457193447558) (lf 8560081971703559094304) (lf 126457193447558) (lf 126457193447558)) (lf 3457321) (lf 1026926274868150312))) (node (node (node (lf 1597579) (lf 119860996079680) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 7453151215494289850380) (lf 24741897609229) (lf 24741897609229)) (node (lf 57731139018789) (lf 8781532981377116962864) (lf 57731139018789) (lf 57731139018789)) (lf 3187075)) (node (node (lf 1302663) (lf 134702523645972) (lf 1302663) (lf 1302663)) (node (lf 30239992635415) (lf 6494001592850987663380) (lf 30239992635415) (lf 30239992635415)) (lf 131407344877742) (lf 1116998269764829248)) (node (node (lf 155033153003530) (lf 1103492972534120516) (lf 155033153003530) (lf 155033153003530)) (node (lf 106115691323553) (lf 7231916392896497319958) (lf 106115691323553) (lf 106115691323553)) (lf 3449251) (lf 100066027814966)) (node (node (lf 1351717) (lf 7453205256490795139080) (lf 1351717) (lf 1351717)) (node (lf 129207314768067) (lf 6494019616045590200356) (lf 129207314768067) (lf 129207314768067)) (lf 3424565) (lf 1117019159478976552))) (node (node (node (lf 11074084997) (lf 136347495612488) (lf 11074084997) (lf 11074084997)) (node (lf 846773498580123812) (lf 7453205258689818394636) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 65428391780423) (lf 1044943977549987910) (lf 65428391780423) (lf 65428391780423)) (lf 94568469331979)) (node (node (lf 5570224147) (lf 1103509462121775126) (lf 5570224147) (lf 5570224147)) (node (lf 9076653869361651925158) (lf 8560081965106489327636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 2023635) (lf 14630838358)) (node (node (lf 720662262378037388) (lf 6124949611188743929864) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 6644392003) (lf 8781532967083465801750) (lf 6644392003) (lf 6644392003)) (lf 3260687) (lf 136349911810120)) (node (node (lf 1026915284114751620) (lf 7453232278088559411208) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1522263958621798418) (lf 1044936279626416164) (lf 1522263958621798418) (lf 1522263958621798418)) (lf 3211591) (lf 1026940573351444524))) (node (node (node (lf 1368199) (lf 136354072559702) (lf 1368199) (lf 1368199)) (node (lf 11879702695) (lf 7231916387398939181068) (lf 11879702695) (lf 11879702695)) (node (lf 1908841) (lf 999917877820375110) (lf 1908841) (lf 1908841)) (lf 100064618266664)) (node (node (lf 1237015) (lf 1103490771094913056) (lf 1237015) (lf 1237015)) (node (lf 104466222563498) (lf 8560199058696801173524) (lf 104466222563498) (lf 104466222563498)) (lf 974903) (lf 1117019160754192486)) (node (node (lf 10805829787) (lf 7305577260705321746440) (lf 10805829787) (lf 10805829787)) (node (lf 15369674949) (lf 999917874867585050) (lf 15369674949) (lf 15369674949)) (lf 3277083) (lf 1117018062383415396)) (node (node (lf 127005875298467) (lf 882806691161735176) (lf 127005875298467) (lf 127005875298467)) (node (lf 16711885013) (lf 855785095410728998) (lf 16711885013) (lf 16711885013)) (lf 3318163) (lf 14227783732)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053958873251921974) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 972888579313844232) (lf 1400875) (lf 1400875)) (node (lf 7181475939) (lf 1071975469710950438) (lf 7181475939) (lf 7181475939)) (lf 3482023)) (node (node (lf 11610988677) (lf 1103472078054785036) (lf 11610988677) (lf 11610988677)) (node (lf 1466419) (lf 7305586274501646270484) (lf 1466419) (lf 1466419)) (lf 1630361895557480490) (lf 125353654517812)) (node (node (lf 14564139157) (lf 1103490771766001706) (lf 14564139157) (lf 14564139157)) (node (lf 12819292335) (lf 972867689532129302) (lf 12819292335) (lf 12819292335)) (lf 7986864223) (lf 100066027552820)) (node (node (lf 3422871587) (lf 5903651732698609958920) (lf 3422871587) (lf 3422871587)) (node (lf 40136939708425) (lf 7453367399271520305184) (lf 40136939708425) (lf 40136939708425)) (lf 3244331) (lf 125351037042728))) (node (node (node (lf 7158066364012550996100) (lf 1026940574693621824) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351104630041640972) (lf 6051207673089068548108) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1603338648727093284) (lf 999917876343980080) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3383707)) (node (node (lf 1140957193) (lf 1103509461987557396) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578646) (lf 7453232284685629177876) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1908913) (lf 9328836680)) (node (node (lf 14698127515) (lf 134704671539270) (lf 14698127515) (lf 14698127515)) (node (lf 869299194305118384) (lf 882806692101259286) (lf 869299194305118384) (lf 869299194305118384)) (lf 3227913) (lf 1116992773615976502)) (node (node (lf 55528357437477) (lf 8781370829800298774536) (lf 55528357437477) (lf 55528357437477)) (node (lf 13624713357) (lf 7010555471708161441828) (lf 13624713357) (lf 13624713357)) (lf 3424567) (lf 981884785868062764))) (node (node (node (lf 13221601413) (lf 1117018059967332424) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 828752500785184780) (lf 1433647) (lf 1433647)) (node (lf 108203214755541699262988326) (lf 127557845844072) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 10470121544)) (node (node (lf 14161240211) (lf 1103473178505953306) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 909828289731313684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1728691) (lf 136348770959446)) (node (node (lf 846764701413179532) (lf 7231754255613330292744) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 15235326147) (lf 999917874599149590) (lf 15235326147) (lf 15235326147)) (lf 3195157) (lf 126458065551462)) (node (node (lf 30239321546787) (lf 8781397851398063046664) (lf 30239321546787) (lf 30239321546787)) (node (lf 14698569923) (lf 972886382169604132) (lf 14698569923) (lf 14698569923)) (lf 3342663) (lf 1053942375476805684))) (node (node (node (lf 9740205138888510980100) (lf 1103464381204840456) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040452267) (lf 891813890684928012) (lf 16040452267) (lf 16040452267)) (node (lf 66527500755017) (lf 1071984269159415912) (lf 66527500755017) (lf 66527500755017)) (lf 9060401192)) (node (node (lf 84023517546408279781031942) (lf 1103475378200330276) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 104465551409306) (lf 8560289130689348747284) (lf 104465551409306) (lf 104465551409306)) (lf 16712130743) (lf 10469572648)) (node (node (lf 10671579287) (lf 8559955857719852957704) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276495052932) (lf 7010501426313609642016) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 3211553) (lf 119858310512680)) (node (node (lf 1035927981061849222) (lf 999900281473581064) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 122610245001371) (lf 118759605190694) (lf 122610245001371) (lf 122610245001371)) (lf 3375461) (lf 136353669906484)))) (node (node (node (node (lf 1335429) (lf 1026940574022533174) (lf 1335429) (lf 1335429)) (node (lf 129204227498147) (lf 1071975467697684488) (lf 129204227498147) (lf 129204227498147)) (node (lf 15369789635) (lf 972886382572257322) (lf 15369789635) (lf 15369789635)) (lf 3252619)) (node (node (lf 385041) (lf 134704671064076) (lf 385041) (lf 385041)) (node (lf 12282388643) (lf 6125012668180596998164) (lf 12282388643) (lf 12282388643)) (lf 130857655943338) (lf 100064618414134)) (node (node (lf 14564139145) (lf 134703329247300) (lf 14564139145) (lf 14564139145)) (node (lf 35738356162593) (lf 7231871356900223533078) (lf 35738356162593) (lf 35738356162593)) (lf 210014640521278) (lf 10469687348)) (node (node (lf 12013838499) (lf 6051252706886319079432) (lf 12013838499) (lf 12013838499)) (node (lf 1477237857281687560) (lf 8191246169420499304480) (lf 1477237857281687560) (lf 1477237857281687560)) (lf 3440941) (lf 125358553464872))) (node (node (node (lf 2483101701) (lf 14631469128) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292621) (lf 972859992279531532) (lf 97318390292621) (lf 97318390292621)) (node (lf 1099005867797004452) (lf 1044939579503476798) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3539327)) (node (node (lf 3288473609) (lf 1103475377260806166) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091735) (lf 6494019607249497178132) (lf 105015777091735) (lf 105015777091735)) (lf 811059) (lf 126452897726536)) (node (node (lf 8043492070650799079562) (lf 1103509465611436106) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 869298094524989600) (lf 999900282413105174) (lf 869298094524989600) (lf 869298094524989600)) (lf 3178765) (lf 1026926278626541632)) (node (node (lf 88255274378863047984037892) (lf 7305649318299359805448) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6375989323) (lf 8191147092427720228900) (lf 6375989323) (lf 6375989323)) (lf 3375425) (lf 94563771940908))) (node (node (node (lf 7231862348606289805445) (lf 128657088397398) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449485359) (lf 828753600296828940) (lf 7449485359) (lf 7449485359)) (node (lf 131407143526567) (lf 972886383914434622) (lf 131407143526567) (lf 131407143526567)) (lf 126454307283046)) (node (node (lf 151734014066692) (lf 1103489671180615706) (lf 151734014066692) (lf 151734014066692)) (node (lf 16711688377) (lf 7453367392674450538516) (lf 16711688377) (lf 16711688377)) (lf 2007253) (lf 126458468065382)) (node (node (lf 4228128799) (lf 8559919828922833928200) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 7231844337501482516506) (lf 14161633475) (lf 14161633475)) (lf 3211543) (lf 128653330301014)) (node (node (lf 56628540153895) (lf 828759097586614280) (lf 56628540153895) (lf 56628540153895)) (node (lf 1098997070630109380) (lf 8560289139485441769508) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3195211) (lf 119859652853812))) (node (node (node (lf 221195) (lf 1103473177297993736) (lf 221195) (lf 221195)) (node (lf 8781505959783715651750) (lf 8560145011103226118156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 66527500738601) (lf 125353654517800)) (node (node (lf 819742003734659206) (lf 1103490771363348516) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559213) (lf 7305604289999667413014) (lf 12953559213) (lf 12953559213)) (lf 206716307161192) (lf 126454307012648)) (node (node (lf 14966579351) (lf 6051207670890045292552) (lf 14966579351) (lf 14966579351)) (node (lf 47834058006599) (lf 7231871362397781671968) (lf 47834058006599) (lf 47834058006599)) (lf 3162407) (lf 14630158376)) (node (node (lf 22542605918217) (lf 8191210127429340741640) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410617757850) (lf 8781505954281794551846) (lf 120410617757850) (lf 120410617757850)) (lf 3539301) (lf 126458467762228))))) (node (node (node (node (node (lf 286725) (lf 116560446947382) (lf 286725) (lf 286725)) (node (lf 26940786647049) (lf 972885280778911752) (lf 26940786647049) (lf 26940786647049)) (node (lf 14967062686) (lf 972886382303821862) (lf 14967062686) (lf 14967062686)) (lf 3441003)) (node (node (lf 1400971) (lf 1103492968507588616) (lf 1400971) (lf 1400971)) (node (lf 11215841098488869093392) (lf 8560181039900245147660) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 16712016103) (lf 119858311258156)) (node (node (lf 12416376969) (lf 134702523793446) (lf 12416376969) (lf 12416376969)) (node (lf 4362592311) (lf 7231844335302459260950) (lf 4362592311) (lf 4362592311)) (lf 136905775325369) (lf 94568469561388)) (node (node (lf 12953329823) (lf 7231799291609604079624) (lf 12953329823) (lf 12953329823)) (node (lf 98531217821735768226848774) (lf 7231916398394055458848) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 3326247) (lf 1026920777309929512))) (node (node (node (lf 1597575) (lf 119859652919360) (lf 1597575) (lf 1597575)) (node (lf 8633859947400709554314) (lf 6272559594774731063308) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772442819) (lf 7453367408067613327408) (lf 15772442819) (lf 15772442819)) (lf 3473785)) (node (node (lf 81605370723245044590002182) (lf 1103472078591655956) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 169328347856916) (lf 8781370836397368541204) (lf 169328347856916) (lf 169328347856916)) (lf 16040943847) (lf 119859653435456)) (node (node (lf 972878685320413320) (lf 134704671473726) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115691421857) (lf 828755799991205910) (lf 106115691421857) (lf 106115691421857)) (lf 3260675) (lf 136349911810100)) (node (node (lf 12013887651) (lf 7010483398720960593928) (lf 12013887651) (lf 12013887651)) (node (lf 14698504387) (lf 7305658340891777351716) (lf 14698504387) (lf 14698504387)) (lf 3309873) (lf 1035953265466703912))) (node (node (node (lf 4630814725) (lf 125351037157448) (lf 4630814725) (lf 4630814725)) (node (lf 97318390243469) (lf 6125039685380314759180) (lf 97318390243469) (lf 97318390243469)) (node (lf 61029942616103) (lf 909835988728627270) (lf 61029942616103) (lf 61029942616103)) (lf 10470121512)) (node (node (lf 3422724115) (lf 1103490770423824406) (lf 3422724115) (lf 3422724115)) (node (lf 135802505322663) (lf 7231916391796985692180) (lf 135802505322663) (lf 135802505322663)) (lf 2007251) (lf 126458065379430)) (node (node (lf 103914654638229) (lf 5534653800828964536328) (lf 103914654638229) (lf 103914654638229)) (node (lf 5033746499) (lf 8191210135125922136086) (lf 5033746499) (lf 5033746499)) (lf 3162383) (lf 125354795368520)) (node (node (lf 125355869642914) (lf 7010510420318724866056) (lf 125355869642914) (lf 125355869642914)) (node (lf 1728595) (lf 909828290805055524) (lf 1728595) (lf 1728595)) (lf 3547567) (lf 1026937274816561196))) (node (node (node (lf 581639) (lf 1117019165653139558) (lf 581639) (lf 581639)) (node (lf 7449468967) (lf 7305676342096147333132) (lf 7449468967) (lf 7449468967)) (node (lf 9076843046387410583718) (lf 1071975471724216388) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 136349911965816)) (node (node (lf 14295408773) (lf 134702523744288) (lf 14295408773) (lf 14295408773)) (node (lf 12685041819) (lf 8191246162823429537812) (lf 12685041819) (lf 12685041819)) (lf 8121147447) (lf 1035953267949748324)) (node (node (lf 4228112407) (lf 6493920521460625080328) (lf 4228112407) (lf 4228112407)) (node (lf 14295802051) (lf 828753601236353050) (lf 14295802051) (lf 14295802051)) (lf 3162395) (lf 136354072854648)) (node (node (lf 88859811120682653817520134) (lf 8560081958509419560968) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 52232641372183) (lf 7305703377987562766374) (lf 52232641372183) (lf 52232641372183)) (lf 3359063) (lf 14630322228)))) (node (node (node (node (lf 548875) (lf 1035927976699035702) (lf 548875) (lf 548875)) (node (lf 10920688686960707141640) (lf 8191246156226359771144) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 23623090208) (lf 8781559997477323096102) (lf 23623090208) (lf 23623090208)) (lf 3285391)) (node (node (lf 1206973497100812292) (lf 1103512759717183496) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12953460911) (lf 6272568606372032331796) (lf 12953460911) (lf 12953460911)) (lf 61030076604459) (lf 9060286516)) (node (node (lf 14563942549) (lf 1103509463195516966) (lf 14563942549) (lf 14563942549)) (node (lf 12953575583) (lf 6125057705276382412822) (lf 12953575583) (lf 12953575583)) (lf 1121531563521802424) (lf 1035922482765021228)) (node (node (lf 2617548835) (lf 8191029983444245594120) (lf 2617548835) (lf 2617548835)) (node (lf 15436669062) (lf 891813892027105312) (lf 15436669062) (lf 15436669062)) (lf 3522857) (lf 1035933474257109032))) (node (node (node (lf 1335443) (lf 1026937276158738496) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 8559955859918876213260) (lf 26941055082509) (lf 26941055082509)) (node (lf 1603338648727339076) (lf 972886382974910512) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3219847)) (node (node (lf 1433735) (lf 1103486372243030036) (lf 1433735) (lf 1433735)) (node (lf 34638307581975) (lf 828753600833699860) (lf 34638307581975) (lf 34638307581975)) (lf 1958121) (lf 1116998270033264704)) (node (node (lf 1270031589404983306) (lf 134704671522884) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 106115557171377) (lf 7305703369191469744150) (lf 106115557171377) (lf 106115557171377)) (lf 3547567) (lf 119858982518838)) (node (node (lf 29139809902627) (lf 972865489569316872) (lf 29139809902627) (lf 29139809902627)) (node (lf 1053962173196812426) (lf 828755800930730020) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 3473717) (lf 1117021358502264872))) (node (node (node (lf 13221568645) (lf 125358956118088) (lf 13221568645) (lf 13221568645)) (node (lf 846773498580123788) (lf 8560009903114404757516) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 61029808136231) (lf 1071965575314260038) (lf 61029808136231) (lf 61029808136231)) (lf 10470088756)) (node (node (lf 10134659219) (lf 1103512760656707606) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 8781442893991406600212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 2023603) (lf 14630871126)) (node (node (lf 846764701413228692) (lf 6272523563778688778248) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 13356277955) (lf 972886381230080022) (lf 13356277955) (lf 13356277955)) (lf 3293455) (lf 14228357206)) (node (node (lf 125355869642884) (lf 972868788104249352) (lf 125355869642884) (lf 125355869642884)) (node (lf 14698586323) (lf 1071957877390688292) (lf 14698586323) (lf 14698586323)) (lf 3227975) (lf 1053962171115716652))) (node (node (node (lf 1630343) (lf 9150621013826612281444) (lf 1630343) (lf 1630343)) (node (lf 12819243183) (lf 7305703363693911605260) (lf 12819243183) (lf 12819243183)) (node (lf 66527500755045) (lf 1044953874094161990) (lf 66527500755045) (lf 66527500755045)) (lf 9060286504)) (node (node (lf 10256632915856606773254) (lf 134704671227936) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 104466222563482) (lf 8781559987581718446100) (lf 104466222563482) (lf 104466222563482)) (lf 7986798679) (lf 94568469332008)) (node (node (lf 10805829783) (lf 7453151213295266594824) (lf 10805829783) (lf 10805829783)) (node (lf 14295801989) (lf 6125057710773940551712) (lf 14295801989) (lf 14295801989)) (lf 3293467) (lf 1053968767111741542)) (node (node (lf 127005875364007) (lf 891813890416492552) (lf 127005875364007) (lf 127005875364007)) (node (lf 16644776148) (lf 882806693175001126) (lf 16644776148) (lf 16644776148)) (lf 3490145) (lf 14631469108)))) (node (node (node (node (lf 1106053) (lf 1117009268035223606) (lf 1106053) (lf 1106053)) (node (lf 10994466657705893576714) (lf 8191264170624869285896) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7181492323) (lf 882806693443436586) (lf 7181492323) (lf 7181492323)) (lf 3359091)) (node (node (lf 11611119757) (lf 134702523580428) (lf 11611119757) (lf 11611119757)) (node (lf 3691421747) (lf 7453160227091591118868) (lf 3691421747) (lf 3691421747)) (lf 131407411765419) (lf 126453166161972)) (node (node (lf 12416458889) (lf 134704671309866) (lf 12416458889) (lf 12416458889)) (node (lf 12819292319) (lf 8560027923010472411158) (lf 12819292319) (lf 12819292319)) (lf 7449862207) (lf 105563585773620)) (node (node (lf 6644097059) (lf 828747002958528520) (lf 6644097059) (lf 6644097059)) (node (lf 57729259986953) (lf 8560172043696106668064) (lf 57729259986953) (lf 57729259986953)) (lf 3309867) (lf 126450682888232))) (node (node (node (lf 1089541) (lf 1053962172457893952) (lf 1089541) (lf 1089541)) (node (lf 1351106279510409228) (lf 6124994649384040972300) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 128108474425541) (lf 1044953872617766960) (lf 128108474425541) (lf 128108474425541)) (lf 3408255)) (node (node (lf 2214731789) (lf 1103469879702585366) (lf 2214731789) (lf 2214731789)) (node (lf 11437512780695877238806) (lf 8191102047635353419796) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 15973810352) (lf 125353386082376)) (node (node (lf 10671579283) (lf 1103509465343000646) (lf 10671579283) (lf 10671579283)) (node (lf 869299194305118368) (lf 891813891356016662) (lf 869299194305118368) (lf 869299194305118368)) (lf 3260681) (lf 105563585839168)) (node (node (lf 55528894308389) (lf 6125057697579801018376) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613965) (lf 7231916400593078714404) (lf 1613965) (lf 1613965)) (lf 3522871) (lf 8633895976193365557292))) (node (node (node (lf 11074183301) (lf 1117019159478976584) (lf 11074183301) (lf 11074183301)) (node (lf 3288719403) (lf 972867688861040652) (lf 3288719403) (lf 3288719403)) (node (lf 128108608643271) (lf 130856380727406) (lf 128108608643271) (lf 128108608643271)) (lf 14228357255)) (node (node (lf 7748434236364146507923) (lf 1103475377529241626) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 1044936278552674324) (lf 12953526455) (lf 12953526455)) (lf 1108019663920054450) (lf 125358956404836)) (node (node (lf 1302559) (lf 7305541231908302716936) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 1044953870872936470) (lf 13624729795) (lf 13624729795)) (lf 3227925) (lf 128657088807018)) (node (node (lf 56627600613411) (lf 6494019600652427411464) (lf 56627600613411) (lf 56627600613411)) (node (lf 14698569875) (lf 8560181053094384680996) (lf 14698569875) (lf 14698569875)) (lf 3457353) (lf 105557948629044))) (node (node (node (lf 9740205152082650513412) (lf 1103466580228128776) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12819226791) (lf 118759604977676) (lf 12819226791) (lf 12819226791)) (lf 66527500754985) (lf 14630838312)) (node (node (lf 10671546515) (lf 1103478676735262756) (lf 10671546515) (lf 10671546515)) (node (lf 1581245) (lf 8781695095570539806740) (lf 1581245) (lf 1581245)) (lf 16577781943) (lf 14228357160)) (node (node (lf 12819095707) (lf 8781316786604770230280) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 8560027928508030550048) (lf 1630279) (lf 1630279)) (lf 3244321) (lf 1116987273641295912)) (node (node (lf 1035927981531652230) (lf 1044936277747367944) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 122060489244874) (lf 999900283486847014) (lf 122060489244874) (lf 122060489244874)) (lf 3391845) (lf 14630436916)))) (node (node (node (node (lf 1597573) (lf 1053962171786805302) (lf 1597573) (lf 1597573)) (node (lf 15772000427) (lf 8781650052977196253192) (lf 15772000427) (lf 15772000427)) (node (lf 15369789603) (lf 882806693846089776) (lf 15369789603) (lf 15369789603)) (lf 3375481)) (node (node (lf 647185) (lf 1103503963892465676) (lf 647185) (lf 647185)) (node (lf 12282388627) (lf 6125039689778361270292) (lf 12282388627) (lf 12282388627)) (lf 129207784521898) (lf 116560447463478)) (node (node (lf 828750302433935496) (lf 134703463465030) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 175926223028272) (lf 7305658333195195957270) (lf 175926223028272) (lf 175926223028272)) (lf 3162371) (lf 14631010356)) (node (node (lf 15235063971) (lf 6125039683181291503624) (lf 15235063971) (lf 15235063971)) (node (lf 1477237857281671176) (lf 8560181050895361425440) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 3457325) (lf 126458065109032))) (node (node (node (lf 4630585349) (lf 125358553464904) (lf 4630585349) (lf 4630585349)) (node (lf 103915460059301) (lf 8559964867118130970636) (lf 103915460059301) (lf 103915460059301)) (node (lf 1099004218327990436) (lf 891820490707484740) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 9060024331)) (node (node (lf 3288604689) (lf 1103478675795738646) (lf 3288604689) (lf 3288604689)) (node (lf 101717107859607) (lf 828755799856988180) (lf 101717107859607) (lf 101717107859607)) (lf 679987) (lf 128651921014856)) (node (node (lf 103914654638235) (lf 134705074339934) (lf 103914654638235) (lf 103914654638235)) (node (lf 1597507) (lf 1044936278686892054) (lf 1597507) (lf 1597507)) (lf 3195149) (lf 1116998271174115392)) (node (node (lf 88255274414891845003001860) (lf 8560027915313891016712) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7449731147) (lf 8560081973902582349860) (lf 7449731147) (lf 7449731147)) (lf 3408193) (lf 1026915279751938092))) (node (node (node (lf 1105927) (lf 125358957035620) (lf 1105927) (lf 1105927)) (node (lf 3154468903) (lf 7231871351402665394188) (lf 3154468903) (lf 3154468903)) (node (lf 135805726941351) (lf 999917877283504190) (lf 135805726941351) (lf 135805726941351)) (lf 126454307315814)) (node (node (lf 10537312403) (lf 134704671178778) (lf 10537312403) (lf 10537312403)) (node (lf 136352328261814) (lf 8560172037099036901396) (lf 136352328261814) (lf 136352328261814)) (lf 2023543) (lf 128657491288170)) (node (node (lf 6375612447) (lf 8781280757807751200776) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 6125057707475405668378) (lf 15235375299) (lf 15235375299)) (lf 3227927) (lf 136349911810134)) (node (node (lf 30239724199971) (lf 7010555456314998652936) (lf 30239724199971) (lf 30239724199971)) (node (lf 1098997070630109332) (lf 828755801064947750) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3260747) (lf 1035933474257109044))) (node (node (node (lf 352267) (lf 1103475376321282056) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 7305793435686459179020) (lf 1450033) (lf 1450033)) (lf 57731139051561) (lf 126452897726504)) (node (node (lf 12416376981) (lf 1103492970386636836) (lf 12416376981) (lf 12416376981)) (node (lf 12953559197) (lf 8191048005539336503318) (lf 12953559197) (lf 12953559197)) (lf 206716307161192) (lf 128653330300968)) (node (node (lf 14966841503) (lf 6124994647185017716744) (lf 14966841503) (lf 14966841503)) (node (lf 56630151028807) (lf 7305658338692754096160) (lf 56630151028807) (lf 56630151028807)) (lf 3211559) (lf 125351036878888)) (node (node (lf 57727112241189) (lf 8560145008904202862600) (lf 57727112241189) (lf 57727112241189)) (node (lf 999919527894007962) (lf 7453367402570055188518) (lf 999919527894007962) (lf 999919527894007962)) (lf 3359079) (lf 128657491050548))))) (node (node (node (node (node (lf 548871) (lf 100061330079798) (lf 548871) (lf 548871)) (node (lf 57727649128485) (lf 8191237149027105013768) (lf 57727649128485) (lf 57727649128485)) (node (lf 14967062686) (lf 8191246172719034187814) (lf 14967062686) (lf 14967062686)) (lf 3457387)) (node (node (lf 1663115) (lf 134704671031304) (lf 1663115) (lf 1663115)) (node (lf 11215908654132681310224) (lf 999917873928060940) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 16712016101) (lf 1026915282369413164)) (node (node (lf 14563860617) (lf 1103489671985922086) (lf 14563860617) (lf 14563860617)) (node (lf 11732417495893667069982) (lf 7305631311597431685142) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 136904835801273) (lf 116559776546860)) (node (node (lf 12953329821) (lf 7305586267904576503816) (lf 12953329821) (lf 12953329821)) (node (lf 98531217821735768159698950) (lf 7305703374689027883040) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3408169) (lf 105557948629032))) (node (node (node (lf 1204363) (lf 1026926274868215872) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 7231790286609372577804) (lf 1417261) (lf 1417261)) (node (lf 15772442787) (lf 972885283463266352) (lf 15772442787) (lf 15772442787)) (lf 3506553)) (node (node (lf 1302667) (lf 1103473178103300116) (lf 1302667) (lf 1302667)) (node (lf 169328347742228) (lf 7231862348601457147924) (lf 169328347742228) (lf 169328347742228)) (lf 16040943791) (lf 1035933476472012864)) (node (node (lf 1270031589404983306) (lf 1103509464806129726) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 106115691389105) (lf 7231889371298733047830) (lf 106115691389105) (lf 106115691389105)) (lf 3285391) (lf 100066027700278)) (node (node (lf 15235113123) (lf 7231844327605877866504) (lf 15235113123) (lf 15235113123)) (node (lf 15772246211) (lf 972868789983297572) (lf 15772246211) (lf 15772246211)) (lf 3375413) (lf 1053967664244621352))) (node (node (node (lf 9463472261) (lf 126450683002952) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511117) (lf 6493974566855176880140) (lf 103915728511117) (lf 103915728511117)) (node (lf 57731273252903) (lf 118760544862278) (lf 57731273252903) (lf 57731273252903)) (lf 94568469331975)) (node (node (lf 5570207763) (lf 134704671146006) (lf 5570207763) (lf 5570207763)) (node (lf 135801968320663) (lf 7305703368091958116372) (lf 135801968320663) (lf 135801968320663)) (lf 2007219) (lf 136353670029432)) (node (node (lf 103914654638221) (lf 5682227753418909384712) (lf 103914654638221) (lf 103914654638221)) (node (lf 5570617411) (lf 972885281718435862) (lf 5570617411) (lf 5570617411)) (lf 3211535) (lf 126454307012680)) (node (node (lf 1026915284114751620) (lf 7231871349203642138632) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5839151171) (lf 118759605174308) (lf 5839151171) (lf 5839151171)) (lf 3195205) (lf 1053958872580833324))) (node (node (node (lf 1122439) (lf 1117021364676395114) (lf 1122439) (lf 1122439)) (node (lf 7449600047) (lf 828759097855049740) (lf 7449600047) (lf 7449600047)) (node (lf 9076870068535266164902) (lf 8781695121958818873412) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 94567328481320)) (node (node (lf 117108525670533) (lf 1103486373048336416) (lf 117108525670533) (lf 117108525670533)) (node (lf 12684976283) (lf 8560181044298291658772) (lf 12684976283) (lf 12684976283)) (lf 974951) (lf 1053968765970890854)) (node (node (lf 6375596055) (lf 828743704423596040) (lf 6375596055) (lf 6375596055)) (node (lf 15369543875) (lf 8191210137324945391642) (lf 15369543875) (lf 15369543875)) (lf 3195163) (lf 1035953269090599012)) (node (node (lf 88859811120685952352403462) (lf 8781442887394336833544) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12618104422856248672326) (lf 972874287675736102) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3424599) (lf 125351037042740)))) (node (node (node (node (lf 286739) (lf 119860995997750) (lf 286739) (lf 286739)) (node (lf 10920940892388331929636) (lf 8560181037701221892104) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1859683) (lf 999917875672891430) (lf 1859683) (lf 1859683)) (lf 3309935)) (node (node (lf 9887652990688889487364) (lf 1103463281961631756) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12953460909) (lf 828744804740546580) (lf 12953460909) (lf 12953460909)) (lf 1630363545429098570) (lf 14228185140)) (node (node (lf 12416360585) (lf 1103512761730449446) (lf 12416360585) (lf 12416360585)) (node (lf 106115691372719) (lf 6493992586751244533782) (lf 106115691372719) (lf 106115691372719)) (lf 2007229) (lf 1053936881274535980)) (node (node (lf 2885984291) (lf 8559964864919107715080) (lf 2885984291) (lf 2885984291)) (node (lf 126457193447558) (lf 118759605141536) (lf 126457193447558) (lf 126457193447558)) (lf 3162411) (lf 14227669032))) (node (node (node (lf 1597587) (lf 1053958873923010624) (lf 1597587) (lf 1597587)) (node (lf 1351106279510458404) (lf 8781316788803793485836) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1603338648727339044) (lf 8560181059691454447664) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3416479)) (node (node (lf 1433759) (lf 1103489670777962516) (lf 1433759) (lf 1433759)) (node (lf 65424633159703) (lf 7231871355800711905300) (lf 65424633159703) (lf 65424633159703)) (lf 16040927409) (lf 14228185160)) (node (node (lf 10671595675) (lf 1103509465208782916) (lf 10671595675) (lf 10671595675)) (node (lf 106115557171361) (lf 972874286601994262) (lf 106115557171361) (lf 106115557171361)) (lf 3178761) (lf 1026920781068402742)) (node (node (lf 55528894275619) (lf 8191075019440519381000) (lf 55528894275619) (lf 55528894275619)) (node (lf 1663173) (lf 972870989006585892) (lf 1663173) (lf 1663173)) (lf 3522869) (lf 1116987273641361452))) (node (node (node (lf 10000375941) (lf 136354072559688) (lf 10000375941) (lf 10000375941)) (node (lf 846771849111306380) (lf 6125057699778824273932) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 108203214782563847118798918) (lf 1044946176573243466) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 100066028216374)) (node (node (lf 10403094675) (lf 1103469879971020826) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 882806691967041556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1859795) (lf 126452897726550)) (node (node (lf 846764701413228684) (lf 6493884492663606050824) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13624713411) (lf 8191246163922941165590) (lf 13624713411) (lf 13624713411)) (lf 3326223) (lf 14631469212)) (node (node (lf 1368103) (lf 8191102041038283653128) (lf 1368103) (lf 1368103)) (node (lf 14295916739) (lf 7231979450987862016036) (lf 14295916739) (lf 14295916739)) (lf 3260743) (lf 9150611975841031946284))) (node (node (node (lf 1122313) (lf 1103458883646619656) (lf 1122313) (lf 1122313)) (node (lf 11745452199) (lf 8191147079233580695564) (lf 11745452199) (lf 11745452199)) (node (lf 57731273498697) (lf 1071975471858434118) (lf 57731273498697) (lf 57731273498697)) (lf 9328721960)) (node (node (lf 10256777031044682629126) (lf 1103509462792863776) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 104466222497946) (lf 999917874464931860) (lf 104466222497946) (lf 104466222497946)) (lf 7986798647) (lf 10469408808)) (node (node (lf 12819112095) (lf 972858892499451912) (lf 12819112095) (lf 12819112095)) (node (lf 15369543813) (lf 6272631663363885400096) (lf 15369543813) (lf 15369543813)) (lf 3326235) (lf 1117019161895043174)) (node (node (lf 819750800901554310) (lf 909828288926007304) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 122610245066955) (lf 891813892429758502) (lf 122610245066955) (lf 122610245066955)) (lf 3514795) (lf 125358553464884)))) (node (node (node (node (lf 1138821) (lf 119858981945398) (lf 1138821) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 999917873659625480) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15504023779) (lf 1044936280029069354) (lf 15504023779) (lf 15504023779)) (lf 3391859)) (node (node (lf 774704907278172292) (lf 1103486371706159116) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3557187603) (lf 8559964871516177481748) (lf 3557187603) (lf 3557187603)) (lf 130857656139978) (lf 136348502523956)) (node (node (lf 14563942537) (lf 1103509463463952426) (lf 14563942537) (lf 14563942537)) (node (lf 864796144030826654) (lf 6494001593950499291158) (lf 864796144030826654) (lf 864796144030826654)) (lf 210014640652382) (lf 10469572660)) (node (node (lf 11208532131) (lf 7453178234893030866952) (lf 11208532131) (lf 11208532131)) (node (lf 57729259970569) (lf 8781532972581023940640) (lf 57729259970569) (lf 57729259970569)) (lf 3326251) (lf 136347495497768))) (node (node (node (lf 872488965) (lf 9150639008433912496192) (lf 872488965) (lf 872488965)) (node (lf 97318390292645) (lf 828744804203675660) (lf 97318390292645) (lf 97318390292645)) (node (lf 128108474179749) (lf 1071975470382039088) (lf 128108474179749) (lf 128108474179749)) (lf 3441023)) (node (node (lf 3288473613) (lf 1103472078725873686) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957927) (lf 8560036929110215540756) (lf 101717107957927) (lf 101717107957927)) (lf 974947) (lf 125351037042699)) (node (node (lf 14698143899) (lf 1103512763877933126) (lf 14698143899) (lf 14698143899)) (node (lf 869299194305052832) (lf 909828289865531414) (lf 869299194305052832) (lf 869299194305052832)) (lf 3293449) (lf 116561118724160)) (node (node (lf 55528894341157) (lf 6493992579054663139336) (lf 55528894341157) (lf 55528894341157)) (node (lf 13557596300) (lf 7305703376888051138596) (lf 13557596300) (lf 13557596300)) (lf 3309887) (lf 954868685662060588))) (node (node (node (lf 13221666949) (lf 14631469142) (lf 13221666949) (lf 13221666949)) (node (lf 3288719399) (lf 8560027917512914272268) (lf 3288719399) (lf 3288719399)) (node (lf 131407277777095) (lf 1071978769453793374) (lf 131407277777095) (lf 131407277777095)) (lf 10470088790)) (node (node (lf 1220629) (lf 134702523695130) (lf 1220629) (lf 1220629)) (node (lf 136902151184567) (lf 1071957876316946452) (lf 136902151184567) (lf 136902151184567)) (lf 2040053) (lf 125358956437604)) (node (node (lf 2214846491) (lf 7453115184498247565320) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 1071975468637208598) (lf 14161600707) (lf 14161600707)) (lf 3277077) (lf 136353670201464)) (node (node (lf 30239724216359) (lf 828755799051681800) (lf 30239724216359) (lf 30239724216359)) (node (lf 119311307530437) (lf 999917875538673700) (lf 119311307530437) (lf 119311307530437)) (lf 3490121) (lf 116561117970484))) (node (node (node (lf 9195012228) (lf 1103469878763061256) (lf 9195012228) (lf 9195012228)) (node (lf 16040452263) (lf 1044936278015803404) (lf 16040452263) (lf 16040452263)) (lf 57731273269289) (lf 125353386082344)) (node (node (lf 12282159251) (lf 134702523777060) (lf 12282159251) (lf 12282159251)) (node (lf 1548461) (lf 6051225692985136201750) (lf 1548461) (lf 1548461)) (lf 136356019617974) (lf 14631010344)) (node (node (lf 14966579355) (lf 5682272789415183171592) (lf 14966579355) (lf 14966579355)) (node (lf 47833655337027) (lf 6494001599448057430048) (lf 47833655337027) (lf 47833655337027)) (lf 3277089) (lf 105557411659816)) (node (node (lf 8486322024707295297670) (lf 1071957875511640072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 122060489244826) (lf 1044936279760633894) (lf 122060489244826) (lf 122060489244826)) (lf 3424613) (lf 128649974693940)))) (node (node (node (node (lf 1138823) (lf 8634103147273783115830) (lf 1138823) (lf 1138823)) (node (lf 11745452195) (lf 5534689831825006821388) (lf 11745452195) (lf 11745452195)) (node (lf 15772475619) (lf 891813893100847152) (lf 15772475619) (lf 15772475619)) (lf 3408249)) (node (node (lf 385055) (lf 1103509461450686476) (lf 385055) (lf 385055)) (node (lf 1466531) (lf 6272613642368306118676) (lf 1466531) (lf 1466531)) (lf 1957999) (lf 1116992772475125814)) (node (node (lf 972865490509791368) (lf 16443441336) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 175926223028256) (lf 972868789043773462) (lf 175926223028256) (lf 175926223028256)) (lf 3195139) (lf 125354795368500)) (node (node (lf 11476983971) (lf 6272613635771236352008) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 999917875270238240) (lf 1663051) (lf 1663051)) (lf 3522861) (lf 136353669906472))) (node (node (node (lf 1409392645) (lf 126458065109064) (lf 1409392645) (lf 1409392645)) (node (lf 95119232770189) (lf 8781325796003048243212) (lf 95119232770189) (lf 95119232770189)) (node (lf 1099005867796758692) (lf 999906881764573252) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 9060401163)) (node (node (lf 1204243) (lf 134702523662358) (lf 1204243) (lf 1204243)) (node (lf 105015642841255) (lf 7231889370199221420052) (lf 105015642841255) (lf 105015642841255)) (lf 1666396739890462770) (lf 136348502523976)) (node (node (lf 86322065875085) (lf 134705745428584) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294659) (lf 1071957876451164182) (lf 4765294659) (lf 4765294659)) (lf 3244301) (lf 14228357192)) (node (node (lf 125905692565667) (lf 6272640657369000624136) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989319) (lf 855785095276511268) (lf 6375989319) (lf 6375989319)) (lf 3440961) (lf 1035922479140896812))) (node (node (node (lf 73735) (lf 128657491918954) (lf 73735) (lf 73735)) (node (lf 4228243499) (lf 7305658327697637818380) (lf 4228243499) (lf 4228243499)) (node (lf 9076870068535266394310) (lf 972886384317087812) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 128653330538602)) (node (node (lf 14295408787) (lf 1103472079396962336) (lf 14295408787) (lf 14295408787)) (node (lf 12819341483) (lf 8781532965983954173972) (lf 12819341483) (lf 12819341483)) (lf 991351) (lf 136354072682616)) (node (node (lf 2080595991) (lf 5534689829625983565832) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 6493992588950267789338) (lf 1613893) (lf 1613893)) (lf 3277079) (lf 125358956576868)) (node (node (lf 56628540203047) (lf 7231916385199915925512) (lf 56628540203047) (lf 56628540203047)) (node (lf 1098995421161226388) (lf 8781415882289246978086) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293515) (lf 1053947873035026484))) (node (node (node (lf 614411) (lf 134702523547656) (lf 614411) (lf 614411)) (node (lf 35737416622121) (lf 8560172032700990390284) (lf 35737416622121) (lf 35737416622121)) (lf 66527500509225) (lf 126453166161960)) (node (node (lf 14563860629) (lf 134704671260708) (lf 14563860629) (lf 14563860629)) (node (lf 12684992669) (lf 6051252714582900473878) (lf 12684992669) (lf 12684992669)) (lf 25233924214) (lf 136349911810088)) (node (node (lf 1318945) (lf 6272568599774962565128) (lf 1318945) (lf 1318945)) (node (lf 56630687899719) (lf 972868789714862112) (lf 56630687899719) (lf 56630687899719)) (lf 3227943) (lf 128649974415400)) (node (node (lf 26940786663433) (lf 8781505937789120135176) (lf 26940786663433) (lf 26940786663433)) (node (lf 1826911) (lf 972885282792177702) (lf 1826911) (lf 1826911)) (lf 3457383) (lf 1117018059967332404))))) (node (node (node (node (node (lf 155659) (lf 119858981830710) (lf 155659) (lf 155659)) (node (lf 57727112224777) (lf 7453376393276635529224) (lf 57727112224777) (lf 57727112224777)) (node (lf 1826974) (lf 8560181054193896308774) (lf 1826974) (lf 1826974)) (lf 3539307)) (node (node (lf 1155085) (lf 1103503963624030216) (lf 1155085) (lf 1155085)) (node (lf 106114751783085) (lf 8560289126291302236172) (lf 106114751783085) (lf 106114751783085)) (lf 136355080093924) (lf 1035922481624170540)) (node (node (lf 14564139159) (lf 1103490771497566246) (lf 14564139159) (lf 14564139159)) (node (lf 12953575607) (lf 972865490508840982) (lf 12953575607) (lf 12953575607)) (lf 1121531563521933528) (lf 119858311430188)) (node (node (lf 105563922088092) (lf 7453160220494521352200) (lf 105563922088092) (lf 105563922088092)) (node (lf 13356253318) (lf 972874287273082912) (lf 13356253318) (lf 13356253318)) (lf 3424553) (lf 116561117970472))) (node (node (node (lf 1335435) (lf 1035933474257174592) (lf 1335435) (lf 1335435)) (node (lf 26941055131661) (lf 7305577262904345001996) (lf 26941055131661) (lf 26941055131661)) (node (lf 1876069) (lf 8560172052492199690288) (lf 1876069) (lf 1876069)) (lf 3539321)) (node (node (lf 1433739) (lf 1103475377126588436) (lf 1433739) (lf 1433739)) (node (lf 1499191) (lf 6272640663966070390804) (lf 1499191) (lf 1499191)) (lf 16040911023) (lf 1053947874981527616)) (node (node (lf 1270031589404983306) (lf 1103490773510832196) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 106115691389089) (lf 828759098526138390) (lf 106115691389089) (lf 106115691389089)) (lf 3318163) (lf 116560447635510)) (node (node (lf 8338730055520019054755) (lf 7305631303900850290696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15772377291) (lf 8560036937906308562980) (lf 15772377291) (lf 15772377291)) (lf 3391797) (lf 1117018059967332392))) (node (node (node (lf 10000343173) (lf 128649974693960) (lf 10000343173) (lf 10000343173)) (node (lf 103915460010125) (lf 7305631306099873546252) (lf 103915460010125) (lf 103915460010125)) (node (lf 61029808365639) (lf 999907981276201030) (lf 61029808365639) (lf 61029808365639)) (lf 94568470077484)) (node (node (lf 1812127763) (lf 1103503964563554326) (lf 1812127763) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 7453277320681902964756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 2023651) (lf 136353670062200)) (node (node (lf 103914386137229) (lf 5903588682303826657288) (lf 103914386137229) (lf 103914386137229)) (node (lf 6644359235) (lf 8560172038198548529174) (lf 6644359235) (lf 6644359235)) (lf 3244303) (lf 128653330301000)) (node (node (lf 125355399856260) (lf 7305658325498614562824) (lf 125355399856260) (lf 125355399856260)) (node (lf 5839151123) (lf 999900283352629284) (lf 5839151123) (lf 5839151123)) (lf 3162439) (lf 1117009267364134956))) (node (node (node (lf 1237127) (lf 125358956118102) (lf 1237127) (lf 1237127)) (node (lf 11879702699) (lf 7010555458514021908492) (lf 11879702699) (lf 11879702699)) (node (lf 9076870067985174806694) (lf 972888583474593862) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9328558120)) (node (node (lf 954848892909928580) (lf 1103489671583268896) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819194011) (lf 8781541973183208931348) (lf 12819194011) (lf 12819194011)) (lf 974935) (lf 1117019160485757030)) (node (node (lf 6375858207) (lf 7231790284410349322248) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182403) (lf 972886381498515482) (lf 125908377182403) (lf 125908377182403)) (lf 3244315) (lf 1053967667600113764)) (node (node (lf 100617059360931) (lf 855785093397463048) (lf 100617059360931) (lf 100617059360931)) (node (lf 12618104422856248672278) (lf 8560081975002093977638) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3490135) (lf 126450682888244)))) (node (node (node (node (lf 548883) (lf 1026937275487649846) (lf 548883) (lf 548883)) (node (lf 10920940892388331913224) (lf 8781541966586139164680) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 6913040483) (lf 1044953871946678310) (lf 6913040483) (lf 6913040483)) (lf 3342703)) (node (node (lf 10537246853) (lf 1103469879031496716) (lf 10537246853) (lf 10537246853)) (node (lf 105564995961004) (lf 7231799298206673846292) (lf 105564995961004) (lf 105564995961004)) (lf 1630363545429098538) (lf 14630838324)) (node (node (lf 14563844233) (lf 1103489672254357546) (lf 14563844233) (lf 14563844233)) (node (lf 106115691372703) (lf 7010501420816051503126) (lf 106115691372703) (lf 106115691372703)) (lf 1999036) (lf 1116987276057837612)) (node (node (lf 2886000675) (lf 8781325793804024987656) (lf 2886000675) (lf 2886000675)) (node (lf 57729259987013) (lf 1044936279357980704) (lf 57729259987013) (lf 57729259987013)) (lf 3195179) (lf 5771952168))) (node (node (node (lf 1597603) (lf 1117009268706312256) (lf 1597603) (lf 1597603)) (node (lf 1351106279510458380) (lf 5903633720499123699724) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1603336999258325028) (lf 972888581998198832) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359103)) (node (node (lf 95668115947654) (lf 134704671129620) (lf 95668115947654) (lf 95668115947654)) (node (lf 11437512784544503578662) (lf 7305658332095684329492) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1958065) (lf 9060401224)) (node (node (lf 10537361555) (lf 1103512763743715396) (lf 10537361555) (lf 10537361555)) (node (lf 106115288670369) (lf 8560081966206000955414) (lf 106115288670369) (lf 106115288670369)) (lf 3211529) (lf 1053942378832674870)) (node (node (lf 29140078370853) (lf 8560009900915381501960) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663117) (lf 828759099465662500) (lf 1663117) (lf 1663117)) (lf 3359031) (lf 7084369473998944649260))) (node (node (node (lf 11074117765) (lf 1035953265466703944) (lf 11074117765) (lf 11074117765)) (node (lf 846773498580074636) (lf 6493992581253686394892) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 108203214782563847118798886) (lf 122060287705182) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 10470088776)) (node (node (lf 10403111059) (lf 1103472078994309146) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 891813891221798932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1859763) (lf 136348502523990)) (node (node (lf 846763051944411276) (lf 828739306377019400) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14161584323) (lf 972888580253368342) (lf 14161584323) (lf 14161584323)) (lf 3178773) (lf 125358553923684)) (node (node (lf 25841275035683) (lf 8560036922513145774088) (lf 25841275035683) (lf 25841275035683)) (node (lf 14295916691) (lf 8560145024297365651492) (lf 14295916691) (lf 14295916691)) (lf 3293511) (lf 119858981683252))) (node (node (node (lf 9740061023700435124228) (lf 1103463281693196296) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12819226795) (lf 8560081960708442816524) (lf 12819226795) (lf 12819226795)) (node (lf 57731273498665) (lf 1044957173837004894) (lf 57731273498665) (lf 57731273498665)) (lf 14228185128)) (node (node (lf 10256777044239291965446) (lf 1103473179177041956) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 103366039781530) (lf 1044953870738718740) (lf 103366039781530) (lf 103366039781530)) (lf 16712130791) (lf 100066027552808)) (node (node (lf 14966595743) (lf 8191020976244990836744) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182341) (lf 6493992592248802672672) (lf 125908377182341) (lf 125908377182341)) (lf 3178785) (lf 1117021360918298730)) (node (node (lf 1035923583015338118) (lf 118759604944904) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 122610245066907) (lf 909828290939273254) (lf 122610245066907) (lf 122610245066907)) (lf 3539297) (lf 128657088397364)))) (node (node (node (node (lf 1204357) (lf 1053942375477067830) (lf 1204357) (lf 1204357)) (node (lf 11745468587) (lf 1044953869933412360) (lf 11745468587) (lf 11745468587)) (node (lf 15772459235) (lf 8560172049193664806954) (lf 15772459235) (lf 15772459235)) (lf 3506547)) (node (node (lf 253969) (lf 1103489670241091596) (lf 253969) (lf 253969)) (node (lf 1499315) (lf 8781325800401094754324) (lf 1499315) (lf 1499315)) (lf 130857656139946) (lf 136348770959412)) (node (node (lf 14564139169) (lf 134702926594110) (lf 14564139169) (lf 14564139169)) (node (lf 1581121) (lf 828753600967917590) (lf 1581121) (lf 1581121)) (lf 210014640652350) (lf 14228357172)) (node (node (lf 11476967587) (lf 8191047997842755108872) (lf 11476967587) (lf 11476967587)) (node (lf 1477237857281687620) (lf 972886381901168672) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 3391789) (lf 14631469096))) (node (node (node (lf 1409359877) (lf 14227783752) (lf 1409359877) (lf 1409359877)) (node (lf 103915728511147) (lf 7305586270103599759372) (lf 103915728511147) (lf 103915728511147)) (node (lf 1099005867797004484) (lf 118760007991358) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3473791)) (node (node (lf 2214731785) (lf 1103473178237517846) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091751) (lf 8781397857995132813332) (lf 105015777091751) (lf 105015777091751)) (lf 974899) (lf 125353654517832)) (node (node (lf 14698111123) (lf 134704671572042) (lf 14698111123) (lf 14698111123)) (node (lf 869299194036617376) (lf 118759605059606) (lf 869299194036617376) (lf 869299194036617376)) (lf 3326217) (lf 119859653607488)) (node (node (lf 55528894275589) (lf 828752500516749320) (lf 55528894275589) (lf 55528894275589)) (node (lf 5302214727) (lf 972874287541518372) (lf 5302214727) (lf 5302214727)) (lf 3350935) (lf 981890283426283564))) (node (node (node (lf 13221798021) (lf 125358553464918) (lf 13221798021) (lf 13221798021)) (node (lf 4228259887) (lf 6494001588452941152268) (lf 4228259887) (lf 4228259887)) (node (lf 135805324288199) (lf 1071984267011932264) (lf 135805324288199) (lf 135805324288199)) (lf 125354795368459)) (node (node (lf 1243022085866012676) (lf 1103486372645683226) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 16711622839) (lf 7305793440084505690132) (lf 16711622839) (lf 16711622839)) (lf 2007269) (lf 126458468032614)) (node (node (lf 2214846487) (lf 972854494452875272) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 6051252716781923729434) (lf 15235342531) (lf 15235342531)) (lf 3162391) (lf 14631010390)) (node (node (lf 56628003282983) (lf 7305676339897124077576) (lf 56628003282983) (lf 56628003282983)) (node (lf 119311307415701) (lf 1044953871812460580) (lf 119311307415701) (lf 119311307415701)) (lf 3162443) (lf 105558888153140))) (node (node (node (lf 106507) (lf 1103472077786349576) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 7305766414088694906892) (lf 16040583343) (lf 16040583343)) (lf 66527500738633) (lf 125351036780555)) (node (node (lf 12282224791) (lf 1103489671851704356) (lf 12282224791) (lf 12282224791)) (node (lf 1548445) (lf 7010456384819777716246) (lf 1548445) (lf 1548445)) (lf 2039929) (lf 125354795368488)) (node (node (lf 12819095703) (lf 5903633718300100444168) (lf 12819095703) (lf 12819095703)) (node (lf 56629748359235) (lf 828753601639006240) (lf 56629748359235) (lf 56629748359235)) (lf 3195173) (lf 14227505192)) (node (node (lf 26940786663461) (lf 7231979435594699227144) (lf 26940786663461) (lf 26940786663461)) (node (lf 122060489179290) (lf 1071957877524906022) (lf 122060489179290) (lf 122060489179290)) (lf 3457381) (lf 125358956118068)))) (node (node (node (node (lf 1204359) (lf 9150639002936354357302) (lf 1204359) (lf 1204359)) (node (lf 15772016811) (lf 5903624713299868942348) (lf 15772016811) (lf 15772016811)) (node (lf 15504007363) (lf 118759605272624) (lf 15504007363) (lf 15504007363)) (lf 3424633)) (node (node (lf 647199) (lf 1103512759985618956) (lf 647199) (lf 647199)) (node (lf 1466515) (lf 7305631310497920057364) (lf 1466515) (lf 1466515)) (lf 7449960551) (lf 105562176553024)) (node (node (lf 972878685320429716) (lf 134705745166440) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 175926222913568) (lf 8191102048734865047574) (lf 175926222913568) (lf 175926222913568)) (lf 3219847) (lf 126454307012660)) (node (node (lf 12013854883) (lf 6493974564656153624584) (lf 12013854883) (lf 12013854883)) (node (lf 1486230763019452426) (lf 6494001601647080685604) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 3178801) (lf 125351037157416))) (node (node (node (lf 4630618117) (lf 136353669906504) (lf 4630618117) (lf 4630618117)) (node (lf 103915460059277) (lf 7305604284502109274124) (lf 103915460059277) (lf 103915460059277)) (node (lf 1892455) (lf 1044942878038360132) (lf 1892455) (lf 1892455)) (lf 136348502523915)) (node (node (lf 1543675923) (lf 1103486372377247766) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 8560054943508725055508) (lf 100617327796375) (lf 100617327796375)) (lf 2023669) (lf 136348770959432)) (node (node (lf 103914386186389) (lf 1103512766159634536) (lf 103914386186389) (lf 103914386186389)) (node (lf 5033730115) (lf 7231979443291280621590) (lf 5033730115) (lf 5033730115)) (lf 3260685) (lf 10469687368)) (node (node (lf 125905692565637) (lf 6494001586253917896712) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449731143) (lf 882806693040783396) (lf 7449731143) (lf 7449731143)) (lf 3473729) (lf 116559775973420))) (node (node (node (lf 188423) (lf 136354073313400) (lf 188423) (lf 188423)) (node (lf 7449468971) (lf 7453232280287582666764) (lf 7449468971) (lf 7449468971)) (node (lf 9076870068535266394278) (lf 8560199085085080240196) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 128653330300939)) (node (node (lf 10537312389) (lf 1103473178908606496) (lf 10537312389) (lf 10537312389)) (node (lf 12819341467) (lf 7453376399873705295892) (lf 12819341467) (lf 12819341467)) (lf 8121147495) (lf 136354072715384)) (node (node (lf 4228112411) (lf 5903624711100845686792) (lf 4228112411) (lf 4228112411)) (node (lf 55530236715075) (lf 828752501724708890) (lf 55530236715075) (lf 55530236715075)) (lf 3293463) (lf 126458468204646)) (node (node (lf 88858040197222780681601030) (lf 7305703361494888349704) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1098997070629994644) (lf 828759099599880230) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3342667) (lf 14227669044))) (node (node (node (lf 1155211) (lf 1103489669972656136) (lf 1155211) (lf 1155211)) (node (lf 35737416605737) (lf 7453376395475658784780) (lf 35737416605737) (lf 35737416605737)) (lf 15638257893) (lf 136348502523944)) (node (node (lf 12416458903) (lf 1103509463061299236) (lf 12416458903) (lf 12416458903)) (node (lf 1564735) (lf 6125039690877872898070) (lf 1564735) (lf 1564735)) (lf 136905775456473) (lf 94568469397548)) (node (node (lf 1297071879269629968) (lf 6493929528659879837704) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 98530627489893313900199942) (lf 8191102054232423186464) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3260711) (lf 136347495333928)) (node (node (lf 57727649128487) (lf 7305793433487435923464) (lf 57727649128487) (lf 57727649128487)) (node (lf 778327) (lf 8560172046994641551398) (lf 778327) (lf 778327)) (lf 3359083) (lf 1053968763756265524))))))
set_option maxRecDepth 524288 in
private def p18946 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2320e5c06103950e2603583888c33055c669461784ae339a30ac06319f9184e1dc8ce88c2301dc68b460f82ae34ea306c06b015d182e0ab86148c13055c692460580ee34c22fac053038101be02e806e80e70174039407180ba01c20efc06103bd085603d8214825701e4095438180c60e02044c07701110dfe031837e870b018c1c2438380c60e0a094c0790251078e03081e283cb01840f241e180c20782076c05f01d903be02f80ee81d7017c075439f80fa0e7a045c07701150e8603e83a08bcb18842f245b18c4216c22c3c6210b0d17b631085f48b2f18b42cb45218c3214822a9c6190aa5150e31485428a3718a428d45d78c5218222e1c6290bad17062e185c08b5b170c2d6459d8b8616722c5c5c30b1517ae2f685ea8bcf17b42f345d58bda17522ffc6110c0917f630885fc8ba718442e945f78c2217da291c6310a4517ee31885fe8bd318c42fd45b78b6e183a2f0c5e90c190f2630583c88aeb182c2ba451d8c5614722e2c62b0b8915de3158576897b185c25e45238c2612f21e4c5e10791004629180108a431484008451d8a3a004228dc51b002133360308ccc99bb031c02f8cdc824b05540924ca18106328264ec083193910e626b843883db01a40f641f580d207d20f8c06903e107be03481ee83e701a40f942238106088a283c4d50a0d0f6e26c83da81f3019c07c409580fe025221ec4d7087910ee26b843a87bf13641ef43d989b20f621eec4d907b9142626a850881a302040684139810204e21c5c06b071532962778ca49a8b0d4c64b4c7580d231d26a1c2250381049603c80c10249166e308859a99f702e467d4d4185f209222adc5910c32156c689c15f00c20aac689438d80d60e3269fc16f080d34f617a82ec8b6b17a42da45df8b6e177a2b1c6290ac534ee05f80ea99e706cc641454984e212a2051c549014533be0598cf28acf01842b340758042006403a408d99de02322aac60b0aa934e604080ae9a6f147c2964d35875e092a666c25b199934ce2e485d98c561762697c2671a5d168e05185a301d9343e0348d0e99af0aac66b4d31806a0232697c083015d34b613b80ae9a57020c13880ae8a9b1534051461580ba03b22a1c5430145072e0e581e08b0318b430a84bc8a8315042c04d2980ba07e401c806e9a4f0a3419a4d25816e07f412a8cd69a47017401d839500e1339e18c828499af017467385e90b02077c006800319ad339e02e85350abe339a2b3c0c702ba01ec15581251a26337c2b341278022028c093851c8b2717a42c94d218386071c0cb824a8ba316dc2e84cef99de028a68fc04f047a34760cb81c08a8b15140514d1b9a0a0c7a68cc28d049533fe0298cfe9a2f0174058808900e23456298853c9a27031c0754d1181260932109c07b0425343e13480ae9a1b09fc18f4d0b80ca011c03a438780d60d2c1c34d098b2615062f485409a0f090c1474cf780fe090c67b4d058c3e16f22c4c6110b1113ee26e84fa9a07127422f4cbb893a12ca30fc6210c3d152e2a580a28a33139c1ff85188c5f18c43178cba9a0300546474cff832a0702664c0a519911636314858c99fb063c22581e48afb18642be45318c3214c267dc06103fa33ea078c05f0146168c0784ce5854232e665c84fa8a7714ec672828299f700dc0374cf98c5614ea2cfc59f050533de027809499eb15ec2c7c62b0b1d33ae0308cea99e70554678c0a3011633be2a186290a71011603f80450129151e2a380a28b9718642e54ced8b0217a42e74ceb831e0782674c34307c60e12673c06f000203aa024c049191d339631585a099c702140574ce18b46028a292c5250145337e30c855a8b47156c30c85468a4b14942a445278a4e168a2abc6290aad336e02f8cda99a7017c01c80b7199701bc0518ccb0a5915a630585688abb019402280748a4b14942ae80ea8af3334c2bc4cdd82ba03aa2e3c6290af1159631585648a3f18a42e341278c561512002c1270aca15a428f85250a8a176c0518005073d336e06380a30a8a147c2b2812699b31574305857e99af03ac0378cd58aae334e314852c8aa318ac2a843ab810a0eaa668c5270b01333e31986018c5a18020e5c5810146149c2a541c3838600640e54ccd831e077a2cfc0a30b3e332e31485429993013404a4cc789ba145c662cc7d09f1330e00d802f038133060258c8e8b6709dc254452b8a5616ca0cfc19f0342134a65fc4d90a1d32f626f847109f132ee26e8518997318742d3c62d0b4d14a630f85290b7a0c6a65bc27b063532d6275837d07c9142e26a82d70a15329626a8ca49967066c0184cb182f6101a657c4e90a3116e62dc85af8c6216ba656c2f70a1d32ae17b8ca989aa143a653c62f0c621692652c4830a0d178e31885e299470bac176829d044516a631085a885170a2c0574ca1834a09c41114c9f8982321264ec26d044510de26b843699370bac1778083032e09bc1114c9985ea0bba22bc5cd08a7182c2ae43898712114c22b84d2833706640cd84d2992f01ac1c34c958152061a649c0ad030d3246035834b0711323e0328074991b05bc2024c8b8986322617e850e990f130c642c2fb0a1d320e27d842d190318742f9c62d0be531fe28b8c7d8c3631ee318862e81a3034409c4c7989c613f21e7c3cd079e00c263bc4fd096e0a8263ac19d04da07d2639c1d90419) (ReplayFast.packedGroup 6 0x385e6b88e169c7f16dc00583849c7b051c04a45dd80d601a45f682010bba12c4624413f803e004c09f80e69c770f5c1f54e39886a13aa71bc077006a022c29e85390a62337c2a1806f03aa03aa71ac3f3027138ce287814501162a021f2c4bb096e0f92718c3a7092938be122828e9c5b16c41f54d339a660e7a715c343073d376e0ae8dda9c531874713c5a7054138960da84308aa7022c2a980d89c470194033898102ba055c4c989a102763252710c26304aa27d425689d89adb01ac032847506fa283219cc2f9051a0ce216ac4f105aa14226a5c2931a95316e19e8d6c98ab01ac0348065138e2e8c1018be28b631a842d84c479bf20a82356c06b00ca28642258a088b631ab416c85b100d230340338b5113f21ab405580a905ae311c33482ab062a316a623c20103fa31bc2588c3093f3019450a46ad8b62313c350c0a9080d1a6e033806513160aac4fc45b18b6214140548069080e2fcc2d8869b0152101c282806b0956311c2258c548d3716c41f484830d8516c605580a907d21ab416c82d70cde0c5434d80650d421a3418185b08d5b02a42038e2107d2142427786c10d5a0df436146ad87d21ab2710c06b188d16c614984e9195e18cc31a85a70b620a8415781f903f627ea70fc1f713c5387617e8093049d36ee17e8dba9c37169c1514e1983fe26d270bc06900ca27045ef8203174135c60fe81f9175d342603580690bc3105423145dd80d601944f581fd183913ae0098021038d12f627584bd1969173e2868d70860b056418245b784aa173a0e5c2550395165626684d1034d164e17a82ea8b07062c13181e08ad7096405a85468503067c0f6400d874212842f085dc8007089c001812b0002003414040038ad615a42c9853f0426000c044454b995a0252140c2531a11079612d81e4842b018c225807d0916063c10a81e10a96160a10ac281042a16542a5c5b709410a06140854b094136f61798dbc9c2b0bcc2874e13882210aa708c16d1b91383e1d383b49c1b0bf4049824a988331044fa83911895382e4e08beb07222fb2704c5f90b160832703cbdb17de122c5fb4e0583b22fd21f3c5e307cd380e042808107ed380627785089bff029c6fec02703d937ee2168df98bee16aa68cc2f91a3137de14982a28a9717842a54df589ae143a348c691035e06d433c46918cce06c43484df3882210b26f8c08501020f2c1fc4b5b802a009c0e04af596b60aac57a4def814a009407c4d719ae209326f6c24d1bd7005401381c69a3301fc0418d188a5713f429586269bd300d40388d150c090cce0c283329bcf09b40ce81ee9bcb0e5410384290f21378e6918cd501d537861348de0834b068c0d284d29bc306540f7451b80c2062c28d4ddf865e0a3a6eec3bb0686112c1c24ddb818e168a6ecc07d0772150a6ebc0b50176251a6eac489044531de18e85bb0b7a169c30f8c768c5f18bc30d4dd3990213e2217c411085d37466e480af01020bba55bc25504b22ada684c227011234241094dcf82ba357a6e6c0b1006a022a6e5cbe5182202e41dd85a29b93020c13780ae9b8f147429745a380be168a114c18d0452084a6e2c41f09e6134a6e1c3bf08820e026e0c171019e03e2670c15719c203ba6dfc5a90b7936f6183829705d136ee04981509b73103c2164db78bd217c26dac47909f136ce27884850a1136c617f85189b5f09bc18a4dad87960f626d5c353071936a62f686029b4f141c26384389b4b0bd465f4da382620fe26d0c3cb07b9367e0498131029d36761e5836907b90ac614983030561366e30e8d8e9b330da421d4d97874e0fca6cac61f1b1d364e09883f49b23106c0184d8f89ba13f26c6c61d09f9362e07283dc9b13106c20c80309b0f0f2c1f94d85851202ba6c1c2f50a1d3416682831c9b0303841ed42318b3a08c26bfc2df0a1d35f610d84969af7105c21c4d7984360ba26bbc1970445334603e807b16852d9630f86029687104424845cf80c2173c2e58cd10013151c00481e095f701f41dd854295ef005c0e0416780a6071a0b0c16702ba05820b3c16715ee05945b2416782c6057c0b38afa82c305840af8b429aeb05bc0574d73807a017c05980890c1e155c29c4b2f965e0e4c595430584ae0c641824d7189ae071a6b7c41d092935b601d8391070234dc0384d6b98560e4461249a99ad626a40588a489ad702dc059895481a30fbc068419b89a6066c01884190391344e0b182ab01d53366315857a86af0d5c1aa84d283bf0aac6898cd903bd35a61358d6782da02ba6b2c5690a7e022a2bcc18b1a5215e40ef4d638656143a6b0c417086d356618a82f71ab1357e063812a82ef019c0bb80ae9abb09142874d5b862a356614b82ee9a5b05ec6964d57867a0dfa6aac0cb01f1354e0bb80671a5935461a883709a9f105c24d45538aa614f26a6c55101b1153e29e808a81af153c2b780d702fe352e15085a70b760c6a6a4ccd903c9091e123850e9a8f0a9c16d455581b215540084d3b80420702698c5230b493496441850e9a2f09dc18a45e7886a0dc225ec5e7097933f60448ced8a7a14c40374ce986960dc21a8c351069e134a673c06f19b7335466e4cd385420abc318c5af0b4918b6297862b99f2022a2bfc1450a1d0b3e666857f08a63372163c2c709960b3a314cced070118860b08cda800b01f4002408d80ee)) (q (ReplayFast.packedGroup 6 0x2e40fe82550a86168c296800100dd18fe03480670c7e0e4c6198c0f0b6e2d4a31fc06b00d2019c02d8c2b1696300c51480b902ca07f412a83ad0766319c5408dd9006a14b403745f581e201ac1a380c900d2019c6228b3717e2307c2dbc3e303fa19c2078c06513de17d41a380c900d601a4033806500b62784504898913960ef40b283e301e2285c1c7844503fe280c1d683b31422255c30980b50b6d03c631e806500d2272c033898900d6282402d84690956042450c86ad13561b3405d8ca501e21b3a2fac06512d90d1e032834712da0d1c2fa839309622bba2fac06b15c10d1e064834700d628b4511806b00d2019c01085f5021212c425784610c7e0e4c6078b5318e20f8c22586cc8c7f01ac034806714520eb45e88b971696300c6368c670782098c0fc863e945b01ac03284b1095e2824034806b08c2019c032898913961ab41f186cc945331741ca8c6a868f01ac2878345068e12c4498839107263182511c4b11885288622585828453096c11449f5868a24aa4b7c25b19d517d612085f48af307e42bc48ad8d4202e403580691746297401c86e1845633f2350c27b03fa315231dc16319ad175631784fa86f709540c5822b06f515f60098e3c86f70234044837b0a7a15f40f0434780ca22120e5c1f703950d16011801309b2135c1b842ad82620a5c17541bb93e60e3c4f4419380ee01f44a083b112d506460c981910a4503c622582630a8e172c1c2800f068e0d1407882ad055213e4291861a8193019406481bb0d4225ba005c06700ca25740ab806912c201ac4b4805b096212ac4b18973156e02ec1df844b000e0e14005800f0b45001e2e685cb08a6151c00380ec88cb11142ea86e6837703240358065037627ac0888a08837703240dd806900ca18ec4e089b708ca27cc25589f5089622b423f84ea8c77032403281110d422852232c065019227bc2d8838f1c7627a20ddc0c90376019423289ef02162682232c111021226aa0ddc0c90b6201940dd846513e6044450b4465835218ec0fd84650cfe11dc33a868d882a10e231dc06900ca272c08889c088cb111423245d588e211dc370457b9c3e273a232c1fb0cf506ee06484ab096206ec088839b80d2019c03289c1130227d44ec818b02ae0efc22581f7017618ec0e541bb819212c40dd806900ca272c4f081f70cdd06ee23485b101c206ec1ae866109f60e6c215c5d50c4906ee054806507b20f2c2018a148287136470a40c988ca032408881428193288423484650042288c1c880c909f6187431285f30b4e17ac20581bb0352059c152868f1b5a1a320ddc46900d2112425584b10d2a06ec152868d01c2192a0ddc0b700d2019c02d803903762ff46088b1d075a09640ab806f18122bec29641bb83762d145aa83ad077e112c5a7858306860e7c2ec857a8377062c12a8039016e182403782a90a5a14bc15185c70aee06ec0f0840f08551a56034806717ca309461a8b2d176e0eb41df8263185e18fe03e86188193288c1c88a2108ca050c2d8806900421a5437380c9145218fc0b3c43502cd28a62558c628d2b01a4010847f02ce18fe33f8449889207e410184b117c911265d281fd09622eda064c3bf093a16c431f839100d20df4225844708922ff425883ad17ca302412c869500d22f9405c8067163a016c0848b7d02ae33846e58293019234c41514a23944216c40358069180612c461581fd0cfe01ac0348c03096230ac0338b4b126211a427d861d0c4a169c2f5840b0c120aa428782a305ee192a510c465028601ac5108a23145204440848b969453044405b839500d601a46018c5d04020ecc5408035144b18b40374a2380d604446354a218286119408883930d4231ba456c6c301c21962232c8ad08ca0e4c3508af0943f016c0ab8cca9353169c1524465815201ac2038ae288c311942638460915b16c4456846900d612c45628069155e07f44d44a1d875e289a4d4c67f09f6188c2e9839706ba19bc6d08672915b0e442cf85a18046004c26c84d706e222b22cfc4b1095601a400980210b422ab456e8ac3077e26a456c83af0a1e385451282f705ea01dc64a859f0456070455249a980d22ab42258263077e02ac0108343001a12242458abd1b06088a2d0c4b1075a0ecc4d4850e8b3f019c02d80b903fa09542cf82830b4233e43028a1f02ae28724d4c0a900d2019c02d82f705ea0bcc0c389a915362aa45448ab1144202dc0ab8ab700fa0edc01a808d19de089c54c82e5154d26a6033805b13522a5c5658aa315d628b405c81fd04aa055c03e83b7006a332a4d4c06700ca016c1df8a2313522a845498ac71452055c0fe8077006a2aea511c44b04c60efc055806700b6008403e8343001a122424582231516288c55c8a9d006a02c40fe8157157701bc298856a828702ac03580690042050c56788a915560e441c98acd15a60eb42558ad10a1e2b541db834304c6112c006848909162aec17a8222828730f408580a9123a143c0a182f3030d310e622839318a130f60338065024216c403583eb07ae30f461fcc3f072a0e446244c3f98760e4c61f4c3d80d212c461e85dd0722390261ec06500d612ac62080a91666101c61e4b3380d601a4033805b072200ec5f68b331716098c05b815700de14b42978afb19f2310c1d7808b14e139065f581fd1835179e01180130bcd) (ReplayFast.packedGroup 6 0x2ac6ef439980d60d144998395124d0566003800100d605645c58399170a153c03588e90855153e0358037148e02c42a7806b148e02c40348b7b006e14c4037820109622e6a1ccc00102b2001c0358067160a02fc0348b7b073233ea06cc03701b113ae05f8399806e3534297425b8002035403380650235091e0098141073105660358067048e055c0aa815915f22d0416f824702ae019c03588c30a1d091e123825a897b337c05f860f03a214821a4c4491a2a33ea12dc06b0a1e136426a83eb1261091e003800100d601a40098021048e096c258834917c622b417a81c0869312c40358067097a17740fe81f90b6e29ac595834909d6089417c84851a8e35ca25ec0b7006e01ac037852d0a5e14d42b18cf90a4e1124535861714ee0b7c2ba425b848e001c00080b7006e01ac034825b072a2a0c6038449097a33b212dc247000e000405b803700d601a4033825b1636297405f855284b7091c0038001016e00dc03584bd00de14b4297856319f211242d08a7b075a096a2d0c06b05ca15d60928a3e897b01ac2ee81fd03f208041a48c2d04822f4a1a4c50d00d6167c2be8bb484b702dc01b806b00ce016c037852d0a5e155c2e38cf9089228dc53f8a63017e182c307825b0ad633ac1548dd9078a0d2425e4247800e000405b80370b4214cc2ba817f062e174c12382f70c81091e28682470b6d174e0558e2e8b6f1a840358c5503f22ed22d0c50d015601bc2ee82470b42358c71745a18d4201ac62a8d291769167e0098d3a8afb02ac6b1828e87330bd404a400780ca01ac0338985000227ac0038399134e055c05f80ed0abe149c2ac806500d6269c2be859f007a01044a983b313fd167e67c806500d6019c4c280bf00d2271c02d844912a60ecc4ff83af0b3e281c4eb833f0ad5167e0098095044a01a40358065138e167c11c89b913be07dc12a80bb0505167e009823d847a02522bec06500d62204656456b80f6063c28e454d807a1126059808a873301ac03281171411091e0098021048e070210ac03d019302cc2a9400780ca01ac4f588811412001c23485050732174c311850f09f60bdc330400780ca01ac5048a0d000e0fac0648214872f10dc11fc4cd07b9085633f847708e219d433d80f186d20e6a064c06b00ca283403489c708fa35b40ff86e713be002e2578460800f0ffc2d8400180d6019406480f1000e000410a839700ca002c08889668017002c032838f022225c2005c06700ca045c088895d12be0f8c00542158002001c064806b00d2019c032805b10fa25944f589c1130227a41de81bb02ca0f8c19e84ab0962388462089d908960e142e88449129e0ebc28789ed0afa085411f89d4889301dc12a80b50a990e5e0888968800303c4035806900020e5c5f68111155d0e5e00080f1072e1124035811702222a7a224c00101e201ac567810b17150e5e224803b072a000400380f1019201ac0be8397187e17742558b3318950e5e0ad80b700d6016c0888ae5072e12ac2588ae7158a0f040fe806f0a5a37642a18adf00ee2872281c2ab0c1112b61158088889301ac0038001187603c40888ad68737105421b4001872203241de800701e201ac034806500b60e6c0b283e3089230fc5f584ab0962310460d844b017207f471f8000889303c40038391072604442d0859f15b50e6e0338b3102222a3a09fc4b11835001e00380f1022204fa0c9c06700ca056c0b28976827f019409f834506ba0324033819307c625741c9859f1529064e064813f068a0d740c983930b3e0e6a215c0ab1ac63574147439b83260ef4034806700b62ad454a83ad076605945748a2b00fa0d0c1cd8ddd15e612bc0008ac8873702c403e8069156a02ac02d80210b92172c2ec8cf90a8e0e84302825b091208941118abe832701941de806900ce016c4ae896103260eb41d9816512d625041a1839b089225c21cdc06500d2258402d84ab096225cc4b18ddd0b9615aa1cbc06900d62abc12a8263158a12b457343478152007c0eec2f7027104fe07880c907fa001c0358111075a2b7c1dc813f07aa0fcc1f4836906ba1b4c36e847709f610ac1cb413f80ca01ac08889690766289c058803500ee008c009837107d614142818d0900ca01ac4b48069155e1414572820100ce2a4408b82d7153e19ec33481dd143d001e1a280c900d60d1c1d68007159e04fc032806b13d617741fe83f70ce5001e1a3806501e20324003896500ca0eb44f685b713e6179c08584ab096226dc1cd89a08b6f0d0c0328067130201a44e083bd00b611262228d330c250dee2ec839e827f04fc287400781920ef41d983ad00d2019c02d839306f6313459d8bf514ea01f40b283e30162001c0008c20800f01a45fa806716760eb4626805b095e315c13180071bb90dee1a385e70962385c337434780ca03c4064806b00d2019c1eb8965159e2a34555839315a612c42db8ac082cf138427e40f1868e032407885f500d601a4033863f0956059c61589311696300c63680b903fa095428781650782335c62c82dd05be30645b3807b0c41059e31f84ab072227d42cf81090ce20dec1de806900ce008458e8bfd18222df41f1816704b218f4224861917490dee05c839100ce016c01081fd0b6e2c1c5a2815b02ce0ecc5888a3900720dea338c39100d601a40108d6b170e059c22486948003))) (q (q (ReplayFast.packedGroup 6 0x12c406b850f00ca035c17a857c81af22241c7887e8013051406c8117000e00041c883930012035c1d98b93024e12c45c1412780d20ecc5bc88e700b602e467d82550a5a12ac1d7850f172a2e441238afb02ba2d6206bc009000e0e4c1c88001006e051406c811700d2035c5c08b79148638e40588b6b09622dd410186e081af002400383930722000401b814501b2045c05f80d7024e12c45c941278726045c02d83450962292c058815916e6143c120857c81af00240a280d9022e001c00080d7024e02c405c8a44824f0eb408b8127072600dc05f805b148a2e240ac8e3916dd049e1c98037017e33ec29681271496292471c807d0686146c520412799f614bc67c80370115035e004800707260e44000814501b2045c05f8b931706141467d81fd0a5a155c0e7867e801302dc00383930722000401b814501b202ac02d802103a2002409383b3075e035c25884af125a317c632850f076e0d0c2258263001a0914244848b0446305a06bc3af0766055c00080bf000e016c6138c23095601f41db83431852098c29285450a860aac154851d0316035a093c05b001202dc1c98391006e02fc0ea81db14d2049c0ac8bb283b7055c05b80bf096212bc53e8c65077e38da0eac05b001202dc1c98037068a07542ac845319f214cc2248d2903b612c4287857d048229520edca6f1c72293a0eac3ad068a016c0048393017e02a4141860b1a2616c41ba837907d604fc1ea81d508060fe428781db05be299a0edc4b105be29e20eaca87096229b20e8c00707260e4400080d902ae02dc01b80bf00d207440ea81db0aa629820edc3ad068a055c05b8037017e01a425584b10a1e0a140ed855314ad076e034825b03c2076a142c3bf076e302a12dc07700fa297a0f0c06904ae09641298bf905ba2f720edc0b7006e01a402d85450a8e33e429884491c7201bc1018a4c83ab01a402d8bff14b612ac2588077089230045f08539077e09642a141d182ae02dc01b80bf00d2016c1d983af17fe24145fd84ab085601f41db8c0117c209640ddcd4d0a8900260ab80b7017e33ec0fe82550a5a14c42ab85c70c160df41bc8008824f01dc05b803700b6004c01084eb00de049c2ac8cf91a860222093c157016e00dc05f860f0c1607540e8837506f2049a0acc0770316056469483751b8d05660c581f900ee02c4694852d0aae171c28d80ed06ee02740f04145800205140038037017e056400381bb028a000406c80d500ce01942d8811d02fa102c2f785c103b60e444fa850e83b705f4054832d0d52061c17e86891a1a19fa0e7c2831a2617520ddc001028a001c1c98037017e0354033806509f60474312817d0bd6102c0acc2831a9a15620a2c00101aa019c032811d00ca221406c8145065a143a0a2c0650152061c4428cac81b303640ac81450ac21744003806513d20cf40dd8067130201a44e080a900d612ac62083bf08960e141f1840713e10516003806500d6056406c81bb04b612ac62083bf0962276403489c11c42019c4c08001017e344c4f389e9008221f402d8145129e01dc05a850f0646388c67841458a1e05141918c9482b30004032806701b2260405f8069138221f400383b3129e00f41d689ed076e0d0c0e785591a2605644f3815d1afe264a0e7c07700d201944e080ab00b600842ec8cf90a3a15ac1d0818b13aa12244db8223044a08d404480b513b1056606c806500b6000403489c100ce260443e83b3129e001c1d689ed076e0d0c09f89a1017e344c07689e707c627bc4f885b1191a0fac1e58d7f07f104fe01e8077017e055c22480b30a7a14e466f85210a86076c07540d9800e01ac1c980d9016204fc61f83b314e904fe06c80b90162001c1c884b118360ecc53240d980020364003839100d601a40ac8c3f17d633ec09f4159800200dc06c806f02b212c471c8e1682b30d14003839302b20eb46264159800e0e4c06c800100d22fd467d8c211a522f240338b3b017e00dc037805b00fa0edc1a181590ab2344c61c81cf171e183c0ab84bd03aa151a0e7c0ab01520ca40c38c89051d05660338b3b00d22fd4055805b0a3a15ac0e881cf182a149411a815702c60a3c5c78329187103660038393000200dc055806b00d2019c02d80210a5a14bc2e18cf901b230fc5fa8b3b017e0eb41d98c4d14ea0edc1a183a1011215ac24482250446305206cc1590a5e33e429685d7000200dc00380ab00d2019c01083b301b22c5c51a84ab075a12c459e8089166a2c9c1df844b04b2128424582250912088c59140d98a5e154400080bf01b10a0e0b283e301d90566003839100d22fac29a85270a5a175c2e380ab00d6019401084ab0962310460d83bf089609640fe828319d612841128dd51825001e00080a900d601a4003803702b20c9c48d8bed073230fc25585dd0962312c60e8259017233ec297853519f2149c1428317030e143c045814514e10e660008327000e00dc03583b314e217740588a24864f0564003806b0732153c615854f064e000400383b300d62a040358069180633ec2978cf91b99153e08b8158864f056400380010732153c193806b022e35ac05c806b00d2019c5a58c0318b207f412a863a8a9f0e6401b806b00d2045c6b580b91262300c67d852f19f201ac7198c948733153c25883988aeb09042cf454f865e02a4287818705fa) (ReplayFast.packedGroup 6 0x14122dac0010d75168606a82a28b3f09ec18f45839a3613f228bc4e90606145a2bec61f1b6a1de22bac2fd1be915ce16580cf82e2033c09c456b86061f422afc481082a15421cdc48107351546277845c8a9f0ffc42a454b935218722a1cc7b0a31150663d83488a7711e467943a58efa1ffc3e883a5100114d600d81c68247048c09045278262322c1fa45258c5e13f228ec4850871028605085188a3718dc28c45059a0a31e2275c51918fa31e225ec1bf087512b6222812689430004345448989ba320a232c0010c9d11261f5811c885709c4259442382d2061a201c217026a02ba1eac2db123900361dd800c8007095c00140f982f203e21d2c4731c09077e13081de84ab133c12a439985ee367a1bcc25d04250dde12f861486eb018c3094351806a1842011c17500450d261818cae868f05ec68b434582de061a197c05f0c1d0cb6058860481a305d4068423180ee01ec32f86490462195a194c131064f0fd426882ee837704c40dd4305832a07b2118ccd1036a08c430342a9852e0b22142c46f036236e2131c26903e5096e0158017038d095617582f105ea3282123c32f030d09160ca81f084832d9427e41e5899e118a0edccd500e1048e6aa812283ab063c0f241cf80a6039a0e5c4f3082a117202dc03500b507160cb81c483770f2c1fa419389a60d4409fc4210061049e26e8cc50a29036618a82f305dd035e0ce8c9c80b702c467e402387e21012004c423074a1252003c00700121bfc0d98708801306bc0d8871c800f1bac37b81b50dd9001610d8248800301a40338001000e00240028023006e0e441c98b1d168a2d4c1d984b114722cb405881fd09562d542258e39162212b42a085828047019c0328988800b0014004800700460e4409f850e80470024002806500ce21c4287400580120364003800100d2019c032811700460d741c88041071e25ec4bb898d096212ac4bf898f017609541df805b048e0ebc4ba898701820554002405b80ca019c034897b096225fc12a89770176035c02d8943076a33bc093897503260d1c1f8898a8047036408b806700ca00240038001004625dc4c183b3075a250c4c3803d076e0d0c22481598a7205162e1839e80470e4c01b806700d2045c0a283b302b22bfc5848a2f096238e40588b0115fa080c11582550045056603383b3072600dc0358069016e056451d8b21089214f42988d2919f62c4c2ba8b2e82b3019c1d98069096238e42558159037607e41018b14837702dc01b806900ce01bc296852f0b8e33e42248a33144228f20acc03700d2019c5188b0b06922c320a2c067022e01a45818b19168e02dc25884ab16522d240fe825519f6112c29685350b8e149c6758617164a0b7459f413f80ce0d14460412780ca019c034897b00b612c44bf82550a8a33e4256808912f208942cf40d780ce019403d807912fa0b944ba40c98a2a028663e84fc8137062c0e540238a7612b2004c14500020364003800901360284011409f8a5213ea011c11701ae008c009837107d204fc05f806900ca00f406480870152019402d809f02b206ec4cf8dd7024e059420389ac837701ac0348065096212bc4d7846108c9056612a8263133e12bc4d840d782b20d1408b806b00d2019402d8369037612c4257850f08c2035c04f89af088a1b0a06bc06900d6118403289cf13a2110406b41bb807a02fc034806503760326064899a8377021c032805b013e267c6eb8255024e0594716412780b600f403b80bf0c56049a04fc03d00ee02fc0ab80b3013e11220acc117027f02fc034806500b60ecc4aa8947129201f41db834302ae04fc4a680bb04aa0dec093413f80ca01a41d98949068a01ac2588959095e143c222846101af0bdc32c40a1875a026a04fc53d19f2337c09380ed01420dd409f409b8012051406c8117000202fc003806900ca016c06b81cf03aa027c0ab83af013627144ee895104aa02ec2a68cf9024d026e1d78157017e019402d833d00820e3c0ac80a101360efc0938cf908922564255895a82b30ebc0ab806900ca016c0ac8949129a095405d81ba82b3055c034806500b602cc09f81bb139e26fc12c8284813f027c03289a500820e3c0328875135e143c25583af13620efc16f81da813f02fc0328159067a0e3c120809f077e0de4076855f0b6a096c1548245135e12ac4d842a980ca278c25589e4848b01a40328245139e0a1625589d084b701944fd84ab13f90916155830482b302fc034806500b627144d289dd13ee09540ab80bb06320562120c0bf00d2019402d80410482266c4cf89a304aa058c68982ab0a4a15646eb851d0ad6062c4ce8d1f1331090602080bf00d2019402d81570482276c4df8d13055609842ac85250a3a15ac059818b13a6253468f89b48483055c05f806900ca016c05d824113860c6412b815982b205fa120c0bb02ae02fc054805b04aa149412083e3080e1a6a0eac1d5076a143400982f50a9509060ab80bb0b4507860e0843a83ab07540a241db80ca01a402d899b133e26446eb825502ba06ea0eac50f03a3136426a83ea839f07440e7807d00ca0ebc69241d1839e01dc032886d0a1d073e03c807700f601940e7894505ca252a0e7c07900fa019412383af1329049e2ac81270a8906ee05f81ba82b315cc2b78cdf0a86049e1bc80ec81af002406c800700ca)) (q (ReplayFast.packedGroup 6 0xa7414f8030834f106c0d345b587560ed2133c267044508be1e184bb045d16860d782a08b33325c231454b815a05ec651454189ae32b2117c5a107b9021e17b85990b7a0c6c18f82ff02fa0ba40a88211010e08ba27ac0d502fa052a201c1af0c410e9627d8c830c3a12e4713434d896e311a0c9c54b09f502460c980c301220d343b041bb8a82186a048c0c30376064c3908091018606ec0c984d91b0617b43b3870d036a0fa43a38ca51b561dac3ac81c306fa2f42048c0c30796064c0dd8da5075a0f7406a8091036e1c843b3870d08061dba048c0c307960eb41ee819303760fd42da8085026a02bc30483a30c2e136404880e3022203f40188d830bce13d40cf84870bae0e922f3c1e706220b1a2ebc76b0ece1c343b78747081e13940da852081230f2c1ee83f50b6a04d4057861709b202440718031053a106c10e84d3086e10ec27a84ab096233fc18882788327064c06185d707560d642f345d78186064c1d685d685530b5c154460b86061462285c4f107d2142a2ebc3cb0bad180e24184a708c209a613484b28bdb0f2c1b485d68327030c26c8cad03250686279842109a5064e0d081930ec516a60da81b30ee5164626c8cac88cb133426484648343030c0c9834d034109be17782eb04de088a0d0c1a103261c6a201c4dd036a17d20d0c1a10186064c26c8cad0805160623b87848a4311dc64144038822137429d86f48343064c0618da503420d361a684030a3703841ee434d869a0eaa232c1e908cd10be27e83dd0c3a035470d41a183421d72201c3cd07550d7e26782e88327030c26c8e15032508c606a8df6832708c406181bb0e46030c1188193079606ec1fa83a30c2e02141af866101210d7e0dd873b07960da41ee80d503760e740db876d0e1e100c28d85bb0812197a118c19301860f2c1fa8617037602141ce83a304620d7c1b483cb07ba03540dd8d9b080706dc2d38601054a182c38581af0df10d7e232809084630da40db81bb073a1c5438f86711979024609a82f5080602420dbc41508fe10da0c9c0c3037616040c98723046206ec1ce83cb0e1e06d4208835f091a06dc301435f874602140dd849f0eda1c3c0da873b0c2e0f2c31e86330cc213643ad83ff06921cc414b84f309a61084018836b01c60f72151cd4508c108c60dd8768836f16a42f6842e8327160431f80c3037608c41ce81931b3610441e585f30b4e180431e8b43091a06b40da81b704be1914381821308ee1644709835d06be0f7429080d5052a0a8a0c9cd8f0376119430e80070c02169c30b81bb07961364042839d054a188415080d50e5a0a441ee836b0c16064c3b2463d879617cc2d3842f885e18f4152463f818606ec38a871d08ee1c74208863e8c7b0d7406a83dc8c270a5c18882e88b033694061409b8176026a293c30318f2141430d840918f632ba0c9c4f30325030e29380c310b9149e29380c309aa32b43a645298a5213e2293c0c30a4e135c1d58d8303c1149e29380c30b02179442f4607852e0bc22ffc3031a95179620884dd107211dc64181b30f2d161e6e98e128b03030c42d455384f618f2293c0c30fd5146e3058ccf076114562f685bc87cb015c1b843b1893e139428a4327852616046c64241897e130422e419b8272066a0d0c1e10755066e30982ec8187185c1d183270342135c1d88e150e7a1d4c38b8735018609043aa40c38ea61c1438b865309ae0e8c042839d090a19fc0d483ad086e0e6c26684cf098e1d440cd860b0066180c30386f30b52161c2e0859d04fe11d411982a50542083c18f80c3016e154a120c653010a0e7426e84fd0c3a169c300860b0ea2105423f8619086e06a41b68621054200c439384b9032a19ba0d0c327073a146c12085270e0a1d4c3a781b50e7a0e742ff84110e9635141ff81a10c0616a42f685e5054210b4217838f07c90686305848d0ea2127427784b308c21174284826903420b5c0f645ff882211a4241842d0cae1d42120c2410ea6219417b813109ba0fd442c84d10a870bac27e82ff0a86186a120c39d064e146c12085270e9e1d540da841109ba320c194c4770e7909063e187c50f8e1c1426e83290422090228dc7ef0e2e1fb417b813106520fd43f4821109a22d0c17585ff05fe146a33fc43d08720db46c8467b85fe32da33ac309015d19c630e86010c1519be2798d0309190ec617b813106520fd426684d119360bac21d826f0762088c0a680211c2119a616b8db28cbf343437e46578be217ec305464f89e218ba307c60f18f119260da82931c5213f231fc4fb0c3a17cc003842c848309045a1463d82fa0c7a31dc4d105e118de241862f85ae1422315c1b50c430a4c150432985ee0ca230ac2f319510786017801b03c1182e209849f0919149e17b813107ea13ae261850e86b70bcc14b830705d507861ad834d03c10c9e17a808509d60c9c09a81310ca6182a275c2f51952021410b85270eaa194c05784030c2a0bfc189874b09d61c9a30cc41508fe10e230bc3d3026e0fd22a8c4830aa118561fa84d10b25184e09c8d5a8c230a5c18982e88123361404881bd0491183e1498e288c17361469a40919b0a00c4048824a8c130eb41ec83cd07960eaa302c47d08e21e8a2fac54b09f917be1ff88668bcf0d342eb45dd86d6362a2ebc3e907b1174e00086bc8b6f000434f45058606) (q (ReplayFast.packedGroup 6 0x19c6028b1f088e0f84291426189c201ac034866b0d72119c20a840d0a761aca0ddc1670c3631ec05484070376059c30d8c7b000201a4033851905fe0b1c34c41bb80d20ffc0dd8518832310746be4013802602a4203806b00d2019c26d84dd1b1e186c63d86af07fe14646348c0d16a22bb43b4826107c212b405f816301d606446a441398262134417540138152101c03480670026008409c83b107fe27e42d88c0d16a2313c0848001173a02dc1f3876904c2140c2bc8c3117aa0704112824306a22a121f3c3ff07861b121d8c6c1027304e435741bb8e962fca09cc1bb0d9216c405484070dba139c0348c0d00ce2d440358c6907c20f9c054801f01c204e45b4815d018e33742ac8565025506ee05484070e7606ec05583b109ce01ac034806718d230345a883e107ce01a41e580671b02193414b876505a106ee1e581ba815702ac26dc73b076316c42e940ab87621b2405543b181560ff41d884c903750ec61ff80aa8377364c32a40ab8e8e136c26380a909fa186c63d81bb09e6101c05586a507620324353849d092a0e9c35140ab89b613f42db84f30c3631ec26380ab00260084064849d0ce61a0c32c8641076219746be864b0c8d1a0e2648d928ce702ac00980210dae19cc1d886db0d0635f4325c27f035e0a3c0e08bb88b6f13243258d930d1d06ee00086990b6e136c0dd84fc8b6f1d1c2db476f82621dae17b82ea8ed301a40338c0d05562d423b2c2ff07851d8603580651416112c50d46af80021aba3acc49d019112b622584ac87cf0f0c15583e702cd1d2e03382ab16711b261ff86c88e77000439d4747897e385239dc3ff0d5d1a0e36d8d7d0d051c8e14684b28e1f0bd46bc423f847e10ea385cd7d04360d7a384c0930769001617a80048dff055c076407980f2376a37bce250fa11bae20f8c968dcf01fc04283b48dc3020404283f88c7b31bc634839314290d9e17b8081010602940538d590c7902d620c8367086d000e05a80028dab133c26382ca8da71594297445b88b6134a367c4f308c51b361b383cd07b91b0e1b481b68d3f128c24b46958102020c177467582f60baa337c0a7051d198620383f684572f14539822b183d167620b84390b3a195e02b84368c9302b41474199899e0664337463580562bda076c0bf01d9146e1e5851a8c4b0ffc434461f8592041c16845f5815a101a158c4e9056117b661b8c4f0a26314a2f5c03700e10036245800c8a4b14944db8d71174108360d7820c8b3b105c24d8d1d08710a6e14c829a8a4b1674292429b853600c22f2c27503dd177626e86608b7b02b425440c989ba03222cec20303ee27022becc2103fa2fd2093c3fd024d152e07b811c8a8730dc60f8319171914965ef8d7113b112462488bdf04022762290c2d7059113d634f8516892307fc10489c0891b06d41d2439d84220e7202dc22b00b50e761ce8490885f2eac5e5848b1785102e208848c84d709ac18a40c386060c6a050c59d0465021e05084d91c2a021a050c0a10a82030c42d40878cea02842a080870d86102c42d40878cea02842a0842f0dd620c43e484dd09fa187c070808704fe1e82217c0a10a820bdc42d8857026213742a1440b852e0a4426887f71032177427186d50da60a741b1842e81431b34050434d869a10b209fc41f027d0f0e26e8524814302840a1867501861fac2f2885c81d314646ca863481871b3c34a40a18cea030c26e80a10dd60f0c3e5841101d10f0e06181b501421bac33a84dd078613f41d285f50c36189430f847701aa31ec2f5808710820ffc28c831908150f0e41984110a42208a050c67509ba030c05087c1036a217420885211071028633a82f702620bac17f83c309ba02843df43c38262137417b81b5078620b4208853b0f0d0f0e63b84f50be903a629d87708187030c33a82f70bda152c26c86eb0d1e1fec2f387f301d217741e1861b18f60ec43fc8dc5034216f21e1c4fb08ee1f8a074c4dd078613242be86350a320bfc17480d705a213f407483e787ce186a2a5c0c30fd60bdc09882eb06220c4c17b813104de00846e882ea8187152c33a84dd01861bac32487b70a4e1ec2324c1b50c92104429086e7100d030e33a80c30dc1152e33a854b0dd61f6429387ce8a971fac061c2f70262195c2a580c28dcf06d430746498dce192440d46758b2219d2375c3cb0d291b9e27084e310291b864068527105119d633a8cab0a822182367c4c319591b0e26886948ceb32ac361885f05ee04c433a82eb0d9b131465646758d8a1b1c185c30b0ce91b0e655885f19561fc4417886508221b143e382f702621b0c409829705d60bbc1898dc88d8706d4315829309d21a842d2852307fa0f0c6c946bd8b8614e2356c6ad09f50c9e27183268d7713e4356cc811be51aa627784830a11023e04781508c6f13bc31b46a186921a7e6538620891f1044247469b83661a2a061c0c307ed16762ce85f88d2b04c417b8d930a96101a345c6211bf237ca344c1d9089d19c61ab838c8cdf10dc02b81c08cc331fc27e465f80a2053a32bc2ef1b5e0baa272c4e51089194e329847108e61e32329c83d08fa1e6a322c29309c60aba31fc27f0635152e052854a8c7b020400e85d68c670a741744609992e11822f6c081004e09ba2f3c3ff0fe5175e17582ed01060a722dec2f7053a00c4097826e853b) (ReplayFast.packedGroup 6 0x1324200840702ea0f82013c4e709c9002e2348027002a029c00584f705aa12f41768229014a089414781490cfa07bc09481c105b612820a4c0a505aa089400a802703e902961148209014e02940a483150ce5082600a802703820822114cd1908d20b5400a802704520582176c00b08e611c433642d580160b5423c84770cd90b56005867908fa1ada105c3690dcd0826005866508f211cc34286190d0d07d60e0861883cb029404280810cc1002e0148c97001505861798694803b07b422f400b8016058400e80d989e21a2200ec0d9003a190c0edc029002a0d9a00ec01d014a029c20680d9002a009c18a8673051e07040e440d9814a029c23482d50106020433580d9099615920e4c2010412081c5cf416180161a0410382090402029c00a8083004e02040b081c90c0e052414781c1173e0adc5d741c980161a04100820702c2029c052801d08d2103416d81db051e07d40e4867282c31a5c040835b0cd61a7417f829309d2334a094c0830102181c2d984b28017002c234864f025105260418081052e3262094c68102521ba423a86be825304a400a80270c32070409486190352002c23484150d9e052413d81cd0106020468c868f0d021aac10585890b7e0c6c17f8606829318640f28b5a801711a40b0800b02c204a42348149014e0054041802701020a3c335832105de08a60e084cf087105260fa853b00fe020423485070a12044408b8149045107d603f80830d3a1ba4340869709da0764149867305ea0bfc12682af03520ec20b0cd0102c1079603f808303c9058617681f5014e0294041808108d20c5406c81610996159437442ed83ea029c013846903da072605380a5010602040e480d883eb07d4041808105da0bdc33141f5825212f40538469070212a42594161814e04a425e84a9004e07d40b086748703029c1c04161888a05821c0c41509de118c182868c8453190c32d84750ca1079617a824a8393132c0f241299a020e040948229014e0054041802701020a5c64c81c907f611142ed86850d2207bc4d945db8452111400a8027039204a423780a7004e07bc3338665036a26ca1fdc015004e020c0408297193207246de80a70dc61a4c34381b503de19f41478e1913650e06094822902c211141fd84d10701159616c850887031b8436c4161814e0294041808102c212a41ba84cf07010586053802703ea02144e4808302c2274422084990dc914ee26583fb814e02940418081070303641784375810a020c24d4161937a122c4e84129814e029404180810252058426584f301b105860b08129014e0294041808108d20dd426780d90c5e1b7a1bac129014e009c23484630a7611a423181290cba142436f81618252021404084691be21a641fd84c9099a1344231865d0a121b1a094c229010a0204341868f1bde1a640b0837512ea262c4c383bd06860e7c2ed856902510dd621f808106ea265c1c085c90aca373a1c0c08514260d0c1db8029002a11a41c0838f0c7a28141f4837086eb10fc0428029002a0ef41f183750d3e0e1419e8a0106e237c4365469f810202144ca80c70b9a114c1414375887e0dd2005cdff00151a66052840686eb0d0c1db8d3306e91a3e277868988d218ba341c6830102020c30346838d0619ac16d468381060204303869d0d0619ac35546838606279a335c083010219aa339c083010234f2335c2f305d908a633582290d05197605380a50106020415b80d8845311a4277850905ae10fc053802703da271c00a865d0106275c0fd822919ea25ba114c08313ae01fc11489528cd719cc335846f08da19b2335c0a7002a009c33586788d0702942038a0b07fe1b4233aca0f0886271a339c67d014e0054013866b83de271c0fd865d838e26e232cc4790366064a32ac369047d148e23c8522897b020c0428d4e86df0dbc25e41bd883606f46cc464189ae1902326c4b11175192e25888f283c7062c0fc81e28c8f138c65c86208c83090c0e144b989720a82319cd3700c918c610d8dbc8ba733e42a645b789aa136441f45b181220fca2bec4d709b233a22bdc4a709650fb62768688874b0e9413184b286b30d641f683aa8a770af40f6452383660d3228cc36907b1080e0ba867483fb07f42bd89ba83fb080c0fe81f91775080e5d3820317cd008601780270042006417b8632891b1374246450387960f8226dc41d0d3d12d62518d6e895b12845e48c2103ee2fd2250c4a1040a07ec5ef44a1975e07fc5d04491992e006c64744678f4e1dfc0da8772888f06bc0d887fc881b37f405743e7807201c2159c2fb029909b601a8070833b067413681ec80c3017c03082b287c30e9c1fc43a584ea07ca1a6c3a5096a0d321d8c6310c410cde0f481c08647060c187833684c30be469341db80da12442be41bb8896110c6244167843e085c04340ab82d234e2054c33f00860042035c19f03e101a601b80c1016e04ac369807080cb0edc1a1837e80270c8c2874001894202ac26d86af002600041ff80c9093a0982009c1670026136c35781bb0152101c088811707fe1d64000806900ce01941ff80c900d62c7c5bf89cd03b62aca035c06b00ce112c3b08b99169a2b8c0edc0b7065e00dc0ed41678156136c35781670c3631ec00084e10152101c035806705260ffc28c80c9093a09841d882ab08962d321d8c06b00d2))))) (q (q (q (ReplayFast.packedGroup 6 0x27607981170212027445740f58ab2163c1bc409d81e6135414680ff022e0b6c153801f047200341128913118a063405f809d01d615642c78093048e05b41bc892281e712c400e80bd123d02a60548072819b234c45c88e1016e339a00fc0a9044a007c1a888930222226200fc0a9044a007c1a8888c803f02a4286800d0352093426a828d044a12c400f82db054e033407980f7017a23b444e8d73119103ce25784b10152143400681a9049a020c26084bf0512183422e808d098212fc22e84d900be20f449f89330896242a066c4af0962020c26084bf0a1a0a2408b80cd0c1a1174046805f12790336262816902da164a00fc35111250036054801f019a003407984af098212c444e84d71bd612fc14480f50c1a11746f0805e81eb227c0b6816f041103ce1128350819b007c1128891016202a46f440cb809a039a05ec4d709b216dc41d802b88f21e3200fc0cb048608e4478828904f6089432584af003e0074480825f005608e403f84c50a1a02f2065c243047223c403f84c50a1a0a2413d82250132192c00e83b3005602f60fa860c805723dc257890111fe130425f88f908ba0cf46e1802b0b9207bc2c7818904250036144828d001a02dc05888dd1a0e223a028c05501cd003600f84b1095e130425f8051087e117426b8c971a8a00bc00d81c711ee003411c83b4801b2404286824d11e2097c1d788fb067e0032028c4b1003a12bc26b84d5051202f46f081ef11fe2404017838d11f2110402840bd803e12c400e84af05120a340158d07046a0bb41c6805f125a0c5449f890b122a24cc153833d077e0ddc225862880bf135c26a805f00a3214c3c98479109d00ae47f890111de110c1008792804b135c2868d851a5e01fc6f6401f8962007411283b3045208d46f48890802f135c26a828d04f602f412d805101e6032c066801f05b604241538017116a233c46e815d19ba02dc22985330c96007447f826d1bc622441d988f6802f00b400b84d709b20dc4028801f01e6042426b825b005602dc258802480570a3426a801f05b60a9c0798111019a032c02888db0152231466d83e6804b135c46e88ed1bca239a00fc051003e0094144802b01e6032c26b825b11ea033446a80f51ad2238c05b88bd017a06ac0a98532835702a41f3415382ba15a409540f5917a12fc26282cb122e07b448181f90316077a079c05100da135c12d80bd098a1354261828d01ea054c07980d302d2046c16d82a70356228c45a88dd006e03ac16ac0b7046f114c2588533003a01c20d5c0f5098a130c07980d302e60a3426a805100da05a408d82db054e05d405e8039096212bc00e81ab0a5a0f9c03980b7040e23b20d5c1530aae03ac46588bf0a26231a07ac01f004a3612054c4b100390276153809d012e058c2bc8923056e242203dc4d507a9014600b8c8f00a1017e02f8443088a24d202fc90d0882241a028c0bd051a005c01980f510e20a9c14484b1003a014443a815701d6114c44484af00be135c12d8877005a130425f84d509b20dc443f84290fca21443c886b5035611cc054884f1106351422e4051895e222c258888909ae096c43b8017005a007c01284d509b209ec0be8d75110e0dc443f8429104a214428885828067135416d887c803b0a3403d801d0066130425f84c50a1a12bc22e8051125a249c1c9892b10fe04642ae8105011a0b32028c01d1982135426c83eb00a224f2114c4d70a1a136412682ed07c902366f38de1049901464988393110900ce26a82db062a246c48c8393198221f200ec07b098212fc26a8289051a12bc01982db123215f46488019003900ce019849100f6135c26084d5095e023411c824300a2125c48788f710fe24bc6a282071252122c3d284770f550236248807b011a0e1c43f408d854e01ec1c38d45112e24a404680330512002c306807b02ee05cc16a8237070e337446c408d80660a24257807b044a02341c3892e811b00d4058805d001618340a983bb011a09941c389208067124403d8289051a08944968889062a15f402884af00ba0eb400a8033113a24fc49c860d01620eec0a9808d06260994492407b851a0894190806d00ba0e5449e8315054e0cac0838111022e08a445888ed017e0cbc6b98453113a08e4121891511fe0ebc03d818d015224e2195c321072a247a190c4c1097e1314286828d0642222418a84af00921574248845d049a379c49e8119020a0b32190c4d5051a0e3c19082db1236124443e4321871e130425f84c50a1a0c844408931095e0464024855d020a11741668de704990c8626a84d909220fac442431589aa0b6c48f42ed805e006c2e742d583a2231211bc4d509b2089416a823700a20fac49542d58ab233e4196423783a22262114c871072a2322104c89b0a262252102c119123d0146028857c801f003c1bf41fd83fa2f245fa81f913e507f60fe820103f626da0fecba1040e27020facc9902e60ba2052c4d5014a143a0e4c199038504a608c8128814b0bdc0fa80a50de5052620281e5015d029605285090292072425984a305ae0e920a4c0a50a0e142408c8149039312bc1958401074e101c24c82370c9105260948401080e05d41d383e1099a126c11d859d038504a60fe8149039204a40fe8149039226d20fac407080205d4281414983fa081410381fb137d04a60ff89b2814b) (ReplayFast.packedGroup 6 0x343c0068648867b05ec0574333852e0c1c2b9835a86630ffc064432f85ea1c2a0a6c09302990cae0ce82a286470a5c0bc817500720b42190c01d08c10c2e239884e860b17c42fd848e81a7034c084803085db06bc0d887e485b318846fb81a901aa0b62117c35d045e0c9a16ccdbb0aa6387216ac6ad01d108de17e8d10832b06c4142827f0bf2162c0ca4001800208da0e7c001039d014e000805282bf00040af41b5800206d209fc001027d0236000808c821b000408642cf8002338a054c00101510b360008d88829300040a442c5800234aa055c00101550afe000830a8537000414d429d80020a7215cc0010cfd0abe0008dc8855b00046ba428b80020a2a057c001015d00c60008030853300041e7414f8002024c0a7428988f211ac3c9407389ae09dc264807284ef00041f081351b2e0e9c0a4810d043e12620c3c00107c2365c1d382e71a5a126209cc21b06be03ba066c2f70272368a039c001195a12f420b850f00e603341b6822105c2073a091c187024509d600080931c3a0a240a7cdbb0156053a139c33d06c109b60d4860e84bf0bdc1564097812e01c212ecbc108962f2a126ce31099a365a123c0550cbd090e121824710d611ec429424788ea11bc42842438f2a1e9c23687a8847b0da41cb419588de31ca0b2c41b032a10e2012cda90815007e0b283e3004a007a083c297020d08e617a82e8846f0f3c1ee41cf89a60f4c1e8803080a3073c028843a838f013c0e3406f824a1b4c0374219884a086424b4107820e0bc211ac2f305d108a663c8c7d0a2d08260488d8680df00dc05b806e840f09fc0d880a082e705cc18e41f789be11cc27c40e7978a307c0fb8bf0805b00b400d80e68403080423c847d104908062c0878882bf0374071803080d30554034401f877a007a001c15f000507ee1db8e2a83eb02c413641ed851a35020f1c2d30645068614c81a083bf11dc30241dd86960d541ee41b987fe21020dac2f30bad014e0298cb283570afc1628356833f0fc41d5419184e607ca074c7f50e42064407487fa832313546568720831f0e1c230418d89ae38520c5c48305b2380207dc4ef0abe17843468275060903a640080e90fde0f2c0c587dd01f615aa0a9c2fb02a5062e0c582fb0e41062e65f87ee81ff0be407f418987460d941da41738b720aba0b6c1b50be6169c25c842c82d3033426683e0817b02f422f408d85160232039c417019a01cc707804f0479057602a8d5082a70b4c199413d87720e7a095c053009e053a08ec18f0ab60de201fc03f0166359409540a1814210b208bc4a30321043625280ae82130dac1ee410783ba0ba2081c4c909a20b2a07fc28d066103ee14b80f385ee03ca07ac3030c7d03ce6c98203080d03be10d849a819b0e9c24d40bd899e131c16440a984ee359a04eccf7190a341a046c2fb066901ee0cf81ee80e7105c21d40678b26088a02fc45908b500e62c980d705e100ce14c84650341009622b80ee803f0f8c1c1401d86ae325a00bc63f1b7e1682006c00d002e007443a80f3022e221200ec017003a044c08c88ea803b005c47181151239005e1468017054e12c400e80bd0629005e0e88017001a221200bc017098212fc28684b1095e124422e855d0119005e006801710f2242408c8902802f005c00f8067051a003401980f70049007e00b81050206247200bc225002e00e400f805f023222f46b9810f023222a202fc1191125007e01c8017051a089425f84c500f6007c08682cc8073005c00684bf098a0a34112803310e221b41668d7310de0444442401f913223146b988ae802f003425f84c5051a12c400b801f059a1574019401f898a090c11c807f001a12fc26a8289051a0b6c168801f0c1a05cc2ae887110f6222443981fb059d007e2ae8876802f12c4257801d001a157425f84c108c6017c444400d8962027405b80f3051a135416d807305720adc153801f0472003401c8017044a00741f3852d0a5e155c2e385770152078c0fc843f031633340dc8915088a10a44888c91121d02a626c88b7065e337445288d1027a032a04ec0f3051a135416d8073056e0274153801f0472003401c88e111be07e466685c70a5a02a2039c09d051a135407982db054e003401c80cd020e044407a88e5114222cc0b180bf01d6114c29984b1003a23b4103807281eb03cc066810704f603ec32680f501e6033408380fb117e02dc006818d044a00741f3852d0b1a0de207dc0b7001a03d40c680f3019a044411280fb11560974258801d07ce14b42c6821281f702dc006828d09aa03cc16d82a7007208dc19740f5851a135407982db019a041c088809d054e007c11c800d007222e445388e105aa0cba066c09d051a135407982db054e007c11c800d007201b400b84d901fe03ec08e80cb027a03d406682070962245207ac01f00da135414680f3013a003411c82db01fe03ec08e84d9002e032c09e82a7044a063407a80b7021103d647288b301ea2332084c01f00da135414680f3013a003411c82db01fe03ec08e84d9002e032c09e82a70072042445f88d719ce081c2588924821300340c6801f00da135414680f3013a047426c8017019604f416d82a7044a231446d80f581ea337207dc2a701f60aec45088a71156229405b825d0af103fe04e828d09aa03cc16d806d01aa04742a580670049)) (q (ReplayFast.packedGroup 6 0x315a000c65504160da436685b5009e00040de809480230044062872f00220314015881709c213e430e85f31022038440d8da106ba0da440e8431035206e437b87b2818b004406280e30a821c9a071c02b002213ec1b48199010e03740d487110e5605940c940dd841619546cc80dd01c60b320ccc20b06d218742d381bd033206b40af80d5083236640d482a50e2103160628011010e07ba062c011005608bc0f180e109ba03141cc881883c713ec30e86010be61c9c11b880e835b06b411f419986d2038438486cd1b420eaa008c199010e00440cc80e909c600ac27c861d0b4e1c3420186fa83bf123438641998022066407481df03c61d4a0efc01103321d9c271802b09f218742d380e9037f08f437d41998022138c015819909f2187431385a70b820b6407441ad837e00020ccc011105a03840dc826d01d1060e2ae89c0818b13e430e86010be602a62088587033237ca030c413093e0fb2021c36506da00c2008c06100860044062802b0e2e13dc32381a90c320fac16d80a90ea2076437940a989c602a45f882ff04c607cc649854280c31504008404380860044271802b09f2188c2fe8369036e150438a87190e3e08a437640438056077c008c18300861c5c0c184e3018a00ac27c861b18f6004430588568087010c0c187ed018a138c01584f90c4e170430e85a705b2021a021c4e3005613e430e860103d2021a008c4e30d76161c02184f90c3a180466884110c3616bc2d382931bee06b4193806100220f141e385548307369401580870306001c323871c8307138c00386ba818b031439a81830056138c27c86230bfa078c3eb87d306d206dc3ed82290ee9078e01581df89c613e40ef861c83071cd4389802b03061ce2062c54103c600ac41584e309f2187430085a703d203120f1c1e301c20da432a8da10352183c3ec41e3805603840f18087073220c20f1c4e30306161c1ae81e2847b06cc310422f8e221cb411786ee846f104424481991c2508be20881b3091108a620981d906fa11420efc5a70c42077c6fb4201801a143a0f7c02b0e5a1c042468710818b20ac3da862b0fa900460218cd10822138c1498df7035a0c9c0308341018a0f2400841e98d7610442c3819983520d740cc41e39b421f620efc1a901aa19520e7c313064506e617e8274817b02f4121413985ea04e20d5c05d199503ee24080fa825304a42564199846e0e74384418389f618742d385f3082208bc709416581aa368209fc13502120fdc2688202821304d41fc40b581220fda04dc46b08f21e2a015c09b016a00ac05e409b8ca600ae0158da508d200ac078809b010e1d0c23c86f0815314ac322409b88d20424054843f08ee026a084c0f10055030e0b281c08153050c015c02b0c3206a400f80c31b1e11f430e85a70151030e3bb860f0f0102a640186210fbd00ae00f84dd08d204fc01580a910862024084882509fa189c2e080c2821311a4391849d066102a609f802b015210fc04dc10908fa026a054c2f5015104fe00f802b027e20243dd87910fca0bb4307409b8136080209fc47d0f3200ae23b802a818708a424e805f0185026e6c7861b18f60d2411483c10606189c2e085af0c3a169c3bd86770c420ac432285050636055c04d4109803e1e0c23e88088153002c234872301520a342538109066a060c0574133882a17841a58598824302b46bb411f83de1794134410985fe0c9465d85dc81ff133c07f4103887a0d9415c40ff833210e200fc01f0a82040c05a873d08fa11c437c40a98672002c2348723015203fa05ac00b08d202d41b4823d086e106c0af4103803e11a40db836509e610542cc81e90c32015c005829b06d2135c0e785410e99007e00f80bd83be0a240ef830b0f21007e00f800b0212007c05e830d061e002c05740c9823e342c09040bd803e11a406484f305a613dc00580bd03d602bc0c180f70daa11741f584910241032600f8103061e0322081c01f0016040c084c4af094e078c057410382a60b4c07f84f308d203240c180f70daa040c22e8109070e351466483b48213046c66083dc8193002c234828b0af602ba05ec4f30179017e13d84b280730c4418980ae803f0a5c01c849d003e1364279813f021203242ee81b905fe0f2c02f861e8213007c005846902121b3c0f4813307b60f641b1815e82670f3409982988213002c084413f89b20072099c15f06d60f7a084c421021100e614b803881a7101c0ba83f88073007c01c846909e60d7c0f484d90016007422e841f02be1334203817902ea034a084c4cd083e057c1ed4039803e1364279800b08d20074230845d006607ac266841d083e08240dc815f07860bfc01c8109027e04cc057401f852e007c24e80c90372128c2ee82ff094e002c0d58039049304d405741b9837211dc2f741ab803e12742ee82ff094e13cc00582d101ee02ba00fc01f07fa1d9400f840709e611a427b83eb003e0d7c0d5845d083a0c8a0d5cc9706a2101c00d81ab06ae05bc64782b50241007e27b83eb09e610fc153846904920bfc1e1835f057a0b0415b8b37123a007462283e3003e11f423b879e849313dc1f584f30bda0d9c15a8249192e0d441ab424989e611a422e84c106ce07ac0058377015d071e12481c704950dde23484b31b0619221b3c4f308d20d7e23086eb08bd0d4600584690966) (q (ReplayFast.packedGroup 6 0x217c05082fd02620e6412f814d01aa0bfc0be831d0b76169c15281b30f39002e07d885f105e002c05082fd102604c41cc814d01aa05f43f88df70b4e16ec18e831f05fe09ec3b780cd1c3a134426284cb053e0e8c02940fb814200ac07d808f105103ee00f80a10a820024293880e81eb02840a587c081c713c429040d989aa143c17b80a1814203643a780050eaa13540718d830e09038e05080d90e9e00143aa874d022e127439380e30e6a0c0c07a81430ea6127c3a88483096609ec18d85bb0b4e18ac38b40e3814203643a780050eaa32a407d86f3014203643a780050eaa1cf4393823d08f616ac34d85f70ea60a140718750822f028406c874f000a1d5408b86150e69045e05087270a2e03d438282f5014203643a7800519521d5207ac6390b82028439380f50de503660c680a10e9a03643aa80730021036605087270e6a0c0c38b829319521bcc00b8116814304e43a780a119521d5406c8716827302846fa40d98a461bca050c717022e04e406c87510de609fc0d781530e9e103c2378285014217e42d6814f8b420a9414a814e82a703643a886f302aa18740a9415581b21d443798139035e09fc2cb85a7046616841528295029e189c0a9c1f70cd21d520a7c5c1042a343206cc0d902730bcc39a40d981b2045e17a870481b31bcc27981170e2e1d3c291875501b209fc0b685850b76083418d81cd05fe0aa207dc2fb0e2d03c63b6859110c5033e01a80b1027a1af404540c3810e018618381531b7a0a5c10f816106b6092418382d3019d017e233805f088e16a43d6405f8f4e111c3e6402787360e1c07d40258fc2009442185410e7d009602f8027108a103c0618847093e1e3c0d9846f085a07bc01281650be217e410880650bd2162c2e485d100c2113c2c78537100a075c0e98dbd0426208413f820703ea083a061c42700be2114078884908d612343dc821b05ea009c061882109f2189c2e0861d0b4e1ac43c781b30cb208f467280d5100a0a443098611047e053c12d813881e332ac39f40c38f1e017c422846f0c2a2124046848d0c621ee202fc0c301e2210c02f849d0946211c0aa884909ba00ac1108cc709f20bfc30e8601091e084414b823882ab062c41087e101e2210c02f849d0f1e06cc27a8637100904ce00f848c81e311fc0788836822f089409940c380be128c043873e80bf017c25a84db1a8a030c23f82a303960672061c0c3022e017a061c05f083a12d46a2855080bf1e3c3f080c31086211c20881b302aa017c42441558056122202fc63700bd030e02f84f3082a06dc23f838708b9017e3f08155036e11fc30c80570352017c39180c3031d017e402882100be17fa0aac7e1100a0a4c4238843036613a40b988210bfe0c0c34586a103fe05520b9c843044218544244155881205ca08bc78f1092210c23c824d0f72137410c8117090e1c8c410832f04360bd417f8155038d045e12681170f71093623c848d0fc1092e14e82f0839307241784247998210ea11bc06300fa0edc2a340e38906038a117c34d05a9088604680108337007c00440438086066a0f6c4550715003e2ab851f07c60ef4007828283bf02c466c4167845e2efa026c04d02cd06fe5f683bd17e5066e0cd843a837313341b78298826713cc0db847f0c3204cc02b8336833701641664187880e0fca0c2c35d1c1d033e06784f30665031e063803e81cb039412383dc83030a5c387404f809e02520b3c0950769052e047808682730bd410d80ef0335037e0068c8881b7024c17e8d211c390026046801109ee109c004846901c602f2004c005011a002418a8cac80130014046801103b60bdc255850f098200240c0813880130bdc004408f85ee13ac0b34009811e002409780db029502360028185000a023404982b3051a09841738e0c811b001404680868013002424b82210061023e06f808e82cf0e9c6d14139892e02ae0b380ae811b00140c28c9f06ea0afc17d850f098a1dac0968c9f06ea023204dc237126100be0178534800b0014008809b09460014008841d1c6202ac23b874081370014055809b08d611dc293880a815704e46d2874d000a004405581388287145c0dc8348827304e40028011030e1c1c0a18010830f123438d814383ca0f2c13b4139800a1cd42938726800b050c194800481570794077400589f618742f980051be606a409c82f91a3207b410b850f057e131413080ab05d50016002872f01d213ec30e85a7037d04e600284fb0c3a17cc21380071be6077c07440ef874e03bc09c84cd030d0016002841d094638c4093c1430e99001612582f9024e32fc146824d101a191c0d48004849b0be4093828d09f6188c2fe87cf084e1fe43bc840f07da127410d8219038d049e28784c30982049a125c4270496001c1a6424b82861c5a093ce311b2e1274093424387fe1d5a11fc70f0cf600120aac27b0a5101ce25e8072829f0bf40a7403f82aa00fa04ec641013908de1c8892a845f26dc1c88bc082bf057c6d040cf9b7a0d6c6f380cf058d08a62348d7b005507be1828df28003367400041e980520dc437341e386ea133437041b987fa127412641ad906a0c0c40f419982620f441d483f882cb103c2268db70859038e25184b50656136a070c0e10886111462540e197da11045fb405580aa0dc2012c0251be503166258bf7088a) (ReplayFast.packedGroup 6 0xfc009802f00c9004e01f803b13822c5c0118bef17da0edc1c98bf5005a2aac05f800f16ee008c5f7807d12060ecc287803d14b202c42d1807902c62d8c5f4813b0026108a01fcb1717da003c5bb83e3006900ee0168aab162e02fc0118bef17da0edc0078b7717d6382c07d80359a7e2fca017c5cd0ba2114c29b809701d9003e01f802317de00bc5f5833f005a2aac01d83b90082296401a8bed06f6003a01ac9030069010619f81590a9900d664b801b0a1e050401a400f801e008c5f7803b0772056c03e80630166151201fc02317de00bc5f5833f007600b45558b63024a15b42ef813c806b360c04a402989060faa007c035001e270403b809d0075003e0178beb001e0e5402a400f805e01b4128802d17d600ec0be800f17da325c01480af00d2046a007c02d1556010404c80710a5a008c5f783b906e6316c0078b1700b62f7c25780e100a900d604c802d155600bc5f5804100462fbc01f8b17006a270402e8bed1c16022a02ec251192e0e2c0128029072a05dc5fa8be908aa09945fb4035807e00d202dc25704a609645f48bdb17ee020c6a9403f805a2aac37f805b138200fc060405b88a614cc04c802f17d6348c02acbf5007b12c42558054805f05f4016802f1982046a017c03b070e2fb41ff8cc1005e2d8c02d802317de0d0c01e8cc1138201bc5fa80b700ba00ec1dc815b00fa08dc2a285cb0bb20e141d0849f013d016e0b8808100b501be1c98092805f270405b802d155600dc02e802317de00ec1dc815b00fa01bc09285690ac614fc051856f04a205fc18b827d17be12c4147802f044a022452c405b84a202ba01dc03b17e100f61d9803d14b100ee03f802317de00ec5f683b700c601f40168aab00b62fac705838f011e2fd425884ab17be2fdc05d82590a8a33e42a680c18aba296202dc07f00462fbc01d8bed06860edc0168aab076629642a685390b860e840608023120627041c98bf5096212ac287805b1c0e015c21a823b038901fe5f9802d155601fc06789c1006e02dc038852f19f20ecc06d40cf998201fe03f80b3816602dc0c18a5880ff008c5f7803b17da0edc1a18beb019e15c42ac852f005a2aac020806300fa01c44e0808f0a8a09440828b17017e03ac07e807f067a2fa4180817e81fb008c1da40cf8bb2008c1cf8bee807700b464b838b03ba1aa41f540239a8a0ebc52c80cf16ee00b455583ad17d6010401189c11c1600ea067c0cf075a2fc408a80fd1a8a382a07ec02d17e20eb4555811513822fac020803a81f70a0c1f185610ba2355a034c02d155605ac0b8806916ed022e3198070807b022c0168aab007a00ea02dc9c117422f7c292805a818300b4555854d0a72170c0fd807789222fb201fc02d15561bfc2e9855880470eb41d780fb17d6296429e8cf900ee02cc66f803f16c63514011403f805a2aac060803e8047008c5f68063005a2aac5f981bf02b602742a280ed04a22c5c0b882ce81f700b455583af01b7153452c409d87c600d601a8bf0811733044e0405597ee09645ef403b83ea02c4316402f813a07f2016cbf1005a042c5bb402d81162fc408789c1016e01545f5803b005e00b407e8b1702ae325c5f68e0b00e2009429683e30ac62fcc20381751abe2d8a067c3af14b1022e0678bf1021e270405b808b028e32a2045c05517d62fc408789c10076033c52c808b0a7a14c469181f517ea382c2418dab0769033e5f8802f07d5015602a8bf08193101c69f81790191015601783eb075a015406784850a12132406f40cf80aa00bc07e8b17021e27041f5838701b62fb202ac38717da0eb45f783430766296408789c100aa033c5f94055805e01541a780f5875a037e069840081b712145f98bf507c60e4c01240d9875a0fe2050c625001217ba017cbf107ae2fac08789c1007603f40858b1716ee055c05b80a1072a382c5fa8c971a8a0e2c0f68bef08fe2fdc258807d005e0eec5ef852504b206aa050c0b7007601c429785c504e60d845f6833b192d027e2558bf681270e1c5f6406980d22d8a047c157006b041458b400b806a0a9c005822501420bdc0a5809310b600240474035806a028400582250296203201ac035013e028201ac0d90069014e28a8284806b1e5c06d885f00a620a400580350fd5036e050801f1956217a01ac1af04fe036c27c81f7096e16842d585890b360834107822d0466075401a81de81b709fc0d7861d0c4e165c2d3814f04650336704828480a70284029809f801608940a540538f2e002c11280530386024e2a080a080a7028417d8053011f32a442f40538fd6002c0d782250142037c42d82290c8e030c406400b81b2002c42f80a101ea15d406f885a8017028409881e5014203d400582fb029a014c1568287042e3832029c00b0142321c1fa400b81b203d400580a105fa027c049885f105e014c40987f1011e04c41cc80fb10c9014e06c809301ea20bc029809e8127036407a809f0142024c00582fd01b60d343f584fb1902033207dc14d01aa1a2c0be8df70352169c70e85bb0b3d037e3f585230f2d036e0d482011c3903362188185045d027e050854110c2216c04f808f0021027e050854110c220ac42d800b019a387413d809f05fe097a066c0a10a82033406f80da819b02842a0885b05fa04c4095400b814203ec2a0886101f620bc00580538fe2)))) (q (q (ReplayFast.packedGroup 6 0x17401fcda70a0e18d42648e34805b121401d84b30c9e009c01e802d1a9d00f62a484930b3900ee17a8df4806f03741f540358a16002a019c001009a0ed200ac1e10029006e00d8033011a089406140338066006e0028133003500ce0cd800b03b608940438033091a179c2ea82ff006a1dac14b8008806b0894005848d03b6021c01985e70baa0bfc097812d001202ac083403385ee0f2c0cc813101e6039414e4031881e08f40d9846f1bf500be237827f03620332014c0530c7d008e3c684d9195a1bc200fc01d0a821c9200ec0031095006e001871a8033007c27d401580060eaa009c00308010046030808c801f195c21c4003805e000c0e18073001e0824005400f800600bc0a581c30022003c21a80571a3a037c1f780188023000c017814b0386135c70a8073198602140cf801308fe1214008840702420052008c011048a006c16d80f10052076401140138026006665881c88027065c01d400f809e0ed2001c00300e6000c26b8e150a8200640098081026a04dc081848505b6003c048820907e6133421d8cc107d6048a007c61900220204081848501e20b6c00d802903b2003c0f88075003900a60088730803b0b6c0f981f11926106c6cc805101f2046a00dc0110df9004e00184d71c2a006400885410c3202d400e82db01e2006c0368033099a131c20c802900d60e340078013006210cc3d58795093e3102019c61909ae3854008801d01e20b6c21c843b06ca0db41c684ab0dfa00c40078c7503e60644053824a806307e412e401b8006007406e801a803b121428e843d099a036200dc0b50006135c70a80190022150430c82db01e200741c5801b0006135c70a801905b6091c30c8189071a135c70a801101e200bc26684c7005201ac007801309620fac11580e70ee50076001861909ae3854008801d01e100a61a38254803b00bc0018541008a18641c5801b805227aa00cc019052e000c00d86e7087600e426684c705a203dc20385b080370a5c0018df5075a0d941b6801b0dc20fe41728137034e00c200dc0031bea0eb41b2836d003613240e784068037380c30b83f707e600c417285948033000c2a08619005e379c00c801b010204d409b801d07e6361c2668051087602bc1d98cc103ce010a00ec0d101bd006e1fb860702f60c440a440199bce135c0f08091033e0d643038311006d005601c86068007000c019803f00aa0062001c033007e006404883a3033e00d40bd860706b202b417884cb050200bc043801504963854324816f02f20ebc1d6801d007a0104003801b0006294c5b08b0f018e2f32001ca53175a0c64001822715ea1eba020c00716ae2dac5b88afd16de2db45208227023900f608c811100b100760038b5f177a2eac5d7800314a100660198015003202b409a803d067a0fda00cc033007e00bc057801900820bcc28684a70cc20b8c16f801d03d613cc13c84b106410076253804b0c0613bc00e404b80220b6c02f8bbd085e06b2020c033007e00bc654850f0c26010418482db0022017c47a40198cc2006426282e30a1d00660178033007e02bc0258661010e016c25584b1090e135465482df04f2018c0f8806b00320f2c04a8d510769018e3308ca905be12ac0178033007e021c03182d70595018e15d8407000e2f2c5de8513178d016e0178033007e021c03180af0096016c01c806505920b5c30f80bd000e2f5a032c1e7023d018e15f823480b700cc01f83a5005e012c330808700b602f4283805d87d2002a02dc3151afe0c540038bcf174e19c42038dc117a62f6458983e305561ca2025c4c9030d010628784c505d100fe1d381e302d2126409a810c802b00546f881e8807b04d431d8108806b143426282ee8067010417982e10a1a00d41d3803f012200f4017805b09620e9c1ac80d707460e2404183ad07b23684255810f07d2121c025803302bd016e02082f305c2143401a83a7007e02441ac803d005e035c1d1805b015a192411181a500320e241b88c8f00ba121c0d0804a80bb13fc28080c880b700d41d38055880e0242025c01105b6017c29281670f29010601a83a7005e00fc28784c504de08740488203010602ba01fc3f1012100f6017814b006a0e9c1d1809106b200ec10e81a30032035c04183ad015e0cf410181b50a1a069401e84ef09e6182400884af00160f6409486fc807b00ec10e81a30a9212cc10182f3051d00ee1118267085500d60178035195a143c70a82e105ba0b941fb83f909920f2c1e8803d076a0d140ae83710032012c01d403d805e00d4656850f05ca0fdc1fc83d307960b741708e15008a032c04a8019068a00ee01d84ab04e20b141118179014a112201dc3f9099a0fdc71885f500cd00d626180d307e500be01a82f5027e101c0174037858601ea01ac02f05ea0fc428782f5098a080c2c982af05dd00be70180ef01220bd427583f2805b0eb46b040298eb60df43a4401b96ba2e7c5d48bb10ace2c32009c1bb0189003e0078b770026006c01a40138026325c1aa838b006e2fac01789c1005a0e545fa8bf107ba00a200dc013192e006c0168aab005e27040078b77120600ec2f581f5017229645ef857f1aba025201dc02317de0ee401b8beb067e05142964037870e004e5f8800f16ee0404009802f801e2ddc08a8bf080272c5c5f6802317de00b455589c1006e) (ReplayFast.packedGroup 4 0x12c426b84d5017a12bc120401192560e5449e400989ae1354050400180160024285800080130004004805d19490026004880b0022209c3f3802305260c0c004800109aa005c3de8c890e89004630a80008013002400084d51b0632a417b870280130024000801119520bdc38a401180460004007801d050a17e42d685a10522185465482f70e4a1ccc014802f05fe0734071400980460004004800f003900260008031032a18543e940018022007400085410e290006008801d0a82004c004802b00220074005801f0002082c0de80d50372064c0128518803f0024008801d0016004c00f80190c3a169c01380870e06000406a80210549009e0058011003a1c541b4851b0fc5007e0048011003a004c015801f09c613e430e85a70a82002c38a8231000100960d480368023004c00d80090022021c38140118026002411080190c3a00ac01284e1002200e407440118c0217cc0548026801300b400e80130012004401340398a46008a008c02d00260074008829703b600e417b82eb05d204b4055402d8a82009e0018740804306bc011401380062132007c0130c2a1214327805d004e00ec32484851b4e141c263800f1a3a070421b826b0cde0eb46d38cc3004200fc125402780761214259864f004e03fc01e802d010e16cc2de809105e2)) (q (ReplayFast.packedGroup 3 0x14342ae8c8f049e011c00881190226001c47e4011801a1434127800909ae247447a8115000f054400340098022004c00484c31a8a037a009c0130002074404d40138012130c07a400989ae135426180110002004c0e8801701360d741d683b307e624c449b8899077a0e4c1a180090bde189400d8019065a187429c85f30b86384c1d04017802613642618c9706a60fcc2a7401383a224ea008c1d111090036257801109ae13540068487017a2224102893c801b12c400884d7098213541208d45092a1244444802b001a070c02f88768023136426a800100260e1c25883eb0021004e26a84d90962004c1f5893c8027) (q (ReplayFast.packedGroup 2 0x90c1a440098e5608f437a4005824e1cda000c7630012000400280190c3631ec3ae801b0e0e06046d887568003002420b871b0016366400081a91b1e187430d85a70bc60a8425d86c30ebe1d5c1218cb48013002401d801500160da401940098e361d7429186f4800b00143ae400780120124004800d09ae) (ReplayFast.packedGroup 0 0x3000e32b438d8001001e1d740008035000a00242d28c7b0e56))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18946 : (runProg 6 (evenMask 217) (s18946,get4 s18946 0) p18946).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h48 h63 h64 h76 h84 h90 h93 h102 h104 h107 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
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
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u110 := (R u46 Z2348 46)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u48 (R u46 Z2351 46) 48) 62)
  have u42 := (R u62 (R u48 (R u46 Z2360 46) 48) 62)
  have u14 := (R u62 (R u48 (R u46 Z2364 46) 48) 62)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s18946 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5413 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z980,Z6857,Z980,Z980⟩,⟨(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),Z7611,(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127)⟩,Z3803⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z6002,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1194,(R Z7018 u44 44),Z1194,Z1194⟩,Z2694,(R Z4184 u84 84)⟩,⟨⟨(R u76 Z579 76),Z6398,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1558,Z7191,Z1558,Z1558⟩,Z3106,(R Z4922 u14 14)⟩,⟨⟨(R u76 Z785 76),(R Z6754 u28 28),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1788,Z7421,Z1788,Z1788⟩,Z3505,(R (R Z5092 u42 42) u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5589 u100 100) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1067 93),Z6888,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u121 Z2548 121),(R Z7695 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3861⟩,⟨⟨(R u7 Z316 7),Z6110,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z7076,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R Z2848 u56 56),(R Z4430 u42 42)⟩,⟨⟨(R u76 Z597 76),Z6570,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1634,Z7225,Z1634,Z1634⟩,Z3321,(R (R Z4948 u14 14) u90 90)⟩,⟨⟨(R u65 Z853 65),(R Z6783 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1897 u45 45),(R Z7491 u28 28),(R Z1897 u45 45),(R Z1897 u45 45)⟩,Z3546,(R (R Z5166 u45 45) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5672 u45 45) u100 100) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1113,Z6932,Z1113,Z1113⟩,⟨Z2619,(R Z7747 u28 28),Z2619,Z2619⟩,(R (R Z4050 u14 14) u84 84)⟩,⟨⟨(R u1 Z392 1),Z6202,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1384,(R Z7118 u28 28),Z1384,Z1384⟩,(R u121 Z2951 121),(R (R Z4554 u42 42) u107 107)⟩,⟨⟨Z686,Z6713,Z686,Z686⟩,⟨(R u1 Z1668 1),Z7258,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z3378,(R (R (R Z4994 u14 14) u45 45) u100 100)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6808 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),(R Z7524 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3619,(R (R Z5269 u42 42) u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5777 u42 42),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),Z6969,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2662,(R Z7813 u44 44),Z2662,Z2662⟩,(R Z4114 u14 14)⟩,⟨⟨(R u76 Z479 76),Z6302,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u93 Z1478 93),(R Z7154 u44 44),(R u93 Z1478 93),(R u93 Z1478 93)⟩,(R u57 Z3021 57),Z4674⟩,⟨⟨(R u7 Z720 7),Z6735,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1734 u38 38) u42 42),Z7311,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,Z3430,(R (R Z5032 u14 14) u45 45)⟩,⟨⟨Z940,(R Z6835 u44 44),Z940,Z940⟩,⟨Z2204,Z7580,Z2204,Z2204⟩,Z3703,(R (R (R Z5354 u90 90) u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5448 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z989,(R Z6865 u44 44),Z989,Z989⟩,⟨(R u48 (R u46 Z2458 46) 48),(R Z7619 u44 44),(R u48 (R u46 Z2458 46) 48),(R u48 (R u46 Z2458 46) 48)⟩,Z3818⟩,⟨⟨(R Z268 u14 14),Z6022,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u120 Z1212 120),Z7040,(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2719,Z4246⟩,⟨⟨(R u76 Z584 76),(R Z6434 u44 44),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u93 Z1581 93),Z7200,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z3119 u128 128),(R Z4931 u14 14)⟩,⟨⟨Z811,(R Z6760 u44 44),Z811,Z811⟩,⟨(R (R Z1814 u100 100) u103 103),Z7442,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,Z3512,(R Z5121 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5609 u42 42) u45 45),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,Z6895,Z1082,Z1082⟩,⟨Z2576,Z7711,Z2576,Z2576⟩,Z3866⟩,⟨⟨(R u71 Z327 71),(R Z6130 u28 28),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1355,Z7096,Z1355,Z1355⟩,(R (R Z2877 u103 103) u127 127),Z4462⟩,⟨⟨(R (R (R Z623 u14 14) u29 29) u45 45),Z6606,(R (R (R Z623 u14 14) u29 29) u45 45),(R (R (R Z623 u14 14) u29 29) u45 45)⟩,⟨Z1640,Z7240,Z1640,Z1640⟩,Z3333,(R (R Z4957 u14 14) u107 107)⟩,⟨⟨Z864,Z6787,Z864,Z864⟩,⟨Z1914,Z7501,Z1914,Z1914⟩,Z3566,(R Z5185 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5678 u100 100) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1124 u118 118),Z6940,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2630,(R Z7752 u28 28),Z2630,Z2630⟩,(R Z4055 u14 14)⟩,⟨⟨(R u1 Z402 1),Z6226,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1389,Z7126,Z1389,Z1389⟩,(R u121 Z2956 121),(R (R Z4590 u45 45) u107 107)⟩,⟨⟨(R Z700 u110 110),Z6718,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1678 1),Z7271,(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z3386,(R (R Z5000 u14 14) u100 100)⟩,⟨⟨(R Z915 u90 90),Z6812,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z2105 u42 42) u45 45),(R Z7529 u28 28),(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,Z3644,(R Z5286 u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5794 u45 45) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1161 71),Z6984,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2666,(R Z7827 u44 44),Z2666,Z2666⟩,(R Z4130 u84 84)⟩,⟨⟨Z493,Z6322,Z493,Z493⟩,⟨(R (R u93 Z1495 93) u125 125),Z7161,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,(R u63 (R u57 Z3031 57) 63),Z4704⟩,⟨⟨(R u71 Z733 71),Z6741,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u102 Z1755 102),(R Z7392 u44 44),(R u102 Z1755 102),(R u102 Z1755 102)⟩,Z3446,(R Z5045 u14 14)⟩,⟨⟨Z958,(R Z6840 u28 28),Z958,Z958⟩,⟨(R u76 Z2284 76),(R Z7588 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3756,(R (R (R Z5373 u42 42) u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5469 u42 42),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R Z6870 u44 44),Z1023,Z1023⟩,⟨(R u57 Z2512 57),(R Z7629 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3830⟩,⟨⟨(R u102 Z292 102),Z6046,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1235,Z7046,Z1235,Z1235⟩,(R (R Z2744 u54 54) u61 61),(R Z4292 u90 90)⟩,⟨⟨(R u76 Z588 76),Z6466,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u93 Z1590 93),(R Z7211 u44 44),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u63 Z3228 63),(R (R Z4937 u14 14) u90 90)⟩,⟨⟨(R u1 Z825 1),Z6764,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1822,Z7462,Z1822,Z1822⟩,Z3521,(R (R Z5132 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5626 u45 45),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6903,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7727 u44 44),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3881⟩,⟨⟨(R u7 Z335 7),Z6162,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1364 u28 28),Z7101,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u120 (R u104 Z2923 104) 120),(R (R Z4480 u100 100) u107 107)⟩,⟨⟨(R u93 Z635 93),(R Z6638 u44 44),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R Z1654 u128 128),(R Z7249 u28 28),(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z3353,(R Z4964 u14 14)⟩,⟨⟨Z877,Z6792,Z877,Z877⟩,⟨(R u102 Z1957 102),Z7513,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3575,(R Z5214 u45 45)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5696 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,(R Z6949 u28 28),Z1129,Z1129⟩,⟨Z2637,(R (R Z7764 u28 28) u44 44),Z2637,Z2637⟩,(R (R Z4076 u14 14) u100 100)⟩,⟨⟨(R u65 Z431 65),Z6242,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,(R Z7131 u28 28),Z1393,Z1393⟩,(R u121 Z2963 121),(R Z4616 u107 107)⟩,⟨⟨(R Z704 u110 110),Z6723,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1695 65),(R Z7287 u44 44),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3413,(R (R Z5016 u14 14) u42 42)⟩,⟨⟨Z919,Z6817,Z919,Z919⟩,⟨(R u121 Z2126 121),(R Z7548 u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3651,(R Z5323 u90 90)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5962,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1171 71),(R Z6994 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2674,(R Z7851 u44 44),Z2674,Z2674⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨Z519,Z6354,Z519,Z519⟩,⟨(R (R u93 Z1499 93) u125 125),Z7170,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u121 Z3048 121),(R (R (R Z4909 u14 14) u84 84) u100 100)⟩,⟨⟨(R u71 Z742 71),Z6746,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1762 u100 100),Z7402,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z3470,(R (R Z5065 u45 45) u84 84)⟩,⟨⟨(R Z967 u84 84),(R Z6845 u28 28),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2336,(R (R Z7593 u28 28) u44 44),Z2336,Z2336⟩,Z3775,(R (R Z5380 u42 42) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5482 u45 45),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1056,(R Z6880 u44 44),Z1056,Z1056⟩,⟨(R u121 Z2541 121),(R Z7669 u44 44),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3854⟩,⟨⟨(R u7 Z305 7),(R Z6086 u44 44),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1276 121),Z7055,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2769 u118 118) u125 125),(R Z4322 u100 100)⟩,⟨⟨(R u76 Z592 76),(R Z6538 u28 28),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1614,Z7219,Z1614,Z1614⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z4943 u14 14) u90 90) u107 107)⟩,⟨⟨(R u65 Z845 65),Z6779,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1843 u40 40) u44 44),Z7471,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,Z3530,(R (R Z5151 u42 42) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5664 u42 42) u45 45) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1105,(R Z6913 u44 44),Z1105,Z1105⟩,⟨(R Z2608 u118 118),(R Z7739 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3886⟩,⟨⟨(R u7 Z340 7),Z6186,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1373,Z7107,Z1373,Z1373⟩,(R u57 Z2946 57),(R Z4494 u100 100)⟩,⟨⟨Z647,Z6666,Z647,Z647⟩,⟨(R Z1658 u128 128),(R Z7254 u28 28),(R Z1658 u128 128),(R Z1658 u128 128)⟩,Z3372,(R Z4985 u14 14)⟩,⟨⟨Z887,Z6799,Z887,Z887⟩,⟨(R u7 Z1992 7),Z7519,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3614,(R (R Z5249 u100 100) u107 107)⟩⟩,⟨⟨⟨Z87,(R (R Z5757 u42 42) u107 107),Z87,Z87⟩,⟨(R u7 Z1139 7),(R Z6961 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2652,(R Z7778 u44 44),Z2652,Z2652⟩,(R Z4102 u14 14)⟩,⟨⟨(R (R (R Z462 u12 12) u14 14) u42 42),Z6262,(R (R (R Z462 u12 12) u14 14) u42 42),(R (R (R Z462 u12 12) u14 14) u42 42)⟩,⟨(R u76 Z1439 76),Z7146,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4632 u45 45)⟩,⟨⟨(R u7 Z713 7),Z6729,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),Z7299,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3424,(R (R Z5025 u14 14) u107 107)⟩,⟨⟨Z926,(R Z6829 u28 28),Z926,Z926⟩,⟨(R Z2183 u110 110),Z7564,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3663,(R (R Z5344 u45 45) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5978,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1177,Z7007,Z1177,Z1177⟩,Z2681,(R Z4168 u84 84)⟩,⟨⟨(R Z545 u107 107),Z6374,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u126 Z1541 126),Z7181,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z4916 u14 14) u84 84)⟩,⟨⟨(R u71 Z749 71),Z6750,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1770,Z7415,Z1770,Z1770⟩,Z3498,(R (R (R Z5080 u45 45) u84 84) u90 90)⟩,⟨⟨Z973,Z6853,Z973,Z973⟩,⟨(R (R Z2346 u110 110) u125 125),Z7604,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3783,(R (R Z5392 u45 45) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5444 u42 42) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z982,(R Z6859 u44 44),Z982,Z982⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),(R Z7614 u44 44),(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,Z3805⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z6006,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1205 u56 56),Z7020,(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u120 Z2697 120),(R Z4222 u45 45)⟩,⟨⟨(R u76 Z580 76),(R Z6410 u28 28),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u63 Z1560 63),Z7194,(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z3107,(R (R Z4925 u14 14) u100 100)⟩,⟨⟨(R u76 Z790 76),Z6756,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1790,Z7436,Z1790,Z1790⟩,Z3506,(R Z5096 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5590 u45 45) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1072,Z6889,Z1072,Z1072⟩,⟨(R u121 Z2550 121),Z7706,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3862⟩,⟨⟨(R u7 Z317 7),Z6114,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z7081,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u120 Z2852 120),(R Z4438 u45 45)⟩,⟨⟨(R u76 Z598 76),(R Z6586 u44 44),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1635,(R Z7228 u28 28),Z1635,Z1635⟩,Z3323,(R (R Z4950 u14 14) u90 90)⟩,⟨⟨(R u65 Z854 65),Z6784,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1902 102),Z7494,(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z3550,(R Z5178 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5674 u100 100) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,Z6933,Z1114,Z1114⟩,⟨Z2620,(R Z7748 u28 28),Z2620,Z2620⟩,(R (R Z4052 u14 14) u84 84)⟩,⟨⟨(R u1 Z395 1),Z6206,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1385,Z7120,Z1385,Z1385⟩,(R u121 Z2952 121),(R Z4570 u42 42)⟩,⟨⟨Z690,Z6714,Z690,Z690⟩,⟨(R u1 Z1672 1),Z7262,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3382,(R (R Z4996 u14 14) u100 100)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6809,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2083,(R Z7525 u28 28),Z2083,Z2083⟩,Z3620,(R Z5271 u42 42)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5781 u42 42),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1148 7),Z6975,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2663,(R Z7814 u44 44),Z2663,Z2663⟩,(R Z4116 u14 14)⟩,⟨⟨(R u76 Z481 76),(R Z6310 u28 28),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u93 Z1479 93),Z7155,(R u93 Z1479 93),(R u93 Z1479 93)⟩,(R u57 Z3022 57),Z4676⟩,⟨⟨(R u7 Z722 7),Z6737,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u102 Z1743 102),(R Z7322 u28 28),(R u102 Z1743 102),(R u102 Z1743 102)⟩,Z3441,(R (R Z5034 u14 14) u45 45)⟩,⟨⟨Z941,Z6837,Z941,Z941⟩,⟨Z2207,Z7581,Z2207,Z2207⟩,Z3716,(R (R (R Z5355 u45 45) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5449 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z991 u28 28),Z6866,(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R (R u48 (R (R Z2479 u40 40) u44 44) 48) u64 64),Z7622,(R (R u48 (R (R Z2479 u40 40) u44 44) 48) u64 64),(R (R u48 (R (R Z2479 u40 40) u44 44) 48) u64 64)⟩,Z3823⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z6026,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u120 Z1217 120),Z7041,(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z2735,(R (R Z4266 u90 90) u100 100)⟩,⟨⟨(R u76 Z585 76),Z6442,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u93 Z1582 93),Z7202,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R Z3120 u128 128),(R Z4932 u14 14)⟩,⟨⟨(R u1 Z814 1),Z6761,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R Z7446 u28 28),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,Z3515,(R Z5122 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5611 u42 42),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,Z6899,Z1088,Z1088⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7714 u44 44),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3868⟩,⟨⟨(R u71 Z328 71),Z6134,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1358,(R Z7097 u28 28),Z1358,Z1358⟩,(R u120 (R u104 Z2910 104) 120),Z4464⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z6614 u44 44),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1643,Z7241,Z1643,Z1643⟩,Z3339,(R (R Z4958 u14 14) u45 45)⟩,⟨⟨Z866,(R Z6789 u44 44),Z866,Z866⟩,⟨(R Z1923 u103 103),(R Z7502 u28 28),(R Z1923 u103 103),(R Z1923 u103 103)⟩,Z3568,(R Z5188 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5681 u45 45) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1126 u118 118),Z6944,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2632,(R Z7753 u28 28),Z2632,Z2632⟩,(R (R Z4058 u14 14) u90 90)⟩,⟨⟨(R u65 Z415 65),Z6230,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,Z7127,Z1390,Z1390⟩,(R u121 Z2957 121),(R (R Z4592 u45 45) u107 107)⟩,⟨⟨(R Z701 u110 110),Z6719,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1689 65),(R Z7274 u44 44),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z3388,(R (R (R Z5012 u14 14) u42 42) u107 107)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6814 u44 44),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2115 121),(R Z7530 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3645,(R Z5288 u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5855,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1163 71),Z6985,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2668,(R Z7828 u44 44),Z2668,Z2668⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R Z514 u12 12),(R Z6334 u44 44),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R u93 Z1496 93) u125 125),Z7162,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,(R u57 Z3032 57),(R (R Z4904 u14 14) u84 84)⟩,⟨⟨(R u71 Z736 71),Z6742,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 Z1756 102),Z7398,(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z3447,(R Z5047 u14 14)⟩,⟨⟨Z961,(R Z6841 u28 28),Z961,Z961⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),(R Z7589 u28 28),(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,Z3762,(R (R (R Z5374 u42 42) u45 45) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5471 u42 42),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1044 u29 29),Z6871,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u57 Z2518 57),(R Z7644 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3833⟩,⟨⟨(R u102 Z293 102),(R Z6062 u28 28),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u57 Z1239 57),Z7047,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2761,(R Z4296 u90 90)⟩,⟨⟨(R u76 Z589 76),(R Z6478 u44 44),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u93 Z1591 93),Z7213,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u63 Z3231 63),(R (R Z4939 u14 14) u90 90)⟩,⟨⟨(R u1 Z827 1),(R Z6769 u28 28),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1828,Z7466,Z1828,Z1828⟩,Z3524,(R (R Z5133 u84 84) u100 100)⟩⟩,⟨⟨⟨Z35,(R Z5628 u45 45),Z35,Z35⟩,⟨(R (R Z1102 u30 30) u54 54),Z6904,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2589,(R Z7728 u44 44),Z2589,Z2589⟩,Z3882⟩,⟨⟨(R u7 Z336 7),Z6174,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1365 u28 28),Z7104,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z4490 u100 100)⟩,⟨⟨(R u93 Z637 93),Z6646,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R Z1655 u128 128),(R Z7250 u28 28),(R Z1655 u128 128),(R Z1655 u128 128)⟩,Z3355,(R (R Z4979 u14 14) u100 100)⟩,⟨⟨Z879,Z6793,Z879,Z879⟩,⟨(R u104 (R u102 Z1963 102) 104),Z7514,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,Z3579,Z5218⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5700 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),(R Z6955 u44 44),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2642,(R (R Z7765 u28 28) u44 44),Z2642,Z2642⟩,(R (R Z4082 u14 14) u42 42)⟩,⟨⟨Z436,Z6246,Z436,Z436⟩,⟨(R u76 Z1426 76),(R Z7135 u28 28),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R (R u121 Z2964 121) u125 125),(R Z4626 u45 45)⟩,⟨⟨Z705,Z6724,Z705,Z705⟩,⟨(R u65 Z1698 65),(R Z7288 u44 44),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3415,(R (R Z5017 u14 14) u42 42)⟩,⟨⟨Z921,Z6818,Z921,Z921⟩,⟨(R u121 Z2128 121),Z7550,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3656,(R (R Z5340 u90 90) u100 100)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5966,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u71 Z1172 71),(R (R Z6997 u28 28) u44 44),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2675,(R (R Z4158 u45 45) u84 84)⟩,⟨⟨(R u76 Z520 76),Z6358,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z7172,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u121 Z3059 121),(R (R (R Z4911 u14 14) u42 42) u84 84)⟩,⟨⟨(R u71 Z745 71),Z6747,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,Z7409,Z1765,Z1765⟩,Z3471,(R Z5071 u84 84)⟩,⟨⟨(R Z968 u84 84),(R Z6846 u28 28),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7594 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3776,(R (R (R Z5382 u45 45) u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5484 u45 45),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1058 93),Z6882,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u121 Z2542 121),(R Z7689 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3858⟩,⟨⟨(R u7 Z306 7),Z6090,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1277 121),Z7069,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2770 u118 118) u125 125),(R Z4330 u42 42)⟩,⟨⟨(R u76 Z593 76),(R Z6542 u28 28),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7220,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z3317,(R (R (R Z4944 u14 14) u45 45) u90 90)⟩,⟨⟨(R u65 Z847 65),Z6780,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1844 u40 40) u44 44),Z7472,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,Z3531,(R (R Z5152 u42 42) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5666 u42 42) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1107,Z6915,Z1107,Z1107⟩,⟨(R Z2611 u118 118),(R Z7741 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,(R Z3903 u84 84)⟩,⟨⟨(R u7 Z342 7),Z6190,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1375,(R Z7108 u28 28),Z1375,Z1375⟩,(R u57 Z2947 57),(R Z4498 u100 100)⟩,⟨⟨Z681,(R Z6690 u44 44),Z681,Z681⟩,⟨Z1659,(R Z7255 u28 28),Z1659,Z1659⟩,Z3373,(R Z4989 u14 14)⟩,⟨⟨Z888,Z6804,Z888,Z888⟩,⟨(R u7 Z1993 7),Z7520,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3615,(R Z5252 u100 100)⟩⟩,⟨⟨⟨Z88,(R (R Z5762 u42 42) u45 45),Z88,Z88⟩,⟨(R u7 Z1141 7),Z6963,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2657,(R Z7791 u44 44),Z2657,Z2657⟩,(R Z4104 u14 14)⟩,⟨⟨(R u76 Z467 76),(R Z6278 u44 44),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z7150,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z3018,(R Z4634 u45 45)⟩,⟨⟨(R u7 Z714 7),Z6730,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),Z7307,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3425,(R (R Z5027 u14 14) u107 107)⟩,⟨⟨Z928,Z6830,Z928,Z928⟩,⟨(R Z2185 u110 110),(R Z7568 u28 28),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3666,(R Z5347 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5982,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,Z7009,Z1182,Z1182⟩,Z2682,(R Z4170 u84 84)⟩,⟨⟨(R u76 Z575 76),Z6378,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u126 Z1542 126),Z7185,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z4917 u14 14) u84 84)⟩,⟨⟨(R u71 Z751 71),Z6751,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1771,Z7416,Z1771,Z1771⟩,Z3500,(R (R Z5082 u84 84) u90 90)⟩,⟨⟨Z974,Z6854,Z974,Z974⟩,⟨(R Z2347 u125 125),Z7606,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3784,(R (R Z5393 u45 45) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5445 u100 100) u107 107),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z983,Z6860,Z983,Z983⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),Z7615,(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,Z3806⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6014 u44 44),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1207 u56 56),(R Z7031 u44 44),(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R u120 Z2703 120),Z4232⟩,⟨⟨(R u76 Z581 76),Z6418,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1574 u29 29),Z7195,(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z3117,(R (R Z4927 u14 14) u42 42)⟩,⟨⟨(R u76 Z796 76),Z6757,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1791,Z7437,Z1791,Z1791⟩,Z3509,(R (R Z5115 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5592 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,Z6893,Z1076,Z1076⟩,⟨(R u121 Z2551 121),(R Z7708 u44 44),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3863⟩,⟨⟨(R u71 Z324 71),Z6118,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z7087,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u120 Z2855 120),Z4450⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z6594,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1637,Z7230,Z1637,Z1637⟩,Z3324,(R (R Z4954 u14 14) u100 100)⟩,⟨⟨(R u65 Z856 65),Z6785,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1903 102),(R Z7497 u44 44),(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z3563,(R Z5179 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5675 u100 100) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1116,Z6935,Z1116,Z1116⟩,⟨Z2623,(R (R Z7750 u28 28) u44 44),Z2623,Z2623⟩,(R Z4053 u14 14)⟩,⟨⟨(R u1 Z396 1),(R Z6218 u44 44),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1387,Z7121,Z1387,Z1387⟩,(R u121 Z2953 121),(R Z4582 u42 42)⟩,⟨⟨Z692,Z6715,Z692,Z692⟩,⟨(R u1 Z1674 1),(R Z7268 u44 44),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z3384,(R (R Z4997 u14 14) u100 100)⟩,⟨⟨(R Z913 u84 84),Z6810,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 Z2097 57),(R (R Z7527 u28 28) u44 44),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3633,(R Z5273 u42 42)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5784 u42 42),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1149 7),(R Z6982 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2664,Z7817,Z2664,Z2664⟩,(R Z4124 u84 84)⟩,⟨⟨Z484,Z6314,Z484,Z484⟩,⟨(R u93 Z1481 93),Z7156,(R u93 Z1481 93),(R u93 Z1481 93)⟩,(R u63 (R u57 Z3029 57) 63),Z4696⟩,⟨⟨(R u7 Z723 7),(R Z6738 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u102 Z1744 102),Z7367,(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z3443,(R Z5042 u14 14)⟩,⟨⟨Z943,Z6838,Z943,Z943⟩,⟨(R Z2210 u44 44),(R Z7584 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3719,(R (R Z5357 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5465 u42 42) u45 45),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z992 u28 28),Z6867,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2507,(R Z7627 u44 44),Z2507,Z2507⟩,Z3824⟩,⟨⟨(R Z270 u38 38),Z6030,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u120 Z1223 120),(R Z7043 u28 28),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4274 u42 42) u90 90)⟩,⟨⟨(R u76 Z586 76),Z6446,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1584,Z7204,Z1584,Z1584⟩,(R u126 Z3206 126),(R Z4933 u14 14)⟩,⟨⟨(R u1 Z817 1),Z6762,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z7449 u28 28) u44 44),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,Z3517,(R (R (R Z5128 u42 42) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5613 u42 42),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6900,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7716,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3875⟩,⟨⟨(R u71 Z330 71),Z6138,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1361,Z7099,Z1361,Z1361⟩,(R u120 Z2911 120),(R (R Z4474 u42 42) u100 100)⟩,⟨⟨(R u93 Z628 93),Z6622,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1644,(R Z7244 u44 44),Z1644,Z1644⟩,Z3351,(R Z4960 u14 14)⟩,⟨⟨Z873,Z6790,Z873,Z873⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z7508 u44 44),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,Z3570,(R Z5206 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5685 u45 45) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1127 u118 118),Z6946,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2634,(R Z7757 u28 28),Z2634,Z2634⟩,(R Z4062 u14 14)⟩,⟨⟨(R u65 Z418 65),Z6234,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,(R Z7129 u28 28),Z1391,Z1391⟩,(R u121 Z2961 121),(R Z4602 u107 107)⟩,⟨⟨(R Z702 u110 110),Z6720,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1692 65),Z7275,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3390,(R (R (R Z5013 u14 14) u42 42) u45 45)⟩,⟨⟨Z917,Z6815,Z917,Z917⟩,⟨(R u121 Z2117 121),Z7531,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3647,Z5301⟩⟩,⟨⟨⟨Z141,Z5954,Z141,Z141⟩,⟨(R u71 Z1167 71),Z6989,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2669,(R Z7829 u44 44),Z2669,Z2669⟩,(R (R Z4144 u84 84) u100 100)⟩,⟨⟨(R Z515 u12 12),Z6342,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z7167 u44 44),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,(R u57 Z3033 57),(R (R (R Z4905 u14 14) u84 84) u90 90)⟩,⟨⟨(R u71 Z739 71),(R Z6744 u44 44),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u102 Z1757 102),Z7399,(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z3449,(R Z5049 u14 14)⟩,⟨⟨(R Z964 u84 84),(R Z6842 u28 28),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2332,(R Z7590 u28 28),Z2332,Z2332⟩,Z3763,(R (R Z5376 u42 42) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5473 u45 45) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1046,(R Z6878 u44 44),Z1046,Z1046⟩,⟨(R u121 Z2535 121),(R Z7650 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3835⟩,⟨⟨(R Z294 u72 72),Z6066,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u57 Z1245 57),Z7051,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R Z2766 u118 118) u125 125),(R Z4306 u90 90)⟩,⟨⟨(R u76 Z590 76),Z6486,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1604 u127 127),Z7216,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z4940 u14 14) u90 90) u100 100)⟩,⟨⟨(R u65 Z840 65),Z6773,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1834,Z7467,Z1834,Z1834⟩,Z3525,(R (R Z5136 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5648,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1103,(R Z6907 u28 28),Z1103,Z1103⟩,⟨Z2602,(R Z7729 u44 44),Z2602,Z2602⟩,Z3883⟩,⟨⟨(R u7 Z337 7),Z6178,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1369,Z7105,Z1369,Z1369⟩,(R u57 Z2939 57),(R Z4491 u100 100)⟩,⟨⟨(R u93 Z641 93),Z6650,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1656 u128 128),(R Z7251 u28 28),(R Z1656 u128 128),(R Z1656 u128 128)⟩,Z3357,(R (R Z4981 u14 14) u42 42)⟩,⟨⟨Z882,Z6795,Z882,Z882⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z7515,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,Z3611,(R Z5237 u42 42)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5753 u42 42) u45 45) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),Z6957,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2645,(R Z7767 u28 28),Z2645,Z2645⟩,(R (R Z4086 u14 14) u107 107)⟩,⟨⟨Z440,(R Z6254 u28 28),Z440,Z440⟩,⟨Z1427,(R Z7136 u28 28),Z1427,Z1427⟩,(R u126 (R u121 Z2992 121) 126),(R Z4628 u45 45)⟩,⟨⟨(R u7 Z707 7),Z6725,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),(R Z7289 u44 44),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z3417,(R (R Z5019 u14 14) u42 42)⟩,⟨⟨Z922,(R Z6819 u28 28),Z922,Z922⟩,⟨Z2164,(R Z7561 u44 44),Z2164,Z2164⟩,Z3658,(R (R Z5342 u42 42) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z5970,(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u71 Z1174 71),(R Z6999 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2676,(R Z4166 u84 84)⟩,⟨⟨(R u76 Z522 76),(R Z6362 u28 28),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z7174,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R (R Z3069 u107 107) u127 127),(R (R (R Z4913 u14 14) u45 45) u84 84)⟩,⟨⟨(R u71 Z746 71),Z6748,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1767,Z7412,Z1767,Z1767⟩,Z3472,(R (R Z5075 u84 84) u90 90)⟩,⟨⟨Z969,(R Z6847 u28 28),Z969,Z969⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7595 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3778,(R (R Z5386 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5495,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1060 93),Z6884,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u121 Z2544 121),(R Z7690 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3859⟩,⟨⟨(R u7 Z314 7),Z6094,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z7070,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2825,Z4364⟩,⟨⟨(R u76 Z594 76),(R (R Z6554 u28 28) u44 44),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7223 u44 44),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z3319,(R (R Z4946 u14 14) u90 90)⟩,⟨⟨(R u65 Z849 65),Z6781,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,(R Z7483 u44 44),Z1871,Z1871⟩,Z3534,(R (R Z5155 u42 42) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5667 u42 42) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1108,Z6916,Z1108,Z1108⟩,⟨(R Z2612 u118 118),(R Z7745 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩,(R Z3939 u107 107)⟩,⟨⟨Z387,(R Z6194 u28 28),Z387,Z387⟩,⟨Z1378,Z7110,Z1378,Z1378⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4506 u100 100)⟩,⟨⟨Z683,(R Z6694 u44 44),Z683,Z683⟩,⟨(R u1 Z1663 1),(R Z7256 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z3375,(R (R (R Z4992 u14 14) u42 42) u100 100)⟩,⟨⟨Z897,Z6806,Z897,Z897⟩,⟨(R u7 Z1995 7),(R Z7522 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3616,(R Z5253 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5764 u42 42) u45 45),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),Z6964,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2660,(R Z7799 u44 44),Z2660,Z2660⟩,(R Z4106 u14 14)⟩,⟨⟨(R u76 Z470 76),Z6294,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u93 Z1475 93),Z7151,(R u93 Z1475 93),(R u93 Z1475 93)⟩,(R u63 (R u57 Z3019 57) 63),(R Z4642 u45 45)⟩,⟨⟨(R u7 Z716 7),Z6731,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,Z7309,Z1712,Z1712⟩,Z3427,(R (R Z5030 u14 14) u45 45)⟩,⟨⟨Z935,Z6831,Z935,Z935⟩,⟨(R Z2187 u110 110),Z7577,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3668,(R Z5348 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5990 u28 28),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1187,Z7014,Z1187,Z1187⟩,Z2686,(R Z4172 u84 84)⟩,⟨⟨(R u76 Z576 76),(R Z6386 u44 44),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u126 Z1546 126),Z7188,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4919 u14 14) u84 84)⟩,⟨⟨Z758,Z6752,Z758,Z758⟩,⟨Z1773,(R Z7419 u44 44),Z1773,Z1773⟩,Z3501,(R (R Z5084 u84 84) u90 90)⟩,⟨⟨Z976,Z6855,Z976,Z976⟩,⟨Z2401,(R Z7608 u44 44),Z2401,Z2401⟩,Z3789,(R Z5406 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5446 u45 45) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z986,Z6863,Z986,Z986⟩,⟨(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),Z7616,(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127)⟩,Z3809⟩,⟨⟨Z247,Z6018,Z247,Z247⟩,⟨Z1210,Z7034,Z1210,Z1210⟩,(R (R Z2716 u84 84) u100 100),Z4236⟩,⟨⟨(R u76 Z582 76),Z6422,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u93 Z1580 93),(R Z7198 u44 44),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z3118 u128 128),(R (R Z4929 u14 14) u45 45)⟩,⟨⟨(R (R Z808 u72 72) u112 112),Z6758,(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R Z7440 u44 44),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,Z3510,(R (R Z5117 u42 42) u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5593 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1079,Z6894,Z1079,Z1079⟩,⟨Z2560,Z7710,Z2560,Z2560⟩,Z3864⟩,⟨⟨(R u71 Z325 71),Z6122,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1341,Z7095,Z1341,Z1341⟩,(R u120 Z2858 120),Z4454⟩,⟨⟨(R (R Z621 u14 14) u45 45),Z6602,(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1638,(R Z7238 u28 28),Z1638,Z1638⟩,Z3326,(R (R Z4956 u14 14) u42 42)⟩,⟨⟨Z859,Z6786,Z859,Z859⟩,⟨(R u102 Z1905 102),Z7499,(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z3564,(R Z5181 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5676 u100 100) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1119,Z6939,Z1119,Z1119⟩,⟨Z2625,(R Z7751 u28 28),Z2625,Z2625⟩,(R Z4054 u14 14)⟩,⟨⟨(R u1 Z398 1),Z6222,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1388,Z7122,Z1388,Z1388⟩,(R u121 Z2955 121),(R Z4584 u42 42)⟩,⟨⟨Z695,Z6716,Z695,Z695⟩,⟨(R u1 Z1675 1),Z7270,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z3385,(R (R Z4998 u14 14) u100 100)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6811,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z2099 57),(R Z7528 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3642,(R Z5275 u42 42)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5790 u45 45) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1158 71),Z6983,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2665,(R Z7819 u44 44),Z2665,Z2665⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R Z491 u90 90),Z6318,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u93 Z1487 93),Z7157,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u63 (R u57 Z3030 57) 63),Z4702⟩,⟨⟨(R u7 Z725 7),Z6740,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1746,(R Z7379 u44 44),Z1746,Z1746⟩,Z3445,(R Z5043 u14 14)⟩,⟨⟨Z954,(R Z6839 u28 28),Z954,Z954⟩,⟨(R Z2212 u44 44),Z7586,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3722,(R (R Z5358 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5467 u42 42),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z996 u28 28),Z6868,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u57 Z2509 57),(R Z7628 u44 44),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3825⟩,⟨⟨(R u102 Z291 102),Z6042,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1229 u72 72) u84 84),Z7045,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4282 u45 45) u90 90)⟩,⟨⟨(R u76 Z587 76),Z6462,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1585,Z7206,Z1585,Z1585⟩,(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),(R Z4935 u14 14)⟩,⟨⟨(R u1 Z823 1),Z6763,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1821,(R Z7451 u28 28),Z1821,Z1821⟩,Z3519,(R (R (R Z5129 u84 84) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5615 u42 42),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6902,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7719 u44 44),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3880⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z6154 u44 44),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R Z1363 u28 28),Z7100,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u120 (R u104 Z2914 104) 120),(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R u93 Z631 93),Z6626,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1649,Z7246,Z1649,Z1649⟩,Z3352,(R Z4962 u14 14)⟩,⟨⟨Z875,Z6791,Z875,Z875⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z7512 u28 28),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,Z3572,Z5209⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5693 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1128 u118 118),Z6948,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2635,(R (R Z7763 u28 28) u44 44),Z2635,Z2635⟩,(R (R Z4074 u14 14) u100 100)⟩,⟨⟨(R u65 Z424 65),Z6238,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,(R Z7130 u28 28),Z1392,Z1392⟩,(R u121 Z2962 121),(R Z4614 u107 107)⟩,⟨⟨(R Z703 u110 110),(R Z6721 u28 28),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1694 65),(R Z7279 u44 44),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3412,(R (R Z5015 u14 14) u42 42)⟩,⟨⟨Z918,Z6816,Z918,Z918⟩,⟨(R u121 Z2119 121),Z7537,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3649,(R (R Z5319 u45 45) u90 90)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5958,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1169 71),Z6990,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2670,(R Z7849 u44 44),Z2670,Z2670⟩,(R (R Z4150 u42 42) u84 84)⟩,⟨⟨(R Z518 u12 12),Z6350,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z7168 u44 44),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,(R u121 Z3046 121),(R (R Z4906 u14 14) u84 84)⟩,⟨⟨(R u71 Z740 71),Z6745,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1758,Z7400,Z1758,Z1758⟩,Z3469,(R Z5052 u14 14)⟩,⟨⟨(R Z966 u84 84),(R (R Z6844 u28 28) u44 44),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2334,(R Z7591 u28 28),Z2334,Z2334⟩,Z3764,(R (R Z5378 u42 42) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5477 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1051 93),(R Z6879 u44 44),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 Z2538 121),Z7665,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3840⟩,⟨⟨(R u7 Z304 7),Z6070,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z7052,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R (R Z2767 u118 118) u125 125),(R Z4308 u90 90)⟩,⟨⟨(R u76 Z591 76),(R Z6534 u28 28),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1606,(R Z7217 u28 28),Z1606,Z1606⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z4942 u14 14) u42 42) u90 90)⟩,⟨⟨(R u65 Z843 65),Z6776,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z7470 u44 44),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,Z3528,(R (R (R Z5149 u42 42) u45 45) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5663 u42 42) u100 100) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1104,Z6910,Z1104,Z1104⟩,⟨(R Z2607 u118 118),(R (R Z7737 u28 28) u44 44),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3884⟩,⟨⟨(R u7 Z339 7),Z6182,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1372,Z7106,Z1372,Z1372⟩,(R u57 Z2941 57),(R Z4492 u100 100)⟩,⟨⟨(R u93 Z644 93),(R Z6658 u44 44),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1657 u128 128),(R (R Z7253 u28 28) u44 44),(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z3359,(R (R Z4983 u14 14) u45 45)⟩,⟨⟨Z884,(R Z6796 u28 28),Z884,Z884⟩,⟨(R u7 Z1990 7),(R Z7518 u44 44),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3613,(R Z5239 u45 45)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5755 u42 42) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1137 7),Z6960,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2647,(R Z7768 u28 28),Z2647,Z2647⟩,(R Z4099 u14 14)⟩,⟨⟨(R (R Z461 u12 12) u14 14),Z6258,(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨(R u76 Z1430 76),Z7145,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4630 u45 45)⟩,⟨⟨(R u7 Z710 7),(R Z6727 u44 44),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),Z7293,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3422,(R (R (R Z5021 u14 14) u45 45) u107 107)⟩,⟨⟨Z924,Z6822,Z924,Z924⟩,⟨Z2177,(R Z7562 u44 44),Z2177,Z2177⟩,Z3661,(R (R Z5343 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5974,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),Z7002,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2680,(R Z4167 u84 84)⟩,⟨⟨(R u76 Z525 76),Z6370,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z7179,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,Z3071,(R (R Z4915 u14 14) u84 84)⟩,⟨⟨(R u71 Z748 71),Z6749,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1768,(R Z7413 u28 28),Z1768,Z1768⟩,Z3489,(R (R (R Z5078 u42 42) u84 84) u90 90)⟩,⟨⟨Z971,Z6848,Z971,Z971⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7596 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3780,(R (R Z5391 u45 45) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5504,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1064 93),Z6886,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u121 Z2547 121),(R (R Z7693 u28 28) u44 44),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3860⟩,⟨⟨(R u7 Z315 7),Z6098,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z7075,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u63 Z2836 63),(R Z4422 u100 100)⟩,⟨⟨(R u76 Z595 76),(R Z6562 u28 28),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7224,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z3320,(R (R Z4947 u14 14) u90 90)⟩,⟨⟨(R u65 Z851 65),Z6782,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1893 u38 38) u45 45),Z7490,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,Z3545,(R (R Z5159 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5670 u42 42) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1110,Z6925,Z1110,Z1110⟩,⟨Z2613,(R Z7746 u28 28),Z2613,Z2613⟩,Z3967⟩,⟨⟨(R u1 Z389 1),Z6198,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1381,Z7116,Z1381,Z1381⟩,(R u121 Z2949 121),(R Z4508 u100 100)⟩,⟨⟨Z684,Z6710,Z684,Z684⟩,⟨(R u1 Z1666 1),Z7257,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z3376,(R (R (R Z4993 u14 14) u100 100) u107 107)⟩,⟨⟨Z909,Z6807,Z909,Z909⟩,⟨(R u7 Z1996 7),(R Z7523 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3617,(R (R Z5268 u42 42) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5766 u42 42) u45 45),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),Z6965,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2661,Z7806,Z2661,Z2661⟩,(R Z4107 u14 14)⟩,⟨⟨(R u76 Z477 76),Z6298,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u93 Z1476 93),Z7152,(R u93 Z1476 93),(R u93 Z1476 93)⟩,(R u57 Z3020 57),(R Z4644 u45 45)⟩,⟨⟨(R u7 Z719 7),Z6733,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1715,(R Z7310 u28 28),Z1715,Z1715⟩,Z3428,(R (R Z5031 u14 14) u45 45)⟩,⟨⟨Z938,Z6832,Z938,Z938⟩,⟨(R Z2188 u110 110),(R Z7578 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3670,(R (R (R Z5353 u42 42) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5998,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1193,Z7016,Z1193,Z1193⟩,(R u120 Z2693 120),(R Z4182 u84 84)⟩,⟨⟨(R u76 Z578 76),Z6394,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1553,Z7189,Z1553,Z1553⟩,Z3105,(R (R Z4921 u14 14) u90 90)⟩,⟨⟨(R (R Z779 u12 12) u14 14),Z6753,(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1787,Z7420,Z1787,Z1787⟩,Z3503,(R (R Z5086 u84 84) u90 90)⟩,⟨⟨Z977,Z6856,Z977,Z977⟩,⟨(R u63 (R u48 Z2407 48) 63),Z7610,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3801,(R Z5408 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18946 ok18946)
