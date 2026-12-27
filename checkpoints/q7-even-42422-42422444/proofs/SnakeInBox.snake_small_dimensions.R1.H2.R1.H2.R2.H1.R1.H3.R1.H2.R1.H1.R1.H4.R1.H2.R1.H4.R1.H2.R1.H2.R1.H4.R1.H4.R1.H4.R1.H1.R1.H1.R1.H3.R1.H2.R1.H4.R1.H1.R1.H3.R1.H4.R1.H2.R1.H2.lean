import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s27264 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8456192011) (lf 57349) (lf 57349)) (node (lf 15369281699) (lf 98962892079156) (lf 15369281699) (lf 15369281699)) (node (lf 12101532530700077006856) (lf 7305577260705321746440) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 3178765) (lf 828753601907441700) (lf 3178765) (lf 3178765))) (node (node (lf 79174032212100) (lf 123152148201483) (lf 79174032212100) (lf 79174032212100)) (node (lf 103915460059301) (lf 963870381587365942) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728661) (lf 999900281473581064) (lf 1728661) (lf 1728661)) (node (lf 3375425) (lf 7453376415266868084784) (lf 3375425) (lf 3375425))) (node (node (lf 3422740499) (lf 864776895194464284) (lf 3422740499) (lf 3422740499)) (node (lf 65425170161703) (lf 1117018059967332410) (lf 65425170161703) (lf 65425170161703)) (node (lf 69825498701911) (lf 8191120057635816423436) (lf 69825498701911) (lf 69825498701911)) (lf 3416479)) (node (node (lf 1279038238836817932) (lf 981879282807029804) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691421873) (lf 8412697194487219961932) (lf 106115691421873) (lf 106115691421873)) (node (lf 630829) (lf 8560181044298291658772) (lf 630829) (lf 630829)) (lf 819754091852234763))) (node (node (node (lf 1335429) (lf 1116998269764829248) (lf 1335429) (lf 1335429)) (node (lf 10847144912192639614982) (lf 1026919677798449204) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436448781) (lf 8559964864919107715080) (lf 5436448781) (lf 5436448781)) (node (lf 3195163) (lf 7453340379872779288612) (lf 3195163) (lf 3195163))) (node (node (lf 95117487743109) (lf 136347495743499) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228243499) (lf 8412697182392592056374) (lf 4228243499) (lf 4228243499)) (node (lf 14430134471) (lf 8560181037701221892104) (lf 14430134471) (lf 14430134471)) (node (lf 3260747) (lf 1044943977549987910) (lf 3260747) (lf 3260747))) (node (node (lf 99516339626131) (lf 8043699236229295472668) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802505322647) (lf 9150503900445091135552) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843297) (lf 5682272796012252938260) (lf 1843297) (lf 1843297)) (lf 85771235573788)) (node (node (lf 516127) (lf 1026915279751938092) (lf 516127) (lf 516127)) (node (lf 13624729795) (lf 1008923972731666518) (lf 13624729795) (lf 13624729795)) (node (lf 1728691) (lf 7305676347593705472022) (lf 1728691) (lf 1728691)) (lf 98965107032116))) (node (node (node (lf 2483101701) (lf 9328967752) (lf 2483101701) (lf 2483101701)) (node (lf 12416491657) (lf 8265123228703135580212) (lf 12416491657) (lf 12416491657)) (node (lf 5436465223) (lf 7674584199774221926408) (lf 5436465223) (lf 5436465223)) (node (lf 3162411) (lf 7305793449980110340134) (lf 3162411) (lf 3162411))) (node (node (lf 385055) (lf 8412490002516081475612) (lf 385055) (lf 385055)) (node (lf 1450129) (lf 1026926274868150330) (lf 1450129) (lf 1450129)) (node (lf 16644833494) (lf 7305577262904345001996) (lf 16644833494) (lf 16644833494)) (node (lf 3162463) (lf 8560289153779092930622) (lf 3162463) (lf 3162463))) (node (node (lf 118209782210711) (lf 981870489130188828) (lf 118209782210711) (lf 118209782210711)) (node (lf 1116998273120780468) (lf 1026926275002662976) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 55531981545509) (lf 828747003763834900) (lf 55531981545509) (lf 55531981545509)) (lf 1026906486276390940)) (node (node (lf 794653) (lf 963864886713696300) (lf 794653) (lf 794653)) (node (lf 15369609413) (lf 9150612004428334268512) (lf 15369609413) (lf 15369609413)) (node (lf 136356019486902) (lf 8560145016600784257046) (lf 136356019486902) (lf 136356019486902)) (lf 981884783653765174))) (node (node (node (lf 13221666949) (lf 117654589980683) (lf 13221666949) (lf 13221666949)) (node (lf 10994520702000933650442) (lf 963870381587251254) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15101206673) (lf 7453250292487068925960) (lf 15101206673) (lf 15101206673)) (node (lf 3522869) (lf 8560145027595900534826) (lf 3522869) (lf 3522869))) (node (node (lf 3288473609) (lf 819740897981153308) (lf 3288473609) (lf 3288473609)) (node (lf 169328347856916) (lf 112158642372666) (lf 169328347856916) (lf 169328347856916)) (node (lf 999920078253801626) (lf 7010456379322219577356) (lf 999920078253801626) (lf 999920078253801626)) (lf 3482023)) (node (node (lf 85232590957989897477251082) (lf 8043591158634331406380) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823350956091) (lf 117656200593480) (lf 69823350956091) (lf 69823350956091)) (node (lf 1908841) (lf 7674638249566820237332) (lf 1908841) (lf 1908841)) (lf 94561892663307)) (node (node (lf 11476983971) (lf 7084369478396991160372) (lf 11476983971) (lf 11476983971)) (node (lf 117661100425350) (lf 7010393326728413020168) (lf 117661100425350) (lf 117661100425350)) (node (lf 1720444884563509310) (lf 828753601236353050) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 9328721978)))) (node (node (node (node (lf 548869) (lf 105562444988480) (lf 548869) (lf 548869)) (node (lf 11611185285) (lf 7527136372163099492404) (lf 11611185285) (lf 11611185285)) (node (lf 12175256455500754599946) (lf 8559955857719852957704) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 3326221) (lf 7010528450110397169700) (lf 3326221) (lf 3326221))) (node (node (lf 352267) (lf 123154363039840) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 100062403821622) (lf 97318390243469) (lf 97318390243469)) (node (lf 120960373522580) (lf 7453340364479616499720) (lf 120960373522580) (lf 120960373522580)) (node (lf 3547567) (lf 891817192172601406) (lf 3547567) (lf 3547567))) (node (node (lf 10403094675) (lf 8265006121918684200988) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091763) (lf 136347898544186) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825364418639) (lf 8560081960708442816524) (lf 69825364418639) (lf 69825364418639)) (lf 3441023)) (node (node (lf 121506572230797) (lf 94566456180780) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115624304824) (lf 9150593979034708475980) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638077617) (lf 8560226080294565445652) (lf 15638077617) (lf 15638077617)) (lf 864790093830291508))) (node (node (node (lf 1335431) (lf 105562445430848) (lf 1335431) (lf 1335431)) (node (lf 100066766635142) (lf 8043699249423435006004) (lf 100066766635142) (lf 100066766635142)) (node (lf 114912724082829) (lf 7010456377123196321800) (lf 114912724082829) (lf 114912724082829)) (node (lf 3440925) (lf 7453250308979743342630) (lf 3440925) (lf 3440925))) (node (node (lf 95118293049477) (lf 9329164390) (lf 95118293049477) (lf 95118293049477)) (node (lf 11215908654132681342992) (lf 1008906378935009334) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14967038103) (lf 8191291192222633558024) (lf 14967038103) (lf 14967038103)) (node (lf 3211601) (lf 1044949475108126800) (lf 3211601) (lf 3211601))) (node (node (lf 10537312389) (lf 9150503880653881835548) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 8412679173491640680512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321425) (lf 828744804740546580) (lf 15101321425) (lf 15101321425)) (lf 85771235688476)) (node (node (lf 6375596059) (lf 7896125292435443646508) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 1117010363385954390) (lf 15235375299) (lf 15235375299)) (node (lf 8121147495) (lf 8560081966206000955414) (lf 8121147495) (lf 8121147495)) (lf 1116991671687872523))) (node (node (node (lf 4630618117) (lf 963882479503720524) (lf 4630618117) (lf 4630618117)) (node (lf 15637881009) (lf 8412724202890844700724) (lf 15637881009) (lf 15637881009)) (node (lf 6375989319) (lf 828753600028393480) (lf 6375989319) (lf 6375989319)) (node (lf 3309867) (lf 8191264187117543702566) (lf 3309867) (lf 3309867))) (node (node (lf 1187979) (lf 6715425576528734748700) (lf 1187979) (lf 1187979)) (node (lf 3959857203) (lf 112155286896698) (lf 3959857203) (lf 3959857203)) (node (lf 50033349713947) (lf 8559955859918876213260) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375457) (lf 7674755370644922777670) (lf 3375457) (lf 3375457))) (node (node (lf 963870386419851398) (lf 1008892086894460956) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1414164371814629402) (lf 105561572819008) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 128108474179749) (lf 7453178241490100633620) (lf 128108474179749) (lf 128108474179749)) (lf 1116978477548142599)) (node (node (lf 6510092305) (lf 981879285223211052) (lf 6510092305) (lf 6510092305)) (node (lf 1026932878448541828) (lf 1117015861346893920) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 25233924214) (lf 8191237156723686408214) (lf 25233924214) (lf 25233924214)) (lf 100064618659894))) (node (node (node (lf 188423) (lf 117656200593419) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 100062403706934) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839151171) (lf 828759097586614280) (lf 5839151171) (lf 5839151171)) (node (lf 3473719) (lf 8191264189316566958122) (lf 3473719) (lf 3473719))) (node (node (lf 5436219409) (lf 8043600157037493141532) (lf 5436219409) (lf 5436219409)) (node (lf 99517816152213) (lf 117654589980730) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810651) (lf 7674539165976971395084) (lf 1810651) (lf 1810651)) (lf 3473779)) (node (node (lf 120407060603027) (lf 810742499382820908) (lf 120407060603027) (lf 120407060603027)) (node (lf 96114251527134608588390430) (lf 119855223881800) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 66527500738633) (lf 909828289731313684) (lf 66527500738633) (lf 66527500738633)) (lf 963864887317676076)) (node (node (lf 15235113123) (lf 8043600170231632674868) (lf 15235113123) (lf 15235113123)) (node (lf 57729259987013) (lf 7674476113383164837896) (lf 57729259987013) (lf 57729259987013)) (node (lf 3252619) (lf 7453250302382673575962) (lf 3252619) (lf 3252619)) (lf 117657073008698)))) (node (node (node (node (lf 548875) (lf 963875882702389312) (lf 548875) (lf 548875)) (node (lf 15369281669) (lf 8412580087702768582708) (lf 15369281669) (lf 15369281669)) (node (lf 14698504387) (lf 6272568599774962565128) (lf 14698504387) (lf 14698504387)) (node (lf 3260687) (lf 7453277329477995986980) (lf 3260687) (lf 3260687))) (node (node (lf 1400971) (lf 125351171489803) (lf 1400971) (lf 1400971)) (node (lf 792728653582860428) (lf 918834386387435574) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 47834326425623) (lf 7305793433487435923464) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162439) (lf 1044939579503476798) (lf 3162439) (lf 3162439))) (node (node (lf 14161207443) (lf 864776898818342940) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 1008911876090298432) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025195735) (lf 909828289194442764) (lf 123710025195735) (lf 123710025195735)) (lf 9060286475)) (node (node (lf 990878240020267148) (lf 8043645201829859950636) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1597507) (lf 1026932873683042380) (lf 1597507) (lf 1597507)) (node (lf 811059) (lf 7010456384819777716246) (lf 811059) (lf 811059)) (lf 963869282075574283))) (node (node (node (lf 1597579) (lf 117656804573256) (lf 1597579) (lf 1597579)) (node (lf 15637733541) (lf 9150503893848021368884) (lf 15637733541) (lf 15637733541)) (node (lf 114912724033677) (lf 7674539163777948139528) (lf 114912724033677) (lf 114912724033677)) (node (lf 3195173) (lf 882806693175001126) (lf 3195173) (lf 3195173))) (node (node (lf 6346382602072256233604) (lf 6641602571436743295004) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953460909) (lf 1026920779055136822) (lf 12953460909) (lf 12953460909)) (node (lf 122609976533143) (lf 5682263784414951669772) (lf 122609976533143) (lf 122609976533143)) (node (lf 3359063) (lf 7453376422963449479230) (lf 3359063) (lf 3359063))) (node (node (lf 1237015) (lf 8412679153700431380508) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 8265123235300205346880) (lf 106115288719541) (lf 106115288719541)) (node (lf 6913040483) (lf 7453160227091591118868) (lf 6913040483) (lf 6913040483)) (lf 963856087935844363)) (node (node (lf 10671579287) (lf 918828888829296684) (lf 10671579287) (lf 10671579287)) (node (lf 55530236715075) (lf 1008926171754922074) (lf 55530236715075) (lf 55530236715075)) (node (lf 8523800663) (lf 909828289865531414) (lf 8523800663) (lf 8523800663)) (lf 100059450884107))) (node (node (node (lf 9463472261) (lf 1117004867103031372) (lf 9463472261) (lf 9463472261)) (node (lf 1044936280432230564) (lf 1026919677932896308) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 53331750363153) (lf 7453232278088559411208) (lf 53331750363153) (lf 53331750363153)) (node (lf 3244337) (lf 8560081977201117233194) (lf 3244337) (lf 3244337))) (node (node (lf 1302663) (lf 7527082315773431414812) (lf 1302663) (lf 1302663)) (node (lf 12282405043) (lf 125351037042746) (lf 12282405043) (lf 12282405043)) (node (lf 1558295504352788506) (lf 7231799293808627335180) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3514795)) (node (node (lf 188425) (lf 1116978477548748828) (lf 188425) (lf 188425)) (node (lf 12953559213) (lf 1026932871938015304) (lf 12953559213) (lf 12953559213)) (node (lf 127558718357668) (lf 828753600833699860) (lf 127558718357668) (lf 127558718357668)) (lf 85770967695388)) (node (node (lf 2885984291) (lf 1008900882987483180) (lf 2885984291) (lf 2885984291)) (node (lf 56630151028807) (lf 136347898544230) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712016057) (lf 8191246163922941165590) (lf 16712016057) (lf 16712016057)) (lf 1116992772475125814))) (node (node (node (lf 1237127) (lf 119853613269003) (lf 1237127) (lf 1237127)) (node (lf 3020251173) (lf 7896071254737473241142) (lf 3020251173) (lf 3020251173)) (node (lf 1728707) (lf 7674638242969750470664) (lf 1728707) (lf 1728707)) (node (lf 3440955) (lf 891813893100847152) (lf 3440955) (lf 3440955))) (node (node (lf 11879456905) (lf 819740902544556060) (lf 11879456905) (lf 11879456905)) (node (lf 103915996881045) (lf 1026940568519524410) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101305037) (lf 6272640659568023879692) (lf 15101305037) (lf 15101305037)) (lf 3408249)) (node (node (lf 981871590655615114) (lf 7527091331768779194412) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12886466742) (lf 123153758814280) (lf 12886466742) (lf 12886466742)) (node (lf 2040041) (lf 7453340371076686266388) (lf 2040041) (lf 2040041)) (lf 1008900883859898412)) (node (node (lf 55528894275619) (lf 9150404814656219037748) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729259986953) (lf 5682263782215928414216) (lf 57729259986953) (lf 57729259986953)) (node (lf 3449251) (lf 891813891624452122) (lf 3449251) (lf 3449251)) (lf 123154631229498)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026926274868150283) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 918833285130944564) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 7305586267904576503816) (lf 44535388921869) (lf 44535388921869)) (node (lf 3277079) (lf 909828290805055524) (lf 3277079) (lf 3277079))) (node (node (lf 80999653353768227677749252) (lf 1117018061242564708) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 8412679167994082541622) (lf 3288719403) (lf 3288719403)) (node (lf 12618104422856248672326) (lf 8560172030501967134728) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3342663) (lf 1044942878038360132) (lf 3342663) (lf 3342663))) (node (node (lf 1220629) (lf 1008892084880998428) (lf 1220629) (lf 1220629)) (node (lf 105015642841239) (lf 105561572573248) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008928926708973726) (lf 7453340366678639755276) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 774704907143184412)) (node (node (lf 990895282651824268) (lf 864785694911365164) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 13356277955) (lf 8265123247394833252438) (lf 13356277955) (lf 13356277955)) (node (lf 2023635) (lf 828753600967917590) (lf 2023635) (lf 2023635)) (lf 1008905281637974068))) (node (node (node (lf 7158066364012550996100) (lf 125353386082376) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637880999) (lf 8412679166894570913844) (lf 15637880999) (lf 15637880999)) (node (lf 990906280989769868) (lf 6493992579054663139336) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3227943) (lf 999900283486847014) (lf 3227943) (lf 3227943))) (node (node (lf 7527046286980775231620) (lf 774704902646890524) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953460909) (lf 918839882200645690) (lf 12953460909) (lf 12953460909)) (node (lf 1843415) (lf 6493920523659648335884) (lf 1843415) (lf 1843415)) (node (lf 3391835) (lf 7674755366246876266558) (lf 3391835) (lf 3391835))) (node (node (lf 84023517546408279781031942) (lf 8265123215508996046876) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711622839) (lf 8412724209487914467392) (lf 16711622839) (lf 16711622839)) (node (lf 1859779) (lf 6051225691885624573972) (lf 1859779) (lf 1859779)) (lf 1008892087498440732)) (node (node (lf 14966579351) (lf 8265105209906579554348) (lf 14966579351) (lf 14966579351)) (node (lf 11953940559313576148996) (lf 1117012562409209946) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986667575) (lf 7305766419586253045782) (lf 7986667575) (lf 7986667575)) (lf 100064618414134))) (node (node (node (lf 10000375941) (lf 1008923970718318603) (lf 10000375941) (lf 10000375941)) (node (lf 1044936280432214152) (lf 98964503052340) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 12396644407632502259728) (lf 6494019600652427411464) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3391797) (lf 1044936280029069354) (lf 3391797) (lf 3391797))) (node (node (lf 139277) (lf 8412526031313100505116) (lf 139277) (lf 139277)) (node (lf 12282388627) (lf 963882476215304250) (lf 12282388627) (lf 12282388627)) (node (lf 122610245001371) (lf 6051225687487578062860) (lf 122610245001371) (lf 122610245001371)) (lf 3424615)) (node (node (lf 50031738724379) (lf 810742494819418156) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992669) (lf 1008923970718318664) (lf 12684992669) (lf 12684992669)) (node (lf 56631493189671) (lf 828755799856988180) (lf 56631493189671) (lf 56631493189671)) (lf 810742494416699403)) (node (node (lf 11208532131) (lf 1116987273641771052) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 6051162634893771505672) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 210015244697694) (lf 8560199059796312801302) (lf 210015244697694) (lf 210015244697694)) (lf 105557411708939))) (node (node (node (lf 4899020805) (lf 119856096591962) (lf 4899020805) (lf 4899020805)) (node (lf 11068262641749675245580) (lf 864791190858891318) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14430134419) (lf 882806691161735176) (lf 14430134419) (lf 14430134419)) (node (lf 3211583) (lf 7453340386469849055280) (lf 3211583) (lf 3211583))) (node (node (lf 1204243) (lf 1008892084880883740) (lf 1204243) (lf 1204243)) (node (lf 846776247694688404) (lf 123152148201530) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14832738461) (lf 828755799320117260) (lf 14832738461) (lf 14832738461)) (lf 3506553)) (node (node (lf 1946378261) (lf 819749698637578284) (lf 1946378261) (lf 1946378261)) (node (lf 1581121) (lf 136347898544200) (lf 1581121) (lf 1581121)) (node (lf 15235375275) (lf 7674728321559367811092) (lf 15235375275) (lf 15235375275)) (lf 1116987274648551468)) (node (node (lf 10773132750418740527108) (lf 918833285130829876) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729796874249) (lf 6493920521460625080328) (lf 57729796874249) (lf 57729796874249)) (node (lf 3178761) (lf 7453340374375221149722) (lf 3178761) (lf 3178761)) (lf 9328967738))))) (node (node (node (node (node (lf 90117) (lf 9329164346) (lf 90117) (lf 90117)) (node (lf 125905692565667) (lf 1116991671687921716) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 7453151213295266594824) (lf 1663051) (lf 1663051)) (node (lf 3195149) (lf 7010510435711887654948) (lf 3195149) (lf 3195149))) (node (node (lf 1138699) (lf 123154631278688) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 981884780365283382) (lf 95119232770189) (lf 95119232770189)) (node (lf 1810629) (lf 1044936277747367944) (lf 1810629) (lf 1810629)) (node (lf 3408193) (lf 7674737344151785357360) (lf 3408193) (lf 3408193))) (node (node (lf 5570224147) (lf 7527136358968959959068) (lf 5570224147) (lf 5570224147)) (node (lf 11437512784544503578662) (lf 125352782102586) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701903) (lf 8560054939110678544396) (lf 69825498701903) (lf 69825498701903)) (lf 3359103)) (node (node (lf 86322065875085) (lf 1008900880973905964) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691389105) (lf 9150566957436944203852) (lf 106115691389105) (lf 106115691389105)) (node (lf 1908945) (lf 7674755343157132083220) (lf 1908945) (lf 1908945)) (lf 98959939239947))) (node (node (node (lf 1597573) (lf 1116998268757737483) (lf 1597573) (lf 1597573)) (node (lf 10847144912193109417990) (lf 1116991671688036404) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12248998395249496195084) (lf 6125012661583527231496) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 3244315) (lf 8560145024297365651492) (lf 3244315) (lf 3244315))) (node (node (lf 112709673787525) (lf 136348770959462) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228243495) (lf 9150566945342316298294) (lf 4228243495) (lf 4228243495)) (node (lf 14430134423) (lf 7674755336560062316552) (lf 14430134423) (lf 14430134423)) (node (lf 3342667) (lf 936859785516154954) (lf 3342667) (lf 3342667))) (node (node (lf 10537312403) (lf 8265060165114212745244) (lf 10537312403) (lf 10537312403)) (node (lf 135801968320663) (lf 918839885556187200) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338129) (lf 6124994653782087483412) (lf 6510338129) (lf 6510338129)) (lf 864776894657298443)) (node (node (lf 778271) (lf 94564845682732) (lf 778271) (lf 778271)) (node (lf 14161600707) (lf 1026938369630568534) (lf 14161600707) (lf 14161600707)) (node (lf 135255098540210) (lf 7453250300183650320406) (lf 135255098540210) (lf 135255098540210)) (lf 98962892029963))) (node (node (node (lf 4630585349) (lf 136348502523976) (lf 4630585349) (lf 4630585349)) (node (lf 15637880997) (lf 8412697181293080428596) (lf 15637880997) (lf 15637880997)) (node (lf 6376005711) (lf 8560027915313891016712) (lf 6376005711) (lf 6376005711)) (node (lf 3195179) (lf 7674728331454972461094) (lf 3195179) (lf 3195179))) (node (node (lf 647199) (lf 774704904660156444) (lf 647199) (lf 647199)) (node (lf 12953460881) (lf 105559961894970) (lf 12953460881) (lf 12953460881)) (node (lf 1794139) (lf 7453151215494289850380) (lf 1794139) (lf 1794139)) (node (lf 3277151) (lf 7674737355146901635140) (lf 3277151) (lf 3277151))) (node (node (lf 819742003734659206) (lf 8412724189696705167388) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638576050203) (lf 9150611986836148224064) (lf 34638576050203) (lf 34638576050203)) (node (lf 57731139018789) (lf 7010456383720266088468) (lf 57731139018789) (lf 57731139018789)) (lf 85770967498780)) (node (node (lf 6510092317) (lf 8265123224305089069100) (lf 6510092317) (lf 6510092317)) (node (lf 13758931077) (lf 1026943868799320160) (lf 13758931077) (lf 13758931077)) (node (lf 2039929) (lf 7305793441184017317910) (lf 2039929) (lf 2039929)) (lf 1008906381149601846))) (node (node (node (lf 13221798021) (lf 1117010364392734806) (lf 13221798021) (lf 13221798021)) (node (lf 11611234467) (lf 981884780365168694) (lf 11611234467) (lf 11611234467)) (node (lf 123159329734800) (lf 7674611221371986198536) (lf 123159329734800) (lf 123159329734800)) (node (lf 3359031) (lf 7453367404769078444074) (lf 3359031) (lf 3359031))) (node (node (lf 5435957257) (lf 7084369465202851627036) (lf 5435957257) (lf 5435957257)) (node (lf 1387137825643986964) (lf 981902372551442490) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 990912328639266970) (lf 7231817308207136849932) (lf 990912328639266970) (lf 990912328639266970)) (lf 3359091)) (node (node (lf 85232590957989897410068490) (lf 8264952087519248678956) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956087) (lf 1008926169741606984) (lf 69823350956087) (lf 69823350956087)) (node (lf 66527500755045) (lf 855785094202769428) (lf 66527500755045) (lf 66527500755045)) (lf 94567328596012)) (node (node (lf 12013854883) (lf 819754093060210740) (lf 12013854883) (lf 12013854883)) (node (lf 13356253318) (lf 7231754255613330292744) (lf 13356253318) (lf 13356253318)) (node (lf 3187075) (lf 7010510430214329516058) (lf 3187075) (lf 3187075)) (lf 112159246352442)))) (node (node (node (node (lf 548871) (lf 918839886160166976) (lf 548871) (lf 548871)) (node (lf 15369347237) (lf 7896071253637961613364) (lf 15369347237) (lf 15369347237)) (node (lf 120410282221763) (lf 5682272789415183171592) (lf 120410282221763) (lf 120410282221763)) (node (lf 3162383) (lf 7453250307880231714852) (lf 3162383) (lf 3162383))) (node (node (lf 614411) (lf 123153758814219) (lf 614411) (lf 614411)) (node (lf 103915728511117) (lf 1116992771199664182) (lf 103915728511117) (lf 103915728511117)) (node (lf 1761367) (lf 7674701293364533772296) (lf 1761367) (lf 1761367)) (node (lf 3178821) (lf 909831590682116158) (lf 3178821) (lf 3178821))) (node (node (lf 12013707411) (lf 8412580074508629049372) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 918839882200711232) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825364418591) (lf 855785093665898508) (lf 69825364418591) (lf 69825364418591)) (lf 3506559)) (node (node (lf 103914386137229) (lf 864785691287486508) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115624304816) (lf 1008918475173527628) (lf 106115624304816) (lf 106115624304816)) (node (lf 15570960560) (lf 8560289130689348747284) (lf 15570960560) (lf 15570960560)) (lf 98965106786356))) (node (node (node (lf 1597575) (lf 112159246352456) (lf 1597575) (lf 1597575)) (node (lf 11879637157) (lf 8265060178308352278580) (lf 11879637157) (lf 11879637157)) (node (lf 121509793849541) (lf 7231817306008113594376) (lf 121509793849541) (lf 121509793849541)) (node (lf 3490077) (lf 828759099599880230) (lf 3490077) (lf 3490077))) (node (node (lf 112710479093893) (lf 136348502573176) (lf 112710479093893) (lf 112710479093893)) (node (lf 1369121227842879504) (lf 9150593966940080570422) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16577650887) (lf 8560226073697495678984) (lf 16577650887) (lf 16577650887)) (node (lf 3244369) (lf 7305793463174249873470) (lf 3244369) (lf 3244369))) (node (node (lf 12147990677) (lf 918820094346887196) (lf 12147990677) (lf 12147990677)) (node (lf 9076626847213796245654) (lf 963875880219361344) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305041) (lf 7010438369321756573716) (lf 15101305041) (lf 15101305041)) (lf 918820094950866972)) (node (node (lf 4228112407) (lf 8043699245025388494892) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 117656200724566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8121147479) (lf 855785094336987158) (lf 8121147479) (lf 8121147479)) (lf 1116991672963498036))) (node (node (node (lf 2483200005) (lf 1026932874555457612) (lf 2483200005) (lf 2483200005)) (node (lf 15637815433) (lf 1008905279423381556) (lf 15637815433) (lf 15637815433)) (node (lf 1712209) (lf 7010510420318724866056) (lf 1712209) (lf 1712209)) (node (lf 3457325) (lf 828759099868315690) (lf 3457325) (lf 3457325))) (node (node (lf 1187975) (lf 810733698726395932) (lf 1187975) (lf 1187975)) (node (lf 3557187619) (lf 117653516124218) (lf 3557187619) (lf 3557187619)) (node (lf 1558297154224275530) (lf 5682272791614206427148) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3408225) (lf 8191264204709729747014) (lf 3408225) (lf 3408225))) (node (node (lf 7896026205551422750854) (lf 1026906483793362972) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1414164371814563866) (lf 1116998269160849472) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 127558718603460) (lf 7674539170375017906196) (lf 127558718603460) (lf 127558718603460)) (lf 1116978478555529244)) (node (node (lf 10625756967207314882576) (lf 8412724198492798189612) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 1630279) (lf 1117018059967348836) (lf 1630279) (lf 1630279)) (node (lf 25233924200) (lf 8560172038198548529174) (lf 25233924200) (lf 25233924200)) (lf 100062403674123))) (node (node (node (lf 319495) (lf 117657073336406) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 1116992771199549494) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839151123) (lf 7231916385199915925512) (lf 5839151123) (lf 5839151123)) (node (lf 3522871) (lf 8560199070791429079082) (lf 3522871) (lf 3522871))) (node (node (lf 9731940489) (lf 8264961085922410414108) (lf 9731940489) (lf 9731940489)) (node (lf 103916265447589) (lf 1117010363385823290) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832853197) (lf 7010501415318493364236) (lf 14832853197) (lf 14832853197)) (lf 3539315)) (node (node (lf 120407194820755) (lf 819749694074175532) (lf 120407194820755) (lf 120407194820755)) (node (lf 96114251522628260181950494) (lf 1026943867054456904) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 16712016101) (lf 936849887495585812) (lf 16712016101) (lf 16712016101)) (lf 963864887586111532)) (node (node (lf 8338730055520019054755) (lf 8264961099116549947444) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 8190984947447971807240) (lf 40136939708425) (lf 40136939708425)) (node (lf 3318163) (lf 7674611231267590848538) (lf 3318163) (lf 3318163)) (lf 119852807700491)))) (node (node (node (node (lf 286739) (lf 981890277923356683) (lf 286739) (lf 286739)) (node (lf 125905692565637) (lf 864790091347263540) (lf 125905692565637) (lf 125905692565637)) (node (lf 981896882577490058) (lf 6493929528659879837704) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3293455) (lf 8560081973902582349860) (lf 3293455) (lf 3293455))) (node (node (lf 1663115) (lf 125353654534244) (lf 1663115) (lf 1663115)) (node (lf 846773498580123788) (lf 9150503894947532996662) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 65427317907527) (lf 7453367386077380771848) (lf 65427317907527) (lf 65427317907527)) (node (lf 3211591) (lf 891820490707484740) (lf 3211591) (lf 3211591))) (node (node (lf 12013756563) (lf 918820090991411228) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 1026926274868215872) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025195679) (lf 936849886958714892) (lf 123710025195679) (lf 123710025195679)) (lf 117656804573195)) (node (node (lf 990895282651873428) (lf 8265006130714777223212) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4765294659) (lf 1117004865827815500) (lf 4765294659) (lf 4765294659)) (node (lf 679987) (lf 7453178242589612261398) (lf 679987) (lf 679987)) (lf 963869285632622644))) (node (node (node (lf 1335443) (lf 119855827861576) (lf 1335443) (lf 1335443)) (node (lf 12416589991) (lf 918833288486420532) (lf 12416589991) (lf 12416589991)) (node (lf 121510062301325) (lf 8559982879317617229832) (lf 121510062301325) (lf 121510062301325)) (node (lf 3227941) (lf 891813892429758502) (lf 3227941) (lf 3227941))) (node (node (lf 7526974222789667537028) (lf 6715389547731715719196) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879686289) (lf 100064014680118) (lf 11879686289) (lf 11879686289)) (node (lf 135804653068439) (lf 6051198665889813790732) (lf 135804653068439) (lf 135804653068439)) (node (lf 3424599) (lf 7674737351848366751806) (lf 3424599) (lf 3424599))) (node (node (lf 3691175955) (lf 963856089010061340) (lf 3691175955) (lf 3691175955)) (node (lf 12416639157) (lf 8412697187890150195264) (lf 12416639157) (lf 12416639157)) (node (lf 1876195) (lf 7674521155976508391444) (lf 1876195) (lf 1876195)) (lf 963856091493089308)) (node (node (lf 12819095707) (lf 9150503889449974857772) (lf 12819095707) (lf 12819095707)) (node (lf 55530505183301) (lf 1026940568653824090) (lf 55530505183301) (lf 55530505183301)) (node (lf 8523800631) (lf 936849887629803542) (lf 8523800631) (lf 8523800631)) (lf 100064886734902))) (node (node (node (lf 10000343173) (lf 981902375571374166) (lf 10000343173) (lf 10000343173)) (node (lf 1044931881714614408) (lf 9150611980239078457396) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 101553310987325458780586000) (lf 7674593206973476683784) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3260721) (lf 855785095679164458) (lf 3260721) (lf 3260721))) (node (node (lf 86871083401350) (lf 7896017197248293535772) (lf 86871083401350) (lf 86871083401350)) (node (lf 12148170915) (lf 6845694010) (lf 12148170915) (lf 12148170915)) (node (lf 122610379350219) (lf 7305586270103599759372) (lf 122610379350219) (lf 122610379350219)) (lf 3375461)) (node (node (lf 172041) (lf 85770363519004) (lf 172041) (lf 172041)) (node (lf 12953559197) (lf 1117004865827602504) (lf 12953559197) (lf 12953559197)) (node (lf 57731273482311) (lf 7453232284685629177876) (lf 57731273482311) (lf 57731273482311)) (lf 85770362912779)) (node (node (lf 2886000675) (lf 1026915279886385196) (lf 2886000675) (lf 2886000675)) (node (lf 56630687899719) (lf 5460866824533992112136) (lf 56630687899719) (lf 56630687899719)) (node (lf 136905708339384) (lf 8560181045397803286550) (lf 136905708339384) (lf 136905708339384)) (lf 100064618856502))) (node (node (node (lf 1368199) (lf 1117012562409111563) (lf 1368199) (lf 1368199)) (node (lf 3020251149) (lf 8043645207327418089526) (lf 3020251149) (lf 3020251149)) (node (lf 1728659) (lf 8191147077034557440008) (lf 1728659) (lf 1728659)) (node (lf 3506491) (lf 909828291610361904) (lf 3506491) (lf 3506491))) (node (node (lf 14026940553) (lf 864776894657544220) (lf 14026940553) (lf 14026940553)) (node (lf 846777897163571364) (lf 1117012562409111610) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 15101304989) (lf 828753600296828940) (lf 15101304989) (lf 15101304989)) (lf 3424633)) (node (node (lf 981870491076804746) (lf 8043600165833586163756) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12886466718) (lf 1117018059967332424) (lf 12886466718) (lf 12886466718)) (node (lf 1859787) (lf 8191210134026410508308) (lf 1859787) (lf 1859787)) (lf 1026915282369413164)) (node (node (lf 29140078338053) (lf 819754096684089396) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729796874309) (lf 6051198663690790535176) (lf 57729796874309) (lf 57729796874309)) (node (lf 3514795) (lf 909828290133966874) (lf 3514795) (lf 3514795)) (lf 125351036928011)))) (node (node (node (node (lf 1106053) (lf 1026926277485690944) (lf 1106053) (lf 1106053)) (node (lf 56628540137507) (lf 963869282075738164) (lf 56628540137507) (lf 56628540137507)) (node (lf 42336231399437) (lf 7453160220494521352200) (lf 42336231399437) (lf 42336231399437)) (node (lf 3293463) (lf 936849888569327652) (lf 3293463) (lf 3293463))) (node (node (lf 81000833945388945089052676) (lf 125352782102539) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 963870382661222454) (lf 3288719399) (lf 3288719399)) (node (lf 12618104422856248672278) (lf 7453376393276635529224) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3457353) (lf 909835988728627270) (lf 3457353) (lf 3457353))) (node (node (lf 3556941843) (lf 1026906483658915868) (lf 3556941843) (lf 3556941843)) (node (lf 100617327796375) (lf 7896125303430559924288) (lf 100617327796375) (lf 100617327796375)) (node (lf 123160269373598) (lf 7453376395475658784780) (lf 123160269373598) (lf 123160269373598)) (lf 810733698323546123)) (node (node (lf 1302559) (lf 918828887084433452) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 8412697199984778100822) (lf 13624713411) (lf 13624713411)) (node (lf 2023603) (lf 7010510428015306260502) (lf 2023603) (lf 2023603)) (lf 1008905281906409524))) (node (node (node (lf 1089541) (lf 125351037042699) (lf 1089541) (lf 1089541)) (node (lf 15637733513) (lf 963869283149594676) (lf 15637733513) (lf 15637733513)) (node (lf 990904631520952460) (lf 828752500516749320) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3260711) (lf 1044936279760633894) (lf 3260711) (lf 3260711))) (node (node (lf 139275) (lf 7527046286976412385308) (lf 139275) (lf 139275)) (node (lf 11879686289) (lf 963875879145439290) (lf 11879686289) (lf 11879686289)) (node (lf 2040023) (lf 828743704692031500) (lf 2040023) (lf 2040023)) (node (lf 3440987) (lf 8191264200311683235902) (lf 3440987) (lf 3440987))) (node (node (lf 100615985488019) (lf 8412697168098940895260) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526453) (lf 1008911876493148224) (lf 12953526453) (lf 12953526453)) (node (lf 1859747) (lf 6125012668180596998164) (lf 1859747) (lf 1859747)) (lf 1008892084880637963)) (node (node (lf 14966841503) (lf 8412679162496524402732) (lf 14966841503) (lf 14966841503)) (node (lf 13758931139) (lf 119855223980122) (lf 13758931139) (lf 13758931139)) (node (lf 16712130775) (lf 7453340372176197894166) (lf 16712130775) (lf 16712130775)) (lf 918834384642424843))) (node (node (node (lf 11074117765) (lf 1008923973604081750) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 1116991672091082804) (lf 1400875) (lf 1400875)) (node (lf 15101206733) (lf 7010528434717234380808) (lf 15101206733) (lf 15101206733)) (node (lf 3424565) (lf 7231979454286396899370) (lf 3424565) (lf 3424565))) (node (node (lf 3288473613) (lf 810733701679185948) (lf 3288473613) (lf 3288473613)) (node (lf 819754100241744018) (lf 1008918473160097850) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 120410684874907) (lf 6125012663782550487052) (lf 120410684874907) (lf 120410684874907)) (lf 3457383)) (node (node (lf 50031738740763) (lf 7084360466799689891884) (lf 50031738740763) (lf 50031738740763)) (node (lf 864795044384964764) (lf 1026938369496236104) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 65427854647335) (lf 7453250299084138692628) (lf 65427854647335) (lf 65427854647335)) (lf 810742500255236140)) (node (node (lf 11476967587) (lf 94566456541228) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 6272523563778688778248) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 210015244697662) (lf 8560226081394077073430) (lf 210015244697662) (lf 210015244697662)) (lf 105562444922938))) (node (node (node (lf 4899086345) (lf 1026943869403299936) (lf 4899086345) (lf 4899086345)) (node (lf 97318390292645) (lf 9150449851752004452406) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 891813890416492552) (lf 14698569923) (lf 14698569923)) (node (lf 3277119) (lf 8560145030894435418160) (lf 3277119) (lf 3277119))) (node (node (lf 1812111379) (lf 1026906483658801180) (lf 1812111379) (lf 1812111379)) (node (lf 846777897163456660) (lf 1117015860944044090) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1826911) (lf 7010528436916257636364) (lf 1826911) (lf 1826911)) (lf 3539321)) (node (node (lf 1946378253) (lf 864785690750566444) (lf 1946378253) (lf 1946378253)) (node (lf 4362592305) (lf 8412679180088710447180) (lf 4362592305) (lf 4362592305)) (node (lf 15168258218) (lf 8560172037099036901396) (lf 15168258218) (lf 15168258218)) (lf 1116987273641295883)) (node (node (lf 10773348923200854310916) (lf 963869282075623476) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12101532530700077023300) (lf 828743704423596040) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 3211529) (lf 7453376403172240179226) (lf 3211529) (lf 3211529)) (lf 136348502523962))))) (node (node (node (node (node (lf 155653) (lf 105562176553024) (lf 155653) (lf 155653)) (node (lf 125906229436579) (lf 98964502691892) (lf 125906229436579) (lf 125906229436579)) (node (lf 99739700883462732043010058) (lf 7674512142180183867400) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3244301) (lf 7453232293481722200100) (lf 3244301) (lf 3244301))) (node (node (lf 106507) (lf 1117015861950873696) (lf 106507) (lf 106507)) (node (lf 103915460059277) (lf 1008906378532159542) (lf 103915460059277) (lf 103915460059277)) (node (lf 1810581) (lf 7231979435594699227144) (lf 1810581) (lf 1810581)) (node (lf 3440961) (lf 8191264192615101841456) (lf 3440961) (lf 3440961))) (node (node (lf 3422773267) (lf 7896071240443822080028) (lf 3422773267) (lf 3422773267)) (node (lf 11437512784544503578646) (lf 136347495743546) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909938767) (lf 7010555458514021908492) (lf 52232909938767) (lf 52232909938767)) (lf 3383707)) (node (node (lf 103914386186389) (lf 1026915279751823404) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557171377) (lf 981896877409255500) (lf 106115557171377) (lf 106115557171377)) (node (lf 1908913) (lf 8191264177221939052564) (lf 1908913) (lf 1908913)) (lf 98965375107124))) (node (node (node (lf 1138823) (lf 1116998270033264704) (lf 1138823) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 98964502806580) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082885) (lf 6272586614173472079880) (lf 114912724082885) (lf 114912724082885)) (node (lf 3277083) (lf 828755801064947750) (lf 3277083) (lf 3277083))) (node (node (lf 112710479126669) (lf 9060728934) (lf 112710479126669) (lf 112710479126669)) (node (lf 1450033) (lf 981884782781349942) (lf 1450033) (lf 1450033)) (node (lf 14967038151) (lf 8191264170624869285896) (lf 14967038151) (lf 14967038151)) (node (lf 3391821) (lf 999910180299456586) (lf 3391821) (lf 3391821))) (node (node (lf 12147925139) (lf 8412634117704157593628) (lf 12147925139) (lf 12147925139)) (node (lf 7010591510958326464662) (lf 8043744292016778559552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 193520556818512) (lf 6272568606372032331796) (lf 193520556818512) (lf 193520556818512)) (lf 864776899690758172)) (node (node (lf 2080595991) (lf 1116987273641525292) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 9150611998930776129622) (lf 15235342531) (lf 15235342531)) (node (lf 2023543) (lf 7305703369191469744150) (lf 2023543) (lf 2023543)) (lf 98965375467572))) (node (node (node (lf 1409392645) (lf 136348770959432) (lf 1409392645) (lf 1409392645)) (node (lf 15637717129) (lf 9150566944242804670516) (lf 15637717129) (lf 15637717129)) (node (lf 5302214727) (lf 6272640657369000624136) (lf 5302214727) (lf 5302214727)) (node (lf 3244331) (lf 7453376409769309945894) (lf 3244331) (lf 3244331))) (node (node (lf 647215) (lf 9150359765465805717532) (lf 647215) (lf 647215)) (node (lf 1466419) (lf 1116998268757737530) (lf 1466419) (lf 1466419)) (node (lf 52232909905947) (lf 7674512144379207122956) (lf 52232909905947) (lf 52232909905947)) (node (lf 3318163) (lf 8560181070686570725444) (lf 3318163) (lf 3318163))) (node (node (lf 963857191810515078) (lf 1008892085283848220) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 32439015923739) (lf 1026926276613275712) (lf 32439015923739) (lf 32439015923739)) (node (lf 13134550210374361710628) (lf 7231817312605183361044) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 85768752300043)) (node (node (lf 532497) (lf 8412697176895033917484) (lf 532497) (lf 532497)) (node (lf 125907840311429) (lf 1117015860944093280) (lf 125907840311429) (lf 125907840311429)) (node (lf 206716307161192) (lf 7453367393773962166294) (lf 206716307161192) (lf 206716307161192)) (lf 1026920777309929483))) (node (node (node (lf 1105927) (lf 1117010363385823243) (lf 1105927) (lf 1105927)) (node (lf 94569476931722) (lf 1008906378532044854) (lf 94569476931722) (lf 94569476931722)) (node (lf 1728595) (lf 8191120055436793167880) (lf 1728595) (lf 1728595)) (node (lf 3408183) (lf 7453376411968333201450) (lf 3408183) (lf 3408183))) (node (node (lf 401425) (lf 819740898920677404) (lf 401425) (lf 401425)) (node (lf 169328347742228) (lf 1008923970718318650) (lf 169328347742228) (lf 169328347742228)) (node (lf 999919527894007962) (lf 7305604284502109274124) (lf 999919527894007962) (lf 999919527894007962)) (lf 3391859)) (node (node (lf 87421711769747) (lf 8412526040109193527340) (lf 87421711769747) (lf 87421711769747)) (node (lf 69823216705591) (lf 1026940568519524424) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731273498697) (lf 882806691967041556) (lf 57731273498697) (lf 57731273498697)) (lf 94567060275244)) (node (node (lf 15235080355) (lf 7527091336166825705524) (lf 15235080355) (lf 15235080355)) (node (lf 14362927238) (lf 7305541231908302716936) (lf 14362927238) (lf 14362927238)) (node (lf 3195139) (lf 7453232287984164061210) (lf 3195139) (lf 3195139)) (lf 112155286781963)))) (node (node (node (node (lf 155659) (lf 963875882433953856) (lf 155659) (lf 155659)) (node (lf 12148056197) (lf 8043645206227906461748) (lf 12148056197) (lf 12148056197)) (node (lf 13758980291) (lf 6051207670890045292552) (lf 13758980291) (lf 13758980291)) (node (lf 3211535) (lf 8560054952304818077732) (lf 3211535) (lf 3211535))) (node (node (lf 1155211) (lf 123154631475296) (lf 1155211) (lf 1155211)) (node (lf 103915460010125) (lf 100064014434358) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232641470535) (lf 8191210127429340741640) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195205) (lf 936853188446388286) (lf 3195205) (lf 3195205))) (node (node (lf 10403111059) (lf 864776897207730204) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957911) (lf 963875879145504832) (lf 101717107957911) (lf 101717107957911)) (node (lf 105784551419033653416149022) (lf 882806691430170636) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3539327)) (node (node (lf 121506572181645) (lf 7527136367765052981292) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115624272048) (lf 1026932872072429644) (lf 106115624272048) (lf 106115624272048)) (node (lf 974947) (lf 6125012669280108625942) (lf 974947) (lf 974947)) (lf 98960878764043))) (node (node (node (lf 1204363) (lf 112159514787912) (lf 1204363) (lf 1204363)) (node (lf 12416508069) (lf 8412634130898297126964) (lf 12416508069) (lf 12416508069)) (node (lf 112713566560397) (lf 7305604282303086018568) (lf 112713566560397) (lf 112713566560397)) (node (lf 3277089) (lf 7453277330577507614758) (lf 3277089) (lf 3277089))) (node (node (lf 112711552835717) (lf 136347898544139) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215908654132681342992) (lf 1008906380545622070) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430036119) (lf 8560289124092278980616) (lf 14430036119) (lf 14430036119)) (node (lf 3260753) (lf 7674728344649111994430) (lf 3260753) (lf 3260753))) (node (node (lf 12147925125) (lf 8043744272225569259548) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651826838) (lf 9150548936441364922432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709958095056) (lf 7231799298206673846292) (lf 123709958095056) (lf 123709958095056)) (lf 918820090991050763)) (node (node (lf 6375596055) (lf 8265060173910305767468) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 1117010363788755030) (lf 1613893) (lf 1613893)) (node (lf 8121147447) (lf 882806692101259286) (lf 8121147447) (lf 8121147447)) (lf 98964502642699))) (node (node (node (lf 4630683653) (lf 112157031759883) (lf 4630683653) (lf 4630683653)) (node (lf 15637880969) (lf 9150593965840568942644) (lf 15637880969) (lf 15637880969)) (node (lf 53331750412361) (lf 7231871349203642138632) (lf 53331750412361) (lf 53331750412361)) (node (lf 3178801) (lf 7010555475006696325162) (lf 3178801) (lf 3178801))) (node (node (lf 1302673) (lf 7084360458003596869660) (lf 1302673) (lf 1302673)) (node (lf 3959873587) (lf 119852807815226) (lf 3959873587) (lf 3959873587)) (node (lf 1558297154224275482) (lf 6272568601973985820684) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3440993) (lf 8560226107782356140102) (lf 3440993) (lf 3440993))) (node (node (lf 188437) (lf 9150611967044938924060) (lf 188437) (lf 188437)) (node (lf 1414162721943142426) (lf 963882476215304264) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 127558718603428) (lf 8559982885914686996500) (lf 127558718603428) (lf 127558718603428)) (lf 1116978477548142603)) (node (node (lf 1335331) (lf 1008900881376870444) (lf 1335331) (lf 1335331)) (node (lf 47833655337027) (lf 125352782119012) (lf 47833655337027) (lf 47833655337027)) (node (lf 16712130793) (lf 7453376400973216923670) (lf 16712130793) (lf 16712130793)) (lf 100064887095350))) (node (node (node (lf 581639) (lf 1008926169741606923) (lf 581639) (lf 581639)) (node (lf 3288703019) (lf 864791188845625398) (lf 3288703019) (lf 3288703019)) (node (lf 1761491) (lf 7305703361494888349704) (lf 1761491) (lf 1761491)) (node (lf 3359035) (lf 855785096081817648) (lf 3359035) (lf 3359035))) (node (node (lf 11879456909) (lf 8412535038512355262492) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447573) (lf 117656200593466) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832853149) (lf 7453223273088327909388) (lf 14832853149) (lf 14832853149)) (lf 3252619)) (node (node (lf 711654513434574986) (lf 7084369473998944649260) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691372703) (lf 123152148201544) (lf 106115691372703) (lf 106115691372703)) (node (lf 1908965) (lf 999900282278887444) (lf 1908965) (lf 1908965)) (lf 981879286095626284)) (node (node (lf 1351717) (lf 8412535051706494795828) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 8559919828922833928200) (lf 57729796874311) (lf 57729796874311)) (node (lf 3326211) (lf 8191120065332397817882) (lf 3326211) (lf 3326211)) (lf 119856096297018)))) (node (node (node (node (lf 548883) (lf 1008911878707740736) (lf 548883) (lf 548883)) (node (lf 125906229436549) (lf 9150449850652492824628) (lf 125906229436549) (lf 125906229436549)) (node (lf 1679437) (lf 828744803935240200) (lf 1679437) (lf 1679437)) (node (lf 3326223) (lf 855785095276511268) (lf 3326223) (lf 3326223))) (node (node (lf 1155085) (lf 1117018060974129252) (lf 1155085) (lf 1155085)) (node (lf 846771849111306380) (lf 918834387998048310) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 52232641372183) (lf 7674728314962298044424) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227975) (lf 909834889216999492) (lf 3227975) (lf 3227975))) (node (node (lf 14161240211) (lf 963856087936204828) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669463) (lf 105559961960512) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245099679) (lf 1044936278015803404) (lf 122610245099679) (lf 122610245099679)) (lf 123154362793995)) (node (node (lf 990895282651873420) (lf 8412580083304722071596) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 5033730115) (lf 112158642585676) (lf 5033730115) (lf 5033730115)) (node (lf 1666396739890462770) (lf 7231862349700968775702) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 981883680853491723))) (node (node (node (lf 1597587) (lf 119856096297032) (lf 1597587) (lf 1597587)) (node (lf 11879637129) (lf 8043744285419708792884) (lf 11879637129) (lf 11879637129)) (node (lf 121509793800333) (lf 6125057697579801018376) (lf 121509793800333) (lf 121509793800333)) (node (lf 3162407) (lf 909828290939273254) (lf 3162407) (lf 3162407))) (node (node (lf 7527046280383705464964) (lf 774704901707366428) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450157) (lf 1116992771602710582) (lf 1450157) (lf 1450157)) (node (lf 135804116066455) (lf 6124985642184786214924) (lf 135804116066455) (lf 135804116066455)) (node (lf 3490135) (lf 8191246185913173721150) (lf 3490135) (lf 3490135))) (node (node (lf 3691241495) (lf 9150548916650155622428) (lf 3691241495) (lf 3691241495)) (node (lf 12953526455) (lf 9150566950839874437184) (lf 12953526455) (lf 12953526455)) (node (lf 15369789635) (lf 8191029990041315360788) (lf 15369789635) (lf 15369789635)) (lf 981870486713761803)) (node (node (lf 14966579355) (lf 918828890439909420) (lf 14966579355) (lf 14966579355)) (node (lf 11953832472922519257092) (lf 9150612001129799385178) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7986798679) (lf 999900282413105174) (lf 7986798679) (lf 7986798679)) (lf 864791188308672523))) (node (node (node (lf 11074084997) (lf 981902375839809622) (lf 11074084997) (lf 11074084997)) (node (lf 1044936279761125512) (lf 1026919679543509044) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12396576851988690042896) (lf 8191102041038283653128) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3309873) (lf 891813892698193962) (lf 3309873) (lf 3309873))) (node (node (lf 1187857) (lf 8043591149838238384156) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 136347495497786) (lf 12148170899) (lf 12148170899)) (node (lf 121510733373595) (lf 7453160222693544607756) (lf 121510733373595) (lf 121510733373595)) (lf 3391845)) (node (node (lf 153933104447496) (lf 1116978477951549468) (lf 153933104447496) (lf 153933104447496)) (node (lf 12685058221) (lf 112158642372680) (lf 12685058221) (lf 12685058221)) (node (lf 65427989127239) (lf 7674593213570546450452) (lf 65427989127239) (lf 65427989127239)) (lf 85771236130844)) (node (node (lf 3422871587) (lf 9150611975841031946284) (lf 3422871587) (lf 3422871587)) (node (lf 56630687883331) (lf 5534653800828964536328) (lf 56630687883331) (lf 56630687883331)) (node (lf 1810621) (lf 7674755344256643710998) (lf 1810621) (lf 1810621)) (lf 100064014286859))) (node (node (node (lf 1630343) (lf 1117012563684425818) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 8265006136212335362102) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698602707) (lf 8560081958509419560968) (lf 14698602707) (lf 14698602707)) (node (lf 3522875) (lf 936849889374634032) (lf 3522875) (lf 3522875))) (node (node (lf 14027202705) (lf 85766739279900) (lf 14027202705) (lf 14027202705)) (node (lf 846777897163571348) (lf 119855223881786) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1810637) (lf 7010510422517748121612) (lf 1810637) (lf 1810637)) (lf 3449251)) (node (node (lf 981871590588432522) (lf 8412535047308448284716) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105565935550622) (lf 125352782102600) (lf 105565935550622) (lf 105565935550622)) (node (lf 1859755) (lf 7305793440084505690132) (lf 1859755) (lf 1859755)) (lf 94567060521004)) (node (node (lf 55528894341157) (lf 864790088797077556) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120437257) (lf 6124985639985762959368) (lf 44535120437257) (lf 44535120437257)) (node (lf 3547567) (lf 936849887898239002) (lf 3547567) (lf 3547567)) (lf 125353654517818)))) (node (node (node (node (lf 1138821) (lf 105559961894923) (lf 1138821) (lf 1138821)) (node (lf 10846928735012479320070) (lf 981883680853655604) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5167996941) (lf 7674521149379438624776) (lf 5167996941) (lf 5167996941)) (node (lf 3490073) (lf 1044936279626416164) (lf 3490073) (lf 3490073))) (node (node (lf 81000834017446539126980612) (lf 125353654730852) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 963870384271835190) (lf 4228259887) (lf 4228259887)) (node (lf 12618104419007622332438) (lf 7674737322161552801800) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3162443) (lf 936857586492899398) (lf 3162443) (lf 3162443))) (node (node (lf 3557007381) (lf 1116978477548503068) (lf 3557007381) (lf 3557007381)) (node (lf 105015642742935) (lf 8265060184905422045248) (lf 105015642742935) (lf 105015642742935)) (node (lf 123160269340830) (lf 8191264172823892541452) (lf 123160269340830) (lf 123160269340830)) (lf 819740897712504843)) (node (node (lf 253979) (lf 963864884029227052) (lf 253979) (lf 253979)) (node (lf 14161584323) (lf 8412724221582542372950) (lf 14161584323) (lf 14161584323)) (node (lf 1859795) (lf 7305658333195195957270) (lf 1859795) (lf 1859795)) (lf 1026919677798285323))) (node (node (node (lf 872488965) (lf 9060532296) (lf 872488965) (lf 872488965)) (node (lf 12416589989) (lf 9150548929844295155764) (lf 12416589989) (lf 12416589989)) (node (lf 990906280989720716) (lf 7231862342004387381256) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3309863) (lf 7305766428382346068006) (lf 3309863) (lf 3309863))) (node (node (lf 385035) (lf 8043555121041219354652) (lf 385035) (lf 385035)) (node (lf 12953460881) (lf 981890277923356730) (lf 12953460881) (lf 12953460881)) (node (lf 16711950551) (lf 7010429357724455305228) (lf 16711950551) (lf 16711950551)) (node (lf 3490139) (lf 8191291221909447508030) (lf 3490139) (lf 3490139))) (node (node (lf 118208171532435) (lf 981870487519576092) (lf 118208171532435) (lf 118208171532435)) (node (lf 16711622837) (lf 9150593972437638709312) (lf 16711622837) (lf 16711622837)) (node (lf 1876069) (lf 6272586620770541846548) (lf 1876069) (lf 1876069)) (lf 1008892087766876188)) (node (node (lf 999903581552459926) (lf 963864885103083564) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125907840311491) (lf 1117012562812010586) (lf 125907840311491) (lf 125907840311491)) (node (lf 16712130743) (lf 7674701301061115166742) (lf 16712130743) (lf 16712130743)) (lf 963870384875814966))) (node (node (node (lf 13221601413) (lf 1026938371845161046) (lf 13221601413) (lf 13221601413)) (node (lf 10994466657705893576714) (lf 100060390441014) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 123709085556881) (lf 7231889363602151653384) (lf 123709085556881) (lf 123709085556881)) (node (lf 3473717) (lf 7305766430581369323562) (lf 3473717) (lf 3473717))) (node (node (lf 5435957261) (lf 9150395794262824747036) (lf 5435957261) (lf 5435957261)) (node (lf 1482805) (lf 1026932871938015290) (lf 1482805) (lf 1482805)) (node (lf 999920078253867210) (lf 6272586616372495335436) (lf 999920078253867210) (lf 999920078253867210)) (lf 3506535)) (node (node (lf 85231410240267290920763402) (lf 810742495758942252) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 117654589980744) (lf 1564735) (lf 1564735)) (node (lf 13208400238713586335814) (lf 828759098391920660) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 819749699509993516)) (node (node (lf 12013838499) (lf 1116987274044571692) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 6493884492663606050824) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1720444884563509310) (lf 8560289131788860375062) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 9060286522))) (node (node (node (lf 9740205138888510980100) (lf 1026943869671735392) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915728511147) (lf 864791192469504054) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698569875) (lf 909828288926007304) (lf 14698569875) (lf 14698569875)) (node (lf 3309887) (lf 7305793455477668479024) (lf 3309887) (lf 3309887))) (node (node (lf 5570207763) (lf 1116978477548388380) (lf 5570207763) (lf 5570207763)) (node (lf 1499191) (lf 123153758814266) (lf 1499191) (lf 1499191)) (node (lf 53332690034775) (lf 7305676342096147333132) (lf 53332690034775) (lf 53332690034775)) (lf 3187075)) (node (node (lf 15944730714125) (lf 94562832302124) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028272) (lf 963882477289128012) (lf 175926223028272) (lf 175926223028272)) (node (lf 827469) (lf 7453376399873705295892) (lf 827469) (lf 827469)) (lf 1116987274916986924)) (node (node (lf 11611185315) (lf 1008905279020417076) (lf 11611185315) (lf 11611185315)) (node (lf 12101424440460528091144) (lf 7010429355525432049672) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 3227913) (lf 7674755346455666966554) (lf 3227913) (lf 3227913)) (lf 136347495383051))))) (node (node (node (node (node (lf 286725) (lf 105557948629003) (lf 286725) (lf 286725)) (node (lf 12148121765) (lf 864790089333997620) (lf 12148121765) (lf 12148121765)) (node (lf 12175202411205714526218) (lf 8191020976244990836744) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 3293453) (lf 828755800930730020) (lf 3293453) (lf 3293453))) (node (node (lf 221195) (lf 1117015860944044043) (lf 221195) (lf 221195)) (node (lf 103915728511141) (lf 1026920777310076982) (lf 103915728511141) (lf 103915728511141)) (node (lf 1613973) (lf 7305766411889671651336) (lf 1613973) (lf 1613973)) (node (lf 3522881) (lf 882809992917844030) (lf 3522881) (lf 3522881))) (node (node (lf 10134659219) (lf 8043645193033766928412) (lf 10134659219) (lf 10134659219)) (node (lf 11437512780695877238806) (lf 8456552506) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364451415) (lf 7453277316283856453644) (lf 69825364451415) (lf 69825364451415)) (lf 3408255)) (node (node (lf 103914386186381) (lf 1116987273641410604) (lf 103914386186381) (lf 103914386186381)) (node (lf 869299194305118384) (lf 8412724216084984234060) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1712305) (lf 8560199058696801173524) (lf 1712305) (lf 1712305)) (lf 864790088797028363))) (node (node (node (lf 1204359) (lf 105561572507659) (lf 1204359) (lf 1204359)) (node (lf 12282290339) (lf 7896125296833490157620) (lf 12282290339) (lf 12282290339)) (node (lf 121510062301387) (lf 828747002958528520) (lf 121510062301387) (lf 121510062301387)) (node (lf 3293467) (lf 7010528451209908797478) (lf 3293467) (lf 3293467))) (node (node (lf 112711552868493) (lf 8456552459) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416622125) (lf 8412724203990356328502) (lf 35737416622125) (lf 35737416622125)) (node (lf 16577716439) (lf 8560199052099731406856) (lf 16577716439) (lf 16577716439)) (node (lf 3178833) (lf 999913478834339920) (lf 3178833) (lf 3178833))) (node (node (lf 99516339626117) (lf 918820092736274460) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 8265105220901695832128) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321437) (lf 6493929535256949604372) (lf 15101321437) (lf 15101321437)) (lf 85770967253020)) (node (node (lf 4228112411) (lf 94566456295468) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 1026938371241181270) (lf 14161633475) (lf 14161633475)) (node (lf 8523817079) (lf 7453277321781414592534) (lf 8523817079) (lf 8523817079)) (lf 1116991672695062580))) (node (node (node (lf 2483134469) (lf 9060728904) (lf 2483134469) (lf 2483134469)) (node (lf 12416589961) (lf 981883683269722164) (lf 12416589961) (lf 12416589961)) (node (lf 6375989323) (lf 6494001586253917896712) (lf 6375989323) (lf 6375989323)) (node (lf 3260715) (lf 7674737338654227218470) (lf 3260715) (lf 3260715))) (node (node (lf 81605370723245044590002182) (lf 774704906270769180) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691421747) (lf 105561572507706) (lf 3691421747) (lf 3691421747)) (node (lf 52232909840411) (lf 8191020978444014092300) (lf 52232909840411) (lf 52232909840411)) (node (lf 3342687) (lf 8560226106682844512324) (lf 3342687) (lf 3342687))) (node (node (lf 963870385950048390) (lf 9150593952646429409308) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1414164371814629418) (lf 1116998268758048832) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 125909316706469) (lf 7305604288900155785236) (lf 125909316706469) (lf 125909316706469)) (lf 85771235934236)) (node (node (lf 794689) (lf 9150566939844758159404) (lf 794689) (lf 794689)) (node (lf 15369543813) (lf 123153758863456) (lf 15369543813) (lf 15369543813)) (node (lf 206716307161192) (lf 7674728322658879438870) (lf 206716307161192) (lf 206716307161192)) (lf 1026920779927552054))) (node (node (node (lf 73735) (lf 117656804900950) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 1026920777309962294) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 8560054936911655288840) (lf 6107619411) (lf 6107619411)) (node (lf 3424567) (lf 7674755355251759988778) (lf 3424567) (lf 3424567))) (node (node (lf 663569) (lf 7527091322972686172188) (lf 663569) (lf 663569)) (node (lf 103915996995733) (lf 1026938369496236090) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101305051) (lf 7453178237092054122508) (lf 15101305051) (lf 15101305051)) (lf 3424627)) (node (node (lf 120407194837147) (lf 9150395803058917769260) (lf 120407194837147) (lf 120407194837147)) (node (lf 96111964126363120197550110) (lf 1117012562409111624) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66527500755017) (lf 891813891221798932) (lf 66527500755017) (lf 66527500755017)) (lf 918828891312324652)) (node (node (lf 12013887651) (lf 7896026217641687826484) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 7453115184498247565320) (lf 44535120453701) (lf 44535120453701)) (node (lf 3227907) (lf 828755800259641370) (lf 3227907) (lf 3227907)) (lf 117653516009483)))) (node (node (node (node (lf 286731) (lf 963875879145439243) (lf 286731) (lf 286731)) (node (lf 15369412773) (lf 8265006135112823734324) (lf 15369412773) (lf 15369412773)) (node (lf 14698520779) (lf 6124994647185017716744) (lf 14698520779) (lf 14698520779)) (node (lf 3244303) (lf 7010555471708161441828) (lf 3244303) (lf 3244303))) (node (node (lf 1269899) (lf 125353386098788) (lf 1269899) (lf 1269899)) (node (lf 846773498580123812) (lf 8043699250522946633782) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 52232641470487) (lf 8560145008904202862600) (lf 52232641470487) (lf 52232641470487)) (node (lf 3342661) (lf 999903583229689918) (lf 3342661) (lf 3342661))) (node (node (lf 12013723795) (lf 9150449837458353291292) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 981890277923422272) (lf 105015777091751) (lf 105015777091751)) (node (lf 105785658228184424395685918) (lf 891813890684928012) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 85770966892555)) (node (node (lf 846763051944411276) (lf 7896071249239915102252) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115490054320) (lf 9150611993433217990732) (lf 106115490054320) (lf 106115490054320)) (node (lf 811091) (lf 828747003898052630) (lf 811091) (lf 811091)) (lf 963869285364187188))) (node (node (node (lf 1335435) (lf 117653516124167) (lf 1335435) (lf 1335435)) (node (lf 11208532105) (lf 918833286875807796) (lf 11208532105) (lf 11208532105)) (node (lf 121510062301381) (lf 7453178234893030866952) (lf 121510062301381) (lf 121510062301381)) (node (lf 3326241) (lf 855785095410728998) (lf 3326241) (lf 3326241))) (node (node (lf 112711552966797) (lf 136348771008632) (lf 112711552966797) (lf 112711552966797)) (node (lf 1369129474381430800) (lf 9150611981338590085174) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 16577650839) (lf 5534689831825006821388) (lf 16577650839) (lf 16577650839)) (node (lf 3342673) (lf 8191237178713918963774) (lf 3342673) (lf 3342673))) (node (node (lf 810733704834072708) (lf 8265105201110486532124) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653868811560468630) (lf 963875881829974080) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1859683) (lf 7305586274501646270484) (lf 1859683) (lf 1859683)) (lf 963856091224653852)) (node (node (lf 6375858207) (lf 8412634126500250615852) (lf 6375858207) (lf 6375858207)) (node (lf 42336097181763) (lf 8412724223781565628506) (lf 42336097181763) (lf 42336097181763)) (node (lf 8523800679) (lf 891813891356016662) (lf 8523800679) (lf 8523800679)) (lf 98965375664180))) (node (node (node (lf 4630814725) (lf 1117004865827602443) (lf 4630814725) (lf 4630814725)) (node (lf 828759099600830600) (lf 1008905281033994292) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 53331750395977) (lf 7305658325498614562824) (lf 53331750395977) (lf 53331750395977)) (node (lf 3211569) (lf 7453277332776530870314) (lf 3211569) (lf 3211569))) (node (node (lf 1302667) (lf 810733699665920028) (lf 1302667) (lf 1302667)) (node (lf 3691405347) (lf 123151745351738) (lf 3691405347) (lf 3691405347)) (node (lf 1558297154224209946) (lf 828744804203675660) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3490145) (lf 8191291228506517274698) (lf 3490145) (lf 3490145))) (node (node (lf 1543675913) (lf 1026906485403975708) (lf 1543675913) (lf 1543675913)) (node (lf 12953559221) (lf 1008918473160097864) (lf 12953559221) (lf 12953559221)) (node (lf 125909249589412) (lf 7674584206371291693076) (lf 125909249589412) (lf 125909249589412)) (lf 1116978478823964700)) (node (node (lf 2617548835) (lf 9150593961442522431532) (lf 2617548835) (lf 2617548835)) (node (lf 56629748359235) (lf 1117018060370149476) (lf 56629748359235) (lf 56629748359235)) (node (lf 16712130745) (lf 7674737329858134196246) (lf 16712130745) (lf 16712130745)) (lf 1116992772206690358))) (node (node (node (lf 1122439) (lf 1008926172627337306) (lf 1122439) (lf 1122439)) (node (lf 24741897609229) (lf 7527136373262611120182) (lf 24741897609229) (lf 24741897609229)) (node (lf 1794259) (lf 7453277314084833198088) (lf 1794259) (lf 1794259)) (node (lf 3391803) (lf 882806693846089776) (lf 3391803) (lf 3391803))) (node (node (lf 14026940557) (lf 9150404801462079504412) (lf 14026940557) (lf 14026940557)) (node (lf 101716973625493) (lf 1008926169741606970) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843421) (lf 8560027917512914272268) (lf 1843421) (lf 1843421)) (lf 3375481)) (node (node (lf 8043492070650799079562) (lf 819749695013699628) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105565935550622) (lf 1117015860944044104) (lf 105565935550622) (lf 105565935550622)) (node (lf 16712016101) (lf 1044936278552674324) (lf 16712016101) (lf 16712016101)) (lf 1008900883591462956)) (node (node (lf 29140078338083) (lf 819754095073476660) (lf 29140078338083) (lf 29140078338083)) (node (lf 44535120453641) (lf 5534689829625983565832) (lf 44535120453641) (lf 44535120453641)) (node (lf 3350935) (lf 7453277323980437848090) (lf 3350935) (lf 3350935)) (lf 123154362794042)))) (node (node (node (node (lf 548899) (lf 1008911876090232843) (lf 548899) (lf 548899)) (node (lf 8412526040113556504708) (lf 864790092957876276) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388921925) (lf 7231799291609604079624) (lf 44535388921925) (lf 44535388921925)) (node (lf 3227927) (lf 891813892295540772) (lf 3227927) (lf 3227927))) (node (node (lf 42334217805837) (lf 1117018059967332363) (lf 42334217805837) (lf 42334217805837)) (node (lf 846773498580074636) (lf 8265105215404137693238) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 65426780905495) (lf 8191237149027105013768) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293511) (lf 936856486981271620) (lf 3293511) (lf 3293511))) (node (node (lf 7748434236364146507923) (lf 981870486714122268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 1116998268757803072) (lf 105015642841255) (lf 105015642841255)) (node (lf 123160269373654) (lf 7231979437793722482700) (lf 123160269373654) (lf 123160269373654)) (lf 774704900767711243)) (node (node (lf 8117414155484147122316) (lf 9150449846254446313516) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5033746499) (lf 1117004866230616140) (lf 5033746499) (lf 5033746499)) (node (lf 2023651) (lf 7305649325995941199894) (lf 2023651) (lf 2023651)) (lf 981883684142137396))) (node (node (node (lf 1597603) (lf 123154362794056) (lf 1597603) (lf 1597603)) (node (lf 12416508041) (lf 8265105214304626065460) (lf 12416508041) (lf 12416508041)) (node (lf 990906280989769924) (lf 6272631650169745866760) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 3211559) (lf 936849888703545382) (lf 3211559) (lf 3211559))) (node (node (lf 7527046286980976582794) (lf 7084324429206577840156) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751766673) (lf 105557948629050) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076798001593970114710) (lf 6272559594774731063308) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3359067) (lf 8560181067388035842110) (lf 3359067) (lf 3359067))) (node (node (lf 5838921751) (lf 963856090620674076) (lf 5838921751) (lf 5838921751)) (node (lf 136902151184567) (lf 981890280339488832) (lf 136902151184567) (lf 136902151184567)) (node (lf 15369789603) (lf 8559964871516177481748) (lf 15369789603) (lf 15369789603)) (lf 1008892084880637959)) (node (node (lf 12819095703) (lf 8043744281021662281772) (lf 12819095703) (lf 12819095703)) (node (lf 97926681079912863791333380) (lf 1026940570264436826) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798647) (lf 1044936278686892054) (lf 7986798647) (lf 7986798647)) (lf 864791193341919286))) (node (node (node (lf 13221568645) (lf 1008923973335646294) (lf 13221568645) (lf 13221568645)) (node (lf 1044936280432230536) (lf 1116991671688282164) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12396644407632502292496) (lf 8560036922513145774088) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3375413) (lf 909828291207708714) (lf 3375413) (lf 3375413))) (node (node (lf 1140957193) (lf 8264952078723155656732) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 8456306746) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066955) (lf 7674521151578461880332) (lf 122610245066955) (lf 122610245066955)) (lf 3408231)) (node (node (lf 1269787) (lf 6715425585324827770924) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 981902372551442504) (lf 12685058205) (lf 12685058205)) (node (lf 57731273252903) (lf 8191102047635353419796) (lf 57731273252903) (lf 57731273252903)) (lf 810742499986800684)) (node (node (lf 6644097059) (lf 1026915281496997932) (lf 6644097059) (lf 6644097059)) (node (lf 98530627489893313900199942) (lf 5682227753418909384712) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1802428) (lf 8191264178321450680342) (lf 1802428) (lf 1802428)) (lf 100064887291958))) (node (node (node (lf 1122313) (lf 119855828156506) (lf 1122313) (lf 1122313)) (node (lf 3288703013) (lf 8412580088802280210486) (lf 3288703013) (lf 3288703013)) (node (lf 14430134467) (lf 855785093397463048) (lf 14430134467) (lf 14430134467)) (node (lf 3162431) (lf 1044936280431722544) (lf 3162431) (lf 3162431))) (node (node (lf 936845489248239752) (lf 918820090991296540) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 828761849185206420) (lf 1026943867054456890) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1810589) (lf 7453232280287582666764) (lf 1810589) (lf 1810589)) (lf 3473785)) (node (node (lf 1286173) (lf 9150404810258172526636) (lf 1286173) (lf 1286173)) (node (lf 12819284126) (lf 8456552520) (lf 12819284126) (lf 12819284126)) (node (lf 1663147) (lf 7453367392674450538516) (lf 1663147) (lf 1663147)) (lf 94564845453323)) (node (node (lf 55528894275589) (lf 98960878813236) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729259970569) (lf 6272559592575707807752) (lf 57729259970569) (lf 57729259970569)) (node (lf 3383707) (lf 999900282681540634) (lf 3383707) (lf 3383707)) (lf 6845579275)))) (node (node (node (node (lf 1204357) (lf 105562445234240) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 1008905279020531764) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388872717) (lf 8191029983444245594120) (lf 44535388872717) (lf 44535388872717)) (node (lf 3162395) (lf 7231979450987862016036) (lf 3162395) (lf 3162395))) (node (node (lf 81000834017453136398098442) (lf 136348502524006) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3154468903) (lf 8265123229802647207990) (lf 3154468903) (lf 3154468903)) (node (lf 14967038163) (lf 8191246156226359771144) (lf 14967038163) (lf 14967038163)) (node (lf 3195211) (lf 999907981276201030) (lf 3195211) (lf 3195211))) (node (node (lf 3556941829) (lf 85770363273244) (lf 3556941829) (lf 3556941829)) (node (lf 135802505322663) (lf 8412634137495366893632) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610177982622) (lf 8560199054298754662412) (lf 122610177982622) (lf 122610177982622)) (lf 85765799510027)) (node (node (lf 253975) (lf 1008900880974020652) (lf 253975) (lf 253975)) (node (lf 15235326147) (lf 1008923971121053782) (lf 15235326147) (lf 15235326147)) (node (lf 1859763) (lf 7453232285785140805654) (lf 1859763) (lf 1859763)) (lf 1026919680415924276))) (node (node (node (lf 1409359877) (lf 6845693963) (lf 1409359877) (lf 1409359877)) (node (lf 11879620745) (lf 963869284760207412) (lf 11879620745) (lf 11879620745)) (node (lf 5436465227) (lf 7453223270889304653832) (lf 5436465227) (lf 5436465227)) (node (lf 3326247) (lf 7453340380972290916390) (lf 3326247) (lf 3326247))) (node (node (lf 647179) (lf 8264916049926136627228) (lf 647179) (lf 647179)) (node (lf 1581233) (lf 1008911876090232890) (lf 1581233) (lf 1581233)) (node (lf 2040033) (lf 7231790286609372577804) (lf 2040033) (lf 2040033)) (node (lf 3539291) (lf 8560226103384309628990) (lf 3539291) (lf 3539291))) (node (node (lf 118209782145171) (lf 9150566931048665137180) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711688377) (lf 1008911878103760960) (lf 16711688377) (lf 16711688377)) (node (lf 6778806309) (lf 6493947549655459119124) (lf 6778806309) (lf 6778806309)) (lf 1026906483658555403)) (node (node (lf 532509) (lf 9150548925446248644652) (lf 532509) (lf 532509)) (node (lf 15369543875) (lf 1026943867188707424) (lf 15369543875) (lf 15369543875)) (node (lf 16577650871) (lf 8191210135125922136086) (lf 16577650871) (lf 16577650871)) (lf 963870385144250422))) (node (node (node (lf 11074183301) (lf 117656804704342) (lf 11074183301) (lf 11074183301)) (node (lf 10994520702001000833034) (lf 918834384642457654) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14027432081) (lf 7305676339897124077576) (lf 14027432081) (lf 14027432081)) (node (lf 3506485) (lf 7453340383171314171946) (lf 3506485) (lf 3506485))) (node (node (lf 139273) (lf 810733703289798684) (lf 139273) (lf 139273)) (node (lf 169328347856932) (lf 1117004865827602490) (lf 169328347856932) (lf 169328347856932)) (node (lf 999920078253867162) (lf 828747003226963980) (lf 999920078253867162) (lf 999920078253867162)) (lf 3285391)) (node (node (lf 85232590831888008332066826) (lf 7527082324569524437036) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 1117010363385823304) (lf 35738356244535) (lf 35738356244535)) (node (lf 13208400238713586335782) (lf 7453277320681902964756) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 94567060160556)) (node (node (lf 15235063971) (lf 819754092120686644) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768159698950) (lf 828739306377019400) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 210015244501054) (lf 7453223280784909303834) (lf 210015244501054) (lf 210015244501054)) (lf 4832313355))) (node (node (node (lf 9731907717) (lf 123154362843232) (lf 9731907717) (lf 9731907717)) (node (lf 97318390292621) (lf 918834384642572342) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728709) (lf 936849886690279432) (lf 1728709) (lf 1728709)) (node (lf 3350935) (lf 7674728336952530599984) (lf 3350935) (lf 3350935))) (node (node (lf 1812127763) (lf 85770363158556) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 125351171489850) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701915) (lf 7453250294686092181516) (lf 69825498701915) (lf 69825498701915)) (lf 3219847)) (node (node (lf 1946329101) (lf 918828887084318764) (lf 1946329101) (lf 1946329101)) (node (lf 106115691421881) (lf 963882478899740748) (lf 106115691421881) (lf 106115691421881)) (node (lf 827437) (lf 7674737328758622568468) (lf 827437) (lf 827437)) (lf 94567060717612)) (node (node (lf 12148056227) (lf 1026919677798334516) (lf 12148056227) (lf 12148056227)) (node (lf 12101532526851584983048) (lf 7231790284410349322248) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 3326217) (lf 8191264180520473935898) (lf 3326217) (lf 3326217)) (lf 136348770959418))))))
set_option maxRecDepth 524288 in
private def p27264 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x98432186ff0c9e09ac06d82aa8c730bfc0e9808900d60a7431c8ce704d63e3231cc2ff03a60224035829d068618e280cc29d1c5237946cf8cf70112069c1a180ff04d6097c32486c50c4e05ec0ae501780a2020280ac05101d63bf2156c37b05593d667ac8c89202705446dd50118a920f22804c0371e2e085a802c08720093d667ac90089f1f0224046826104be07441338f8f1c093f1628385051f8a0daa7acc2a31eb20bfc6c98da71836368c04380e10686074c13086430dfe193c7f24f599eb230bc0a88d92a01f165c2bd500d8686038401e826b04be1924362860702f60262805c29d05594026628900782a2367a7acc2a300d6021c803834303a618e613086450dda18e47ac50079b460544630500582c618963128260a007146c28e8fcb88ea138a312cfcb0c4919f6362867c936f14044db46a38cfe1a8a30fc6fd0c3d18f614d80db1eb209ac31e4fa59f4a0982777c0571ddd087e035821e8c231844063500182ee05727ffc0f501a53e167c2809c91c323841b188f29feb01d47fa4ffd8d2217e279fc0c71e7e182a7b8cf71018d3fee14f8f589ff31a4c34fc6ff0d3d3fd625681448d2b03b406942bb8576034a307c0c70c16183c37e86ed0bf21a547fa83d69fef0c741bb4fef834e021c7f74ff5801201f27f9c37b12013fc624586169fdf03fc17f86168bd3038422485570bd1185630a80c69fdb031c30586fd0bf201f277bc5231ded17a61f880670bd13fae30580c68bc7031c1bd85e29fc30fbc22c4f5b9eb6087a7e2cfe1018d1b9638086e50b2918f604c8fc50c793c0e02f8f029fd30d0c1b34fe781c23f961bd82ae9fc7148c22c4f719ee2088a7f0c6110cf71b7c33d4f658032031c7b285e49fbf1b143244fdd820e3f6e03881b9095205127ebc1a7010e3f5a7ecc1071f4d1a6633f86989faf0d9c0ae867d0d8a189a7c2cf85018d3f5630680c69ecf0d0c0638f6702b93bde06384591dee182a7e9c46709fa13327e8c4fd17853f3e1b0837c9f9b1c1c337c7010cdd3f2e36f86469f931abc33f86089f8f19247e2c6c50c0d3f0e04680ed05123e3a7e0c5a70b8d3efe38386b98e021ae2379c6f50de5184e30980c69f7b05341704f0985920b82320c6411e120aa27c6cf8d1eb11a061be866d8d0219b27ddcf4305bd3ee62d885010bb93ede16482de9f6b06cc1bb4fb38cc21a247d8c6fb1db10e1e15f83869f5f198434486fb0b913eb6166836506911c0e38287031e8d3eae16483490cda1c1437785c69f53271c28389be8c6b03ac31a4f55819a033c7aa4fa780e206dc18881429f3f0b247cf4fa5818e3d943214fa38dfa19027d0c6ed0c7117f637685fc8c2f01a406386170271178e30585e30c9a0aba7cfc2df1e520d227cec7050cd93e6e19a83769f330b7c7bacf430b8d180e7ba86029f2f09747cac6431eeb3dd41554f9385923d167a285c69f231bfc3014f8f80b602c27c6c25d1f1718dc7c4c6ff0c853dc67b886389eff01ac7bf4f87833a05ec063809b1f0b182c37e86009edf036c13a82aa8c6b023402880b08bdf1a6406385ef0c2917ae31a863d0bc617ac2fc86971edd3e0e30780c68bd3031c305860f0bc617a42fc86951edf3dbc03e4f818dda1a527bfc1d3043d3df61cb849507bd3dee063860b0bc619341554f7981320aa47bbc6031eeb1bfc3274f738126034a30bc6171ee31bb430746558bd619527b7c00907b13db636f86249ec33d8431a4f6b8dfa18d27b4c6ff0c411a4637e86909ecf18847b2c6ff0c191a8631286df0d4105c604781709ec7041c0a146198c321b7c31d4f618dfa17e27afc2bf071d3d762f5863c9eb718f406385eb0c2505d604781749eb3074c10e4175821a05d27abc2a9018e193437e860a9eab01640584f53819a0dda771c08f02e919ae2d38ee28beb17d43354f299e5219b20f1c1e303ca168a7a8c5f71e5d3d3e2d38f470bef17dc3814f4d857e162a7a5c3490b2613327a4c0a508793d1e2d385dc9e473c8c3364f4585c23d0e37886598e0219627a0c6f10b9117c637985f10d0a0df22fbc5f70dde172279fc5e30d4e115279ec3570bad3cee2da83d309313ce616882f49e6f06ec1b94f3582320b82799c5710ba53cc62d385c88d0317dc3404f2f8b661772331c7050cc53cb623384cc9e571c0c794c7050cad3c9e16382e09e4b13ac2eb46e7826e0c1230ec6e70b2917ce2f9861c8d6f1c1435b4f238e0a1bba790c5f10cce0c12358c7050d613c7e314865b8dea196a161c2c301a53c762dc8f1b826e126a78cc3530bad3c5e27a83c1086d3c56275840f086d1b3629286f30dea1b32789c1db05020992788c2e9021604ba787c3a108253c36083812e9e170aac31a8f098dfa193233bc6fd0ced3c1e1a885d687c701d41f14f0583ba077c2d143e180ea0f82781c2ef025d3c0627884389dff10fc22b4efd80de0202360c6fd0d813bee278843c9df31a4477bc6fd0d4d104e04984129deb083c2a8421581260e6c10a4ef380ea0e641f14ef180de0f8a777c06f01e6020210ac4250825081610a820500713bb627c8eeb86b2175a774c3531dcf13e42eb41e183c2099236ac7010da93b9627885d69dc7171c770c5db1dbf1bbc76ec7050e053b6e2d585c89db316b42e44ed788e211cc01c4ed5859a0d7c1a34ed383c208a2768c4fd08ce132a1fdc3d307f5) (q (ReplayFast.packedGroup 6 0x18346dd8d710c6e3d747c4861304ba09a4710810700b202347ed8ebb08923ac47458705820e01c418a830d0902168c78283a500711c060e98089053601ac17e860d0c6e18ec7ae8f890c5a19ec130825d0686099c1348c2f1bbe03840a9837b02a206846a483691b26184c083870102ee072c2818fdb1bfd1c06083805b1eaa0f94097814505de1bfe2df83268c4b03ec31246fd9cf237bc72786f585420d0c0e986ed84c21bae322832d9f420872192c3250b360cb212fcde51c7e38a4716834305421bac67b826b01b63e5412f46eb9bca38fc0d38e2905420d0c716803b05fa023480a8c5102a2367c038837b06ce054c33c8d531f120164083826104be073400981d104ce00e47eb8e0502ee3e3c05c80ef0dd60bbc71a46eb80464022374c0851ef118f6042863c8dc702147c246e180d63d6a36fc06b1ee11b6e2d68faa8db303647c346d180a63bf22f4c29b0bd117ae03685ea8c4b0a8431246cf88863f8a363c2a31fdd1b162238f7c80fb019c03e421d80d6087204ec08501390976044825c82bf021c0af4163810e058a1edc06d07b50f6603683d88133021404c44078116101a1ebc06d07ad0f7e03683de87bb01b41ee4161810e0582110c06b044108960358224844701ac111413980d204e2202c08b0809026e042809a813f021404f426181120982204c08b0811097e044825e8c3b1bd430e46c38dea1b62359c6f50d65199e37a86668d4b1c0435245e78dda179a319c6ed0c651a7637e8fea8d131bf434e46878d121a1a33ac6890ce9198634486608d7b1b4436746b58da21af2357c6d10d6918ae368862a8d371b8436d468f8dc21a6a2f6c7050bd919fe33f86c68d1b19fc357464b8cfe1a3a324c6df0d8518b636f862c8bcb1bfc2f246438dfe1a32318c6ff0c61165637585948c731ba42ca45ed8dc6165200cc5ed0031179e2f380188bcb179400c46278686069c15083668c1b01ac7fd43e580be3c42155c0911e2502e604680b8816b023405a422980e608a2132c09104c9078604881e0828701c40a1414980e205220a5c071029502ce04680b28163023405840b7811a02da0a3c071028d0516038814482df023c0b7416d811e05b20b9c08f02e5064603a83e482bb0e841f040c780e63b4a01dc639007638fc73c8df9033a397c0438f971912054c6b8810701ca01c40a1814703723aec063826704d2388468e8e8a818f074c14d806b04ba190c37f860d018e11242568eb0807718e401d8191055637bc6378e2d1c9e341c04381a705460d0c0e980d704c2192436286271ce605ec0ae90191abe099c1378d1d1c210aae14e82ab1bca339c6f4808504d6074c80d42ab853a021c32582ab18c233fc070803d06f605ec0a98f791ab6099c13a8e0b1cae3476177805f020e01c40a18147019e12b425184af1e0a121c10b80390a6a0eaa155c06b034e021c14e80710686074c81182610286051c32181b90dfe18343278dfb01c2031c0708d1d04d60aaa68ecd1d089212b468d4dfb853a40945f3464b810e0a747148c51201a33da305c0711ec5064601d8639032237bc6378e2d1c9e021c0d3834300ce0a8c0e982610c86192437f86c50c1a189c06f80c702ba357c08380710286051c0dc8e85089212b4740415d810e03ec0bc815c832300ec31c81911bd238a46308087034e01ac0a9860b1ab5190629c80388c17041c02c837b053a01c40a18147019a182c02184871cc518861218e6a8c17038404684ad095239947348449018e3d5c30582670dfa02d42fc807d07de0fac73384311cc5178e32e86e10c95064601d863900e206440358621185e054c6a481070286051c0dc8dff03420384044829d0bc611242568dfa8c43074c0358089053a01c41a182610c861bfc306864f0c8218840838143028e3f9c070900186f60a741574fe78372069c14e8ca501ca031c22484ad1935190614e81d301f605e43124621853a02240e9834304c2190c37f864f1fce300a0c8c089053a01c46288de501c2069c1a181531aa6041c0a18147019a06e472481910dfe188432182611f1e004c800419180ce18340638449095a3912040c351051d00ee31c803b1bde38b472782a303a6405c68380d902f640641378e11048239ca01dc639053a190480e8de9010e03941bd901719fe05ec01d80811cad063e0c885d5031d00ee01d80551c1609d47bc408180e240a40838143019a0202814ccff1ab601146f4817b01ca021c7bc8275204f0904705501d853a02240e99017203a339c135901ba036097280ec1d3053a4074688902581b609ac0bd9018a04703e40838625204305ec0bc8cc2a03b074c80e826b04d2407e1208ceca03b0a74044834304c2406e32186ff0c9e0ab280cc0890686098432486c50c0e18940028098855b0a7407282aca02f0144075807101013d66135826919d9189604481a7068618940ae46419c5237941bd80e506860a7471a8089048238140e882690c82098231ccf590c7238fc7cbce791cbe3a2c6fc8087202e03947cb501784d209047104f9783a60a6c7cb4fe980de405a31cc6391bde38b47278da71f1b021c0d3834301fe0a8c0e982ff04c2190c32486ff0d8a19e43138fe9037e057231cc29d202a406431c8da319fe0bfc7c68e0b0482395a7c6c0db00d6073c13a8f0b043918e614e808903a618e46c98cd50686) (ReplayFast.packedGroup 6 0x37e40d081071fb637fc14f81d300d6022422185230c2618447ae8fdf0c92098430682fd06ca051c245850e826300ec1d285e90b0e04c2262c53b0c8104c614f806b011204c4262819b036e06ec0a88dd51b6218846eb869d0d4e09246ec83f90d9d13160988695053e01ac04484c50c4e041c7ec81451d4a3a8c0d18443095a1a7474d86a707de1b3a313c19d02a236c43108626898b1a547ee84c50261189e1c18e62898b05446d8838306e504c634a829f03a601ac044819d0c4e19ec098810703721bd475c8ebb0886148c30986111eba3f7c3248261068a18347bf82fd0b6e0c140a38665091612b42868eb1098a156437246f583a601ac7d286f505fa051c2568ca5088611247644ca59d9e1104765467b8d2a189c0ce81d300d6404c0de8fa502a237542208dcd0c8f12940c84627833a0a7c03580890c4e041c0a1814505fa3f6c37a8eb91d76110c291869d095a1a9c7f08eb08c4f06740e9806b20263e9431381510c41189e0e9829f20260d0c13086471eda06740358fa50c4e05440df8dd502c211042618dcd094a147a313c29f03a601ac1a18fa504c2191c33d862705fe37542208dcd094a147c28e852718a311bc27146959a62354c34a8e731a620a7c0e9806b18a206e40a981d300d634c46528d07895a0642628c153033a341c1a18d3118a232942568d1c98a314a47ed84a90a3203e426190048d2b01ac0e9829f1aa634c47398d31033a341c7d286950372054c628469582a634c40388c511fb600b434a90229aa7054c6b44c5198a2360a683c1531ae132966b88d851afa069c2248fa498a3110c6c246219baa110c6eb45e9874a074c01d8621185e18942f48c2e85170a2c2eb45e98b0e17a261fc4f70bad17a663e8ca318a2322414f85e901da3a2a2f4c29f0bd20674745829f03a601ac044808d1e223f547c4825d04ce02c40c6c18d1f5517a602c805f17ce17a461f4c51833a074c0358fa5088611046528c9b1f1a306c08381b909620512312cc031c2205347b186248c4300ec1d280f10da218822f4c17b0bd11886716823f01e20a7c1238fe9204234442f48e18874b00ec6f28d0718a2019c06f815302a238d46a98d9f020e3f647ed8e3f1c9218842248e45062b12b40a383e1061a0c541d1c3a50746168a310c19d1f4a004c0e88f671c0a05dc7e186208d331a641eb4f6781120a847b34fd786ae0bca7d2c08905420d0c7d24fc789e210da7d5c18b0bad3e5e27b81949f2b03646884f8f81ce3a8a7c3c05301aa3bf2312cc890c4a300a7c2c4ad028d3df62cb85d29ef30b441794f71848e395a676c4430d390e161c285d68c434084310817b19a918860bb8ced0c4205ec6884ced82f633b27b1cc1b1ce631f2745cbe702f617a411e8c3e9d0b14cc2a54e73836e0e0c188836e9cc70a7c0e9808900d63e0c7d08e8a9c9f38b4617461b8c363d743064e2d848e37ca708c179180537ee27a85d69a0f341c71a4def8376034a12fc1d104ba097c0fd4d5f87260f5a683c247007700ec6838e729a3f06dc03880d29a3b051401a83e09a0f00ec6fd8e5698df087c00b83d88c070c8418c85a2855b14cc2bd403b8076357c1568e4f18de341c716829f1bde05ec06c85e9048238422f4c26f1a390ab66af803b0bd2180c0728de903a60a6c673826b05591c16072817f008a1c12301c6031d0a3d8a67fc2c9068d180e0728d1f19fe31840bd82410c06011c7054e219f6e3ca41a34da7883e026a301c29b0482382c13a86029a3f369c7318e211a3d398e6d3814d1c422f9c6018049090e324a68fcbe7183601147ec8c029a37346c2ab8d1e9c43074c07282411cc5369e0e980e50536369c5f38e21203d369e072817b0e0b09ac38245e98bd238a26afc03b202a3dc4637cc6f02a605446af8fd91b4d3dc680a803b1bf631847b1c1531ab63f640a88da29eb703bc0c68433016537ee2f4826d1bf53d6601b83c89a63054c0a88d309eaf3c2c10f4f138066085a6fdc0e51bf53c462218441194a326c0dd8f0380ea034a769c57b0a6614ec10b4e8b843a0bf41b74e8581c209b46fd4e819e0a085a73cc5fd00f9399e2a482569cc73d646ef4e2183a60a6413482ac9bf7074c6efc299055917a601d85e918a238d40a98d531fb2401a6ddc0ef086202d268ec04703a21c1604c8fc704b917a60728e35053209042f48e0485df0a64177439d873e0e742d1470183521a72376c6630cad1ba614c85e984d20bbe0e882ad9f2a097212fc6330c8900ee01d825f055a37bc7278e7903a60a841a182fd0dd90ab6156825f007617a472f8e5719fe0dec6f4817b0e02382c06d829b0e0a318401e815102a61ba46d18d5b04ce0c54186805f05de120478285a30a66085a382ccff06f637a40bd90270e030a6c37ec0db008e09d437446eb8dfe051231dc0db0c07180c04c4621820e3c0a2f4c25f03a60a6c156803b05fa17a4673826b04ba19147d0860c8bd3074c14d86eb04c209741a1826b1a310ab612f803b05fa1bf480a825f00761c046f48e5f18c2021c0d381531ab60bf40a88da3020e016472f80e1053602340358e571fb639a4156821d039e382c3828e650bd21882156c37b0c763d747b5862d0cf6184c326836908860ab42818e6704ce072c077817701611c0612f829b202a01ac01d82fd0112074c3808c891bf203840a8819d02a6))) (q (q (ReplayFast.packedGroup 6 0x332c067808f18a214641bb886f1bee3a3c1b28fbf02b21d52437c88d10de140443c488d89fa141c44647c782b237da272c0cf0126023c2cc851d09c91dc62788fe88edb13dc78c476b8b023e3238cc7190eba3c742d685c90dde3b742bf889d0f8e176a3aec09301220ab23adcd4102f632ea38cc75d19963b3c7ee8c510eda023c3ad871902b2363c09b876b09721c640e087708eb702340478353032e04640958ed90eb63fee37886591e113f7627a8767a00e1d9a665c33f1fba332c7fd8f870eba3f8c19d875b059a3e5438c50078126024480350099f5e0b82803c57d055a1dca802c3511fc13fee6658f870ec53fbe10582909d930b1c08e82e099970cfc7ee8ccb1d921eca7f3c353011a023c7f34fb3812602442bf82ad0fe93b2619d8785058e3b243908f95823a3ecc1704ec98f0a0b1c046808f06a63b64378865905c2046427b819699973f8c04980911f2a0cec6654d3f82f632ca665c02d003a04bc7ec8ecf019e0234665834306ee3b22665c02d003a04bc7ec808d011e34fc0bf814d199534fe046808f196209ac1378d3f047a34e27f5c3650cd51f1e3e383651139341613782691a09383e37886591f6d33ae675826b1c1d3fa6049808d08b610e27eccfd902f63f64046809102f232da7f3c4f303293e3604980910afe3e32628c093011e13a462846e78b721b9a7eec7ff1fba3f8c3a7815910ea13a43ff8fdd1fc61d3c0ac88750126023c6284fe386a63e5e046808f1f2d3f76046808f1fba1d3c1a98f969fc3023404882929fbf023404882949fbb3f747ef8177011a00b400e8091011e0cec09787ab023a32c469c826f1a793f7e0bb808d005a0074048808f047a0cec09787ab023a32c469f826b1a793f763be808d01223f743be8351011a024411e82929fbb0ac41484f7f86aa3dfa7c3c3511f0d3f660468091011e33740bf8d3c9f873f0c3eb83610f6d3f0e1af836510513efe43c83650f813d6e1828f5b0b8d3e56156857f0e813e1e04680911f0d3e3e78e875c9f1b0ab44254f8785620a4a7bfc20705293dc6046808f19c33b246704f638b5a3d8a790cf210e113d9e7ad83049ec70c142e48f5b8bea1bea78ec093012215fc78e4f518126023c7e54f1d855a1f1a788c6ed06093b3e01680cf028533a60bf817919d1187630e87088f970d443e54ecb8baa0e3a670cd4302fe3382764c17902f632f275dc4ff0fd917be2f783d68b1b017405a41e98b1a163c24c41e783ce07a42d14eb981120a643094eb19b0a0d640594ea58116111c34e4e9b854606bc7c14e8b80b203b413f80b49ce716bc2ed4e6b84f639a60ed826487ab03fc0d280691faa3e0c30b85e51f420f54112405580aa3bf2381c7030ddd399606382529cc7106420b8cbe9cbf3efc2664e57898e1012727c5e50bf539260318038914f0a640e8826904b922860d8810d0295224669a84a51a5d2206168835705e921c607680b490c3196c342484d86ca3d4240ec4f9015e06623e5c2b1071d1dde10382f28e8b11d426f470b821205b2211c70b0e8a108c45084bf03822202385c77710e2108c45088a7010e022c426881d06a6224444084ff099e1aec35a86b30e1612ec43084671f723c741ae87cb066e0e22448c423097e2282426c4231142071c25f88808eef38b41ac8777084622842bf8581112221342078d311c8b0aac1564e2d89da175a714c3a107c5386605782969b9b15bc2a64db1841634c26c2c0ef016934c62b58d528847229c21186a58de23cc2211c6b9084622444538087011615f442686a509de13ac6e688808d4b108c448866f0afe1ddc69885d6884736c421188810d4a213427786ef1dba229c2d3845b1bfa14b26bec46f091120fe1b0834a8d4b36c437886a5084622043d1c4ef0bad1a963378d311b09108e6d886f10d721a943d188a7010e022c0428d7d099e21c42748489075a0f0441f884d089e108a708c3c10911382e2df84b69c0b16fc1944dff857e0e326fec4fb0bb137a61638363060937961a785d69bb30b4417b454f8782153a6ebc6710cb63c223fbc4eb081e13723d1c119010e02143d18745030218a43798db08f47046445385a702561e8c2e486f10cb23c243fb4dcd90e2133e27f84ce9afb021c045846508de35f26d8cf31114d368e09484889b3f14dc29a80389b2711bc26e4d31810e02241aa8d309b0b16043bb4d7d89a221c26b8c45b0a5935a63388d5b8de63b626a9c5330a9934c63fb87a31a3b0b241a64ca58ce231f637985c898c31184069469780d61a5c7c08f5d1f06003c10f46f58baa10da34ac4eb09c519f61cc83e08c73157c34d86388cf70174059436b86860daa320cf910d25189e1ec86259ffa01f21b3c29d06f6184c33e83668c4313cc0cc45e980a202ca287c1b1021a05b21d2c11302d90a2e06e8049083e0272098c16d02e2045426e403b807604c47148f7118c2054c0a88e571ab6368c0838fdb1cd23f6472f82a301be37a40ce808700d60c5473284490d3a17e4145807d00820e92145c3f105150e9611e8e0a8517092473541318262037c01d8e4f02620e9401d850f0bd20a2c63e8f8702610a2e06a824701b22f9c02c8f5b1f560a2c05845e983a6189412380d51dfa01447ca450f826200ec7c7824701ce328a098c3a5007617a4098850f0b0e37f2287cdf302a635240a88d931fb2) (ReplayFast.packedGroup 6 0x2fd40e781d702022fcc36986ef0a9215142e288948207067c370410183ae07542f6401580de01cc5fa807117de019438988630f420a8c17f8f830c2e3e0400a810102060f7c2ad85590b8a17b437747a18cd6219a05fc06f0a420dfc3d08ddd017e3014447c0cb08c6130461a858300de01cc5fa8075180230242ab888f113d02fe2908ddd0f4201d403780bf18f613042428fbf891631042eb861b80e601d40378c4f00e23064013801b00520bb4097834106b2061417e8265185a317c30d8fbe9883009c00d8c318bae37941a9812e817f02fc3d0837f186201bc6208487090a3684655904d87d232526d0c07300de009c00d80290b0e175c176812f06b2094c7428216988301bc2c18243188130c61bf87a100de31fc6188583190530c603787a107d21c3e2438c78817f07b43d0807300de02fc387858704a5223e2b38569111d1c3e3d08583017f01bc1bf8ca918fe121c64a8393009e0fa4655870f017e092463840bf80e201bc60e819f00e6314c0e780e5017e3652387c06f010a021c5f48c310382060c3874d95853601943098f5d0266087205fc07300de314c14d8071183a03440328027017e0f44222821f194618dc2f280ff1862136477147a186fe01c482687a120a2121c6ca8da107d6416e2c18da582a2371a6d0c4850082377403a807300e2009c00d802920ae16242eb82ed025e05dc0c5875106b20bf41328cd31b3b05446ce4cd380ea01c4032815119a6369431e8da0a0af01d403890189b2b41348288d9507d6090c6cbc07500e205446cb4d958f42121c6ca904d048641426cac07102a236527d5c07500e20fdc1f88faaa0a31e84828905707ee01d40388faaa0af01d40389036a0a31e8403883eb07e235ee0a884871b951e86826837f0196414482b83eb07e236246bd8463085e37742c385d71a4601cc037889f04a6172c0f682eb0de21e8482cc65905c9415e03a905580e2414e0a88d2ea0a30dfc2c190509a9f090c6a7505180e2215a827c2491ac141361bf8075209a35ac6b383f10b0635ba826c07120260fac825c487209305446d6504787d63a5a395c18b01610dfe03a806f06fe1cac63d9035208e121c6b3504786fe01bc03a872b18f601c40a78dae99cb05fc0bc8ce4a08b00ac00d90418ada0f22395c72b1c233774260472b8e560fd41bf807500e238447d5c4871e8f05446e14e1186fe1cac038889182a605444484c3588da13d4708480b8b4e1762395c06f06fe01d40388c19089e112c395814d18011cae2438485186a07040e3872b1e32202a61ac027003610f47d5812f0e870bb42eb4451839e40321bfc37f00de0fb41f783e7193240e4243814d181111361b08f4686ff0f9c1f7844d08a20344037874318f2325c28d806f00e2305c0398c4d1bba034423784e9091213042458c3518561b1c64285d706fe0dca61ac0270036175c1768185025d1dfe1cb84048eeb03440138ee28ebf061c0b6475781a20dfc1ba475185da0d4c1a04743890641041f785611bba01bc01485d70e860d641ab82650492090c2b687510eae172c3778edd0ebe09dc1388c588ebf1dd42d485d90efd1d5e3bc87a703ea22523a8c06f187201bc0398c350ea21bc438385cb113e156c2ec88aa8ea301bc014835904ca30dc1ab865904da1d5c7db875e8e97196416f47439bba15840e0874b0b961bbc76e87430b5217643a84ffb9ff6172a821d04317a605ec5f8504382fe05e45eb504187ce0fbc0378c79090e04d281fd03518f540f603a806f18120fb4600503b86724092313c017000e189a81cc07500e201bc61083ed183140de0a88dd29aeb01d481b83ef07ea35d281bc07500de40ae60083e717fd04d6038806f205504ce09a81331ec940d61f783f51d2540ce2fc869107ad40c6320809a866f16f419b85d29bbb03446ee902f89761472815c61917f601c40378c15829a305230cc15102a634a209cc2250c3204e2814c14d18093776814902b0ba23774813902d890a175a815c5d100ea01bc013801b1bba327c6569027090e0bb464b812f07d20d4c80d502980e240a40a88db4a05301bc6404ddd867e054403a80711bba37441f8901aa04f01c40378c1f029a301a812c5bd0ba5408e1b18f2f203f0df480ec6870e1920761ac881c9a4701d4039807102a2054c6918d2f0aae34da42bc15102a634ca406c857038e203280dc837038e20126edc1511bb540660a88dcea02f0d5c773501380ea01c40378daf02a231ea807cdb302a231fa806c29b0dc117ae2f5821e9fd306c47fa4e7988a639e43554fe3885a3f761cd841282c7131c0b14fbf834a03fc09c4fb38752168a7c7c1830e153e362d485c49e3b11b473bc5bf0b4537de279852c9a8311d426e8e29096d335e19f85d299a3103c21d44cb89fe132a665c359015e0a4a437c05d0171216e6248e3107d638ca3b1c519011a0244158820705211c6672c8d1504d639da28cc5191f661d8a28cc519097e1c62428c0930122403a38cc5191fce1c64665877d0e9e1dc4046808f10a2025c628887502b2337a28cc7190a3221563be809301220ab43e3c57f11311cce13a8cf88a333f8c42d886f1996314425d8733019e023c42a85190f8d216e6288ccb10de3ccc2dd885510b613fc435488d8126023c27684e090f321e466b841719a121e620c841b1b8d21be3b6848b1f1e)) (q (ReplayFast.packedGroup 6 0x2fda0f9c06f1812310c2a882ed0e0612e43b7878f03ea217205fc5d103e60924037802917f230e45ee87030ede099405f41f38baa01bc072829b03e60f545ff8be3187a1e84023874287ab03440378065004e0e4c3b7835906aa1f3c0b68bf317a62fc40e7804f010a04cc1ea476f89721da23abc10300f2005403a807300e201bc6278c49181e2fd4626849507ce0fa46298c570a56175c38182430972184c124876903e6311a081c07500e601c40818d9d0eae010c1fb810300ea01c43b787750f321f0a3e7c027003604ba3e1c1511b5d1e6603a8071206e14ac03a807120a61744013801b0052175c1768703025e184c12481770ea2099417e8cd28eeb1d5c1fb8103002a404c03a807120a613ec03a80710e2640da3b7c75707ea040c82b409d84ea02723abc07500f2040c0388f468e271744260807500e2174424084850d8312dc62085d70b7e0bb41a0410380f20fac1f7810300e2416a302c2fd0dbd040e1f883eb00f201c40a88dca80f30054038810300f2121c30286c107e21b160a88d368d8301bc24380cb00e601c45f78bf5207a302424a8c050aae118c25c885e8c0b00ac00d904100f3121c360806f020600540388079092a2fbc69983f10b0634da03cc6c1002a040c224871300e601c436283f10eae160c6998d55035a1814662842d1b060e5c1248d6101160a6c07080651f0601e47c08d9507be004c10d86168c0b160c20a904f01ae00f40398d5500ca18146a747578d8a10542248d89084a361c1cb87571a460f7a3abc6930d3e101a362c06f082a1124039807100ca30145f78bf5084a300c1cb85831812155c36286930d3e101426184c70eea2fc2360c10307de1c4c1f6806f002a01c45f78495082a11243ab806f181207540388bef035a019407384570d4e1b04752869d0a1a300c04284c31fc62f4a3abc5230029040e24381028e57073c10e4713890e01c4694806f02a22fea387cbfb1ace0fbc6b54703804e006c1aa8359025d1b8e0e986e08c9f1c0c7e046318c62193a302c29b039e09d430246138196006c39546058dc602741e886051f42087a293c36f190d07ce037802904ce09940f98bd904d22f6a196c5ad1eea3c9a0f9c26b04ea30da05fc26f18b1005605f801500ea01bc0f9832d0a5214ac6408c9f0c2632b41f485268c2701bc309824918e5184e013801b18621744037807318aa0194013801b0052121c64b85d705da04bc1a0817706b2062c17e8beb04ca012431e8c64865b07cc00a806f0c260cb465483e70a4f121c64b432d802a02fc0f986130e26149c3ab83e700de1dbc196870e8edf01cc037848718990cb6220876f0006001c243807100de0194013801b1932305c2eb85d1033e039c17687a1025e0a7c3a88f8305fa0cb23b7c7990bae17443b787a180de009c00d802905da04bc243835904ca31723ccc06f090e32623b7c79904921dba3ccc44101d21d0e3a181d3053e0224038806f004e006c09784870bae305c0c2875118560bf41ea476f80de121c6354757817e149c00a81f30c261c4c039806f00ca009c00d802918a631fc65585d1090e32542eb82ed025e05dc1ac87510316099417e8be918c60124124863d18e11c56651841b17d11c4e03783ed07d2121c64a461383e6005403a806f193a184c1f984871921184e30981f300de01d405f8c9f01a212e428f461383e601bc03a8c7b1942174405f8c9f0a22184c43188670da7169c7e086ef1dba1762309c06f03e601d40388c1918f632842e880d1026e184c3e786d310420924636837b06e6321a369c06f00ea0cd463d46138b56171437b86ef0d363b7435881e90bb2157445241f3817e01d403881f307ea0fac80c807500e214a42adc1511ba107ce00a81f3017d125e7d78f0883e7121c03a807103e60fbc7a341f39b4a14a40a88dc8817f005405f80711bba22140f9887f0ace16a42e286f10daa156c1f5904b110a159c2428613004e006c2eb856d05da21ec3cc812f0a62125c2a2461380e235ea2adc0bf03e621fc6ee88850ace0054037855b090e320c64c83e7195612146d0455b817e3774442887f0ace16a42e286f10cb200542ad84850bae0bb43cc8f090fdd156e0f9801500de160c63f83e70e1d156664183e918f107ce00a81f31f5607cc00a8485017e01d4038855910f615b481b4559a02601d40389037004e006c12185d705da365c3cc812f092f07d4248c3590edd07ce00a84851bba01d40378c7b1f7e13020f7c6f10cb23c9a00ac015020701bc03a90551801005605f801507de0fc40818d891b1614a4691887e820700542c183ef00e20544699410182a234d200ac015020212f46ee4101802a01bc60380bf091601bc0398bf500e22fbc5fd81010a22149c2948c05033e039c81e844103aa1dd42eb8bf1010e03fc363861717fa0bf43ab410180de01cc5fa807117de2fec06880650e2a223c602903d0882075408080e70c2619547ae887f079e09245fc824317e6040c0e78815043a0dec17e837517f9040e38a806506f20cd419d82a90f861e640f781f302650406038806f033e2fba00ac06f180e3844037807317ea01c45f78bfb033e14a46028d75207a11041f683e701ce174400a83d30922125c08081d502060214045808717a6300c5f884d91fc50756037807317ea0a6c1248bf8820301bc5fd85d100e6) (ReplayFast.packedGroup 6 0x20562d9884c901b018c80847f3834e3e9207ec0e501f91fbe6828cea8f9f01ac74d436b85420daa382c2990e091f0e07986d089b7112c26d449b811a126a04ec047013907ce1f881f282c706a40b1478f89d6334206ec0dd1b4d1b3e07386ce8ef3039480043d5887e0f521e6c1b50799075602281d489cb16ec272476f836e3fda3afc10d1fd11d5e1b18f2e8ea303bc75847398b02401a397c05b042d1c4e1cd84888e171fcc350c08701123472313c4a50cf9186e78f82e08bd7168419545e981de02da2cac6270bd515660dd851a8a0b16d42d585b117a1136e1f786d8893701bc07580d28927073c151821c892303ac2f4445188de137a217c1b50e15109e33e8e7087ab0e5420b8404876f045426d8ee2809f013c1f98543076d0f3626c851a86ff04347d3432389e63baa167c09300e20c8c18d81e30b460ea401c41d783b208a2081c05d0161019602b8efc802b00540a981d700ca0dfc08180150232032c038806f059e2f540bf83cd08c61e8460e861b090606621e6c01506fe01c403782cf17aa05fc02281d700ca040c08c841503aa180434483cd0c3630742eb842f084e305c60d8393088a101a1e6c4f903310b3e1bf81d700ca040c16787a105db120c2eb42cf8196118c21985d683af0dfc081807100de075c1d683eb07d20f542c18c2083af0194038806f06fe040c00a80cb02a6305c0eb8c1d08c61d4420a842517aa306c0228445072e07543008689080d075e037837f00e201cc607875702060054220903905da039c1218c0d0096073c1248c130536075c5ea85590936302c1ac81790e71075e176801502fe09d4248861a81fb05fc3894065802a054c07e852900e201bc1bf8103002a307c0d1850503ae1d7c0328bd483af1124038806f0196006c3a88eb10ab2305c20a842918160e4c60d80fb02f2131c20286a102bd0196038806f06fe03f408187570a52307c0d184490a42005402280d902fe0f34610806f06fe01c40398c0f0206155c2248065181a11442c38c1280cb01bc1bf807100e6303c081855708921d5c032823d18261d0c14d900d0926123430886df059e075c2ca862d0bea072c1bd8304879b01bc0388073181e01941248c1305363f547c887130486303207ec07106fe01bc3e18c1d0eae040c27790390ba200541248c1301d201cc607829b0882034401385d7079a03f4783835906aa05b41a08c0b09720bf40bc819d0dbe0f4c39740fd86fe1f0c08187a109de01c40378c1d07da1d5c81c85d1002a09246098073181e090c60681cf0bae0f3402580e905361104032849b17aa09d43bc80fd0edd126e1e680cb00e201bc032801b0ab202d4605842d01f6306c1cb819d1ec90f36038806f005202240428c110f1e2f5207ec29b07a60f342d5900d043e171431b86ef0bca1ac407e81a309351f0e0818071002a04641f788568f4301c41ea83eb07de371a3ccc4f5091117de2fb85d88f1f0a1413247758c6e08723b4c4d902dd1d7e043808501120344037802700521d7c5eb8bdb04ca0d640b6475f810e022c065806f003615647588429185d1d5e00a811902691d46065801b0862118c75887a28e2709d404c46d98db20fd41fb8ecc8db33b0c1fc8ec4820700540a9810285db148417646c189d610e230dc2ed0e7118167c880988ab30344013875e8a0b14ac2eb437f829a0052176c52306fd07560bf80d90135040e0378075002a01c405fc14d183101e62ce84888033115c3468018802b032c03a807300e201bc0328027003600a400a8079020602fc0ea8463082a15643608c911832313c60081ad0c3612142eb82ed0c0a1c0c0978be502ee061404280d90092026c1328c2d0c02317c07f861f053e057c28286d88c3712142eb8c410c3612ec40646c180e601c403784490d821c4c6268c17193206b424a87430b0e31aa3a1c5570536039434b83df0022005c80647138d8211240658463082a01cc0378065004e006c1f48c0918ae161c63a829b090a175c1768605025e2fb40c2808500921b6461946c18196118c27d85d10e2618f6260861389ea11b4244455983aa040c03c807500de31ec2c1855883ab040c03c807500de075463d8c7907ce31fa0eac079020607541d785d1090a005427d807500e202fc26084810d810ebe03a806f075e324464e83f319410ebe0f98c9907ce32aa05fc10300f201d403780bf18f631e42ac83e70b0631fa05fc757020601e403a806f09de02fc6488c0100ea01bc1d78be50bae18163818612875f01bc03a807118320194014808501b201242eb82ed0e061f3c25f8177030a1d441328c2d05fa317c07f829f03a6087431b8f910bca0ebc04d40bf89de02fa1eac07100de305c146c3e7183907ce1f6904c817f01e408180150eae02fc2eb41d580de35d460240bf8892068c038806f00ca00a40ea80bf182e2fbc61082ed0f9e1744121870302ee062c3a88c0d049209945ea82fd009e304c31e8c1083ab01bc2ab83e917fe0bb43e787a103160d4c25f8089053e2f8c1a080d90c0902fe24a806f005202fc0ea824318122fb411e8703097231d4132876904d6319a0eac06f051a184c1218c08817f125427d85d50a5a1124065801b03e602fc1248eb108520f540ea82ed03161f3a0eac1a300de01940ea8bf9180603940458f7a87ab01bc01482670c262fcc5fc826504d2)))) (q (q (q (ReplayFast.packedGroup 6 0x165c2448123218e00e403880d106e60ca472c50c7811a024c21d50a5811e024c2714ff7827e0caa194c329045a0cba5f6d08b17d93d7e1e0854a878b0f147fb43a98ada0ea4726c20b1aa530e607580b4982714d41df854a8ea30d4c7af43a98ada3a1423f83a88bbf054c0a68c128753424c3a88c390ada162c85284f71e3239e429990910a9a0ea486381ed0bbd1d468498c390ada39e4726858b0a6642443a88e070a96431c10a4e4d89ee3c647cb8e4ca1270f1c7fb4e4d89ee15b4299854b0a9a0efc1e381ed0402393423785df0072121c84950cb8b3e165c19450c9844e07aa61cc2c1057e13dc2b685330a9615341e3858d03da08047268e8308de431c2efc78b100a005461c85df0fb9431e854848702d2063a806c373065118861a986209cb31e2c61b801519a21ee24b9c9730b022a3a584cb091695381e0658462975716fc80645058a0a2eaa090c357033206540908e0697fb0d845fe8fb69c3b14443a24d159c3a34541378e58982b186460a8bfaa18b0f4c5d650c384d20df2860c3bf08e2122285fc26919fd177e1b08bd51f6e055c32b84df1dba13ec2ef4e4d87523a0a725d0b914bd381e04780388e67392c3998e069c131fbc7268cfb04ea3822854c093215142f61b1836112d542ee1b08348a173422c85b4dc782d2371a85bc4751ced400e80184e0a16b046463950b3819a118a858c1b1028942be7368d0b04ea3852856c0630a952e5e4ee8581172d037602480dca15706c40868142a1530e6c01c464f89f6193a1d4c3a908250e9e1d384129cff0cac19381b7028911de73f8bed08ed429e066851ea14b116c6c2416582ca064a851c5b31bd12c26584835f15693a0e299857b03b6424273fc2d11ced1bae375832498e331c473f83eb1d0542866b086ed1bd1059e0b384dea0f7118c2c54f678b4e3d9c7984889a0f6222284fc36114b94276195909b8222168a84cc0cd06e5425e1f683f918f5425624f84a71e092fb62df8beca12705a40c9509184ca15ea847c12100710b5616982d50071422e16b908a9b7701746dd507388ea41ca846c9d1139213f44e0508b85b200e2770c5a71dc142262ec85df0b5e2c141b08b468bef169c2fb4889958a0d9453d434b86c217747e6834a90ef04ac17d4867911221dc27e886688f316fc23c82d90b45421e23385071e75421627d86d2a1071684193508186c221fc1a54a6186c20d8c530507f86c20d1a83ec5c10b4541ee1b1836114d541e60a08e0aa0ef13cc2eb507585b20c9a839c4ed09b930367db8361181941c616482c714c941ae299906b113d41be7078fc0a0db3b9c2eb84ed082541ae1ac820b0b0a0a3a3f9c1d30fe5371e23e84de975716a45d54dc388ce134260bcdc7182e0fbc6e15069802a1d92833c0cd06e941964ec81f514ad213620b884ca0c7095c02a82509e37141c78d50619f7e171282fc33b1ebd369e27d8df68a7f14fc6d3505d86c60df278dc4671e35416e2bf89c6a0af117406950558afa26aa829c57d145141462be89b485870b0c1c749b98a0e26e2827c3bb091141367dc8c47988e1c22825c1ff041a00e2820c6890c01369e2d68da68c931844324850c9cbf16c423385071cbe177281eca9f06c62ec281cc1570325407e2b88cd6a03314c437249b789fe26da809cf2b1ac13eae27f8faa9dc33b842e4447788ee0812808c111028d403623b85a2a00f16bc5ae50018ade335a366c6cd0b913fde2b682110aa13fa616385ad06053f8e22f84389f7f169c2d685a9156528d651a8a4709fa28fa51ac50109fe28d27d9c389047a0e2a60fcfc1183d3ebe1d580389e6b11942c98f349f5714045924fa7a03e176a7d2c50710153dee08c90089ecb14043694f359e6a12227a4c1ed1f313d1e24c86b30d7531ce63982e49e8701640584f41878233aa62fc4ff18bd186e04b861a9e530d8c7dc4f1f80b203b405840ab89ea02ac1e1843c9d63113c2924e9b8a0e2e7230dc2c7023a186c0c046c38d86157273cc537040215325cac5a70b522e52708c4e908de37460318dcb80be12222f8c5f10b8d372627c8f489b4f0b1c3728f409b4b14042ec4da387a6159c2e486f70d3615726d0c2c70b6e17b26cec2c10b15365e2b6858a9b2b07d4668ccd11db1362616080d29af716f42b883390ba535d60fa8d61858e0b7a6aac3a71f65353e02d80b29a0b0b1c6824d37854a0a3a69ac5631f19348e508857d141134160f682de87530ea41cd8ceb8ada152a669c2b50b1520de00a883699a30b1c7dd4ca39e120b841638a66992f0d445ec4c7d82b2246a639cf430b951c4e0498039025e1c4a631c1c11215317e2808b9a98b313d41e18da2988f169c63e4c3d866a0c9261cc015108d30de00a8842900b00544024c31850609fc1274c2f83660dca615c1571a39307e7c68a5885c70b1c1714c1b856a0a5a608c5b306c6176a607c11902ae065a606cf2919fd302e1b08fc11e4633fa601cf091e863f025ffc3a90736152a5fecf2b0bb52fde0d8810d02dd2fd67dd85ca97e7281c1b189e297db11e42d14be988f204fc7054bdd9a3a3ca47db4bdb86c22c025ecc2b1052d07be0f78ed897af169c6524bd586c23e7a3c5c0150f1522961058550913f082c2a64895802a1c9a447c03302d922162b6854c90ff3f342ed487b8ada154242bc5a70b5a27ca426c0e31cf1) (ReplayFast.packedGroup 6 0x33c25ec51b097a147a3f0c2b50521149e067802d0a4e21145fc87e10672050c60c814d090e30023f0c093011a2f9464d8c91083620b40478c2d218e13ac27c87e10aca05ec3a047e1811e30b441a872902b21f82416c84b0aca20b2422c8990aca21125fcc56110a321442e945279146033c016802f1af608a43e68c4f18f60cfc0a18c1905fe149a16dc037006a0b6a03cc4f5078201e42a74695806a11ec34a8bf909b9080e29b82030a9d452e1aa8207051d452610c824e8a333e1c28c474b8daa1d2c2c885448443073c1104f758b5a3dd46b05147884e25228a2c29b043d10c6218867aa28708a4127514192521604462513f8cde3eb289ec57d16a544ee2be8b92a27315f4494513786c63c825a6c57d169944d61f184b6a26738ec6db82ff1d2144c61af8ed506fa34de12d8d36987f0d6461f4e2185923882897c4a502b94276193832b036e427478e8144a25b1a54895c42f09b93d660108f58a253016405c4bed97da00e2318c34104a10aa603382a885970b2c17042a980d201b460c41f981c20a640e8804104d20aa431881f88397148c0e546fd86f60a7437e512788de43e261cc4ff101501460288c38a24b0d94166834681b709d406d8f0a9b0b10a402c8d84a24713dc2444f7986663de27e3c45b1f8d44660bf911899b705fc0bc8cdaa2433a242ab8e2ea1071664841511f8aae4402561cb4915860d9453c511d81ae01f2340ced506be1a0288dc6670d66127618285930939338e0bc817f19c53d7688d8cc09a7734ec65a4eb9997232d46588cc1198601ac306819d01ca11147ae8eb89a8b05ec6a2511b82f6351a69dc17b1a7544660bc8cdea22f22643be81f50f554456019812ea22700c41e4511186a606526ffc3351bfd443e0f38264a217007c8854d21859a0d225fcc1b502d920860dc81488bbf20842ef8bf897e334840a88bf099bb02240438cdca21b151c876510b806a0f22884c0f10b15441e0a68cba8c97192c304490d928a071c4864917923e246427f8916a16304348584f0d80a63c32882c149028e0334881c01f1df9440634b83d90dc3004400b86e0a1ff43fc59f81c1122143fe0e381bf129143f61a882b1051d43ee80a824ea1f3103c34a50f7820e051a87ac1b7029143867db897e935f26bc87089b2a1df43344bf50ed80c6085a4d7c9af097e26b24d7c9af067e26c60e3898c935f26bc4af8561136a174c2de85bb12e226a416384bf135a04dc875836512fd26be2b090e113663df44d789b10aca266a7bec33d041e3df42a650e19362159c4cd4e558256220230ec61d0bb9142628486109a2b0db41c6465d869e4382213c8f90cba250c48484270de2196424781ed041e43d232ec65d121124be20884dc8cbb109c378865920be235c49781ed0cb924be21386f10afe22fc82f88d706a20afc337828f04b61f2c19a88eb125e0d9447c492f99fe23e232ecfb711f1109e21385610ae23f044a34427884e123c4a182bf21de197448c85651289197645f8fc1128e0cfc87682590c6a3452247c56d1aa5109e8778945084e251c7e085671231109e15f894503da22fc19f85711af6174c2c588eb0b2e16ec225892f091e250c107854b11ae0eb46dd8ef3058e246416f83d30cba109c687868f04d60ff472a8077018e095a247c5af0a6243cc1a788f911ae0b241b28fb70cae3b7433185ed0bc2123c18250f59f6e235a877c351056243bc4a190f3128e34d44a250f3867e0e3a361c6c30e1143b619f90eca1df0ac41a8820b051e43bc4a38fc121e315846a950ef867e15bc876c337018e0942871c3311e7143861988f78a1bb0d4415c838aa143018c85450278b664282790c5b31e423cba7f6c0671fd9349e079806f1bdd22ae222839707ad218e07d819d02bd20860a981511a4d00a6039806f003600a415f824f04ae15b410b47fb89d211423dec3531c591e9e070807c892f16ac24b4101a1d2438c41b801521ba040441b90ed115504063d380d10a3a20dc3de886300e2409c0a981008f7b20dc6ee87bd067204d23d3c83721c2009c00d812f09ee046441b8ddd11561e9c3fd8f090cae3b747dc836118822082876c7a7058e04dc87583650ff543ae2d88f211f71032e06590df802a406a640cdb502a23202065c0cb21be43a62e184c0a1cf0b1c77a50e585920d22871c0151061219e1f58ec690a720dc433850109fe214a870c01517b1437e0658837002a30dc86ecddd17b320c4280884690c722ac28088628fa70d4c0b647bd8f7a14043e940cb819616ec61b40cb8b7e1e2c00a85a50f720b1c5ec80cb1ef6184a065c015108e20dc0658463105616043b283510572162c2eb856109d21b4c27f883297b300542dd80cb21ba118c415802b00360f2406585810eca0be415c858b06a202cc2a48bd8a1bb00541e084f5107215fc7838764a1b7167c86cc5970655435e16485eca1ab13a42eb4e4f9c9e01f2869c2cd06be0c0a07ec04501f90dae0d3836aa0bf0d3c82f449b8376126a04ec0db013938762738e1c9b8f13b46e3413380d204ca1b3c1a106cd434608e8f088eef0d543bb44cd88ce056426650cf86aa175a866c2c91deb0474804432989fe3cba17cc56d06520d5c77a820f0a9a167c24382f89cb3023c046819487530f04742432987520f1427c856d1cf23ba41e08c130aa2152c0f6859d0b3e)) (q (ReplayFast.packedGroup 6 0x162c01884bd070a06d46c44385897e1b64215858b024213ec24183b3081e121c2a980cd0372305424382a5070a35ec11e82b51aa616340c790ff0e52408c54387638afe25ba394cb0b0afa2c4a215c42b0b1504862c58729024210ae07880648243191c090872908561d8c1f883ed090e40a23aac36114d110ae215864702421d541f883ed18391d56215864702421d541f78c20885712f401881b9095210ac06947638062162c3238121097a1d541f78763191e0b046f747638c8e04843aa83ef0b161d8c17f8c570466320a3b1c64702421d541f78c830062162c3238121097a1d541f7819f01ce1104160823301a6315c0da8c330546021c36383d30dbd1d5601884bd1956367406981b91bb510ae853842b0a391ca632381210e5207cc39c8ec707d632aa39cc3ef07ce3262394c58b0c8e048412387291d520f9c74c472987d20fb474b41218062162c25e81211b11154e25f902e824304842a98ca1037240da2a9c1210b16091c75041218b1604840788efd048e015c74983f31d3904860128121193a0fcc6488553097e1b62392c57708711b6625d85168aa710ac25d84870a3a30040dc80be8857162c01885131b110ece23f84e2875f10ac2698fdc82430fe436c84870197054c6bf4031897e00c201dc4fb0a5900c603a802b003620dc6ee803b0b76032c0188bd91c0e3df41e483af0db2048424a87a08243217c424844f10ba0ecc2b28ec68077377427d883700ea01c400a884717b213fc25b8475106500c66ee84fb0b3216ec3fb8852804b00ec3928553003a02340178025006200ec09084f90e711c8676c8f231da9154e2a9872100751c9604680911efd1c8604680911efe1ce220ec7f506c2206a01dc75d083a00ec3cf85630f49154e3b887630aa6070439445538076159c2b4874711251076392801d019200b416e872102ee04bc08e87771dfa033c25c8145182a00c41f08771003a00b416e8177025e1d547ec803b0b86024c0468091011e1ce47c3834105fa0ad41488553045a212c20e8eb88eef1c840e0876380761d7443e856311051d56049808d011e40843aa817f19cd1c863ae808d011e1c840c784f710ea121c86387388eab024c046808f204235223a3c4f50782431a371c01d005e1b8a39cc76b0e7226ba3a0c35720ed1c9601d85690ac62102390c03b0e8e158c3a046e3856a085a30cc093011a10e2041c0cf0126023c801403b807600c41f1403b810600ec19982d10eee35ec42a436f807a3ff488e403b8106033c01782290ec60dbc01d87ff0fb61fe419e88030f26448201dc0830ec600ec30c8824807700bc11480831d9e00ec067837906de1b8c30c87d106be1c845f088ae8e43020c10788448c33158430c46e3810615844518619867a2142041c03b01061c943718721104a0cd403b801d005e158415f861904b11c9601d80830e423e1c41247218076020c39082b51fc20d640df874e8e431d7401d80830ddb1f1c3be46e38076020c37182b510a91b8e01d80830a321bb43d587d1104a033c04680910ffe0dbc1af86e305220d640f6874f1f3e05643e646e386be024c00e80910efa3b4c37146ed8076020c28c88250fa2033c00e802f1fc21df43ff836f06be1b8c30cc75d042d15560a88daa81af053c6b140838dda033c0168d7b028618642b08721003a023c1b78555025e020c06b8793029e364206bc1bf0ea9020e049808d0106023c6168cb11a92350c6a380d7007a0a840d083f1088a3fb22aac5610e42033c6bd836f0dda00b40a18619011a023c0c7811918a220b425d855510061f5c435835f026e3642376c0cf005a35ec0a186190ac21c8403b808d011e1c940c781190dd91c963c4802d003a023c0978725023a2fc23c9c36106c61eca30cc5610e42033c046808f0c32063c08c903b06de314441684bb0dda15543eb87af10d6200c166835f1e1216e409b8f108aab1e4c067802d02861ecc3f487ed06c615523c9c0cf005a050c1b087930f821efc28381511b7d1e4e1b087b70f2e15543c947b78b663c2432b81510cc637a2376c7890f6e1f6c41482c91e121bb42d98365060a12ec09b8810901315841f886d88e430cdc28c461982a60074016812f011a023c390881f0ac218641f881bf10111c8600e802d025e158430c8c290e411866067802d066e0cfc0a186189853033c0168c4502860dbc6144c4581220ce45fc8d590686358a614cc2d068630a2616c09102a23492614c1511a55308e69f8d3897f3033c1b94be18aae05446dc48af80ce024c04680830122023c7138de319ea38fc6cd8e3d1c06074406b803d01fe0fc41cb8e4e897b033c62884bc90eb0d647cb481f99ca3d7201dc75d00751b8e04680911c11155609b85071b7d154e04680911fdd00ee01d8527803a032477e44e59966150c65f43458126023c2cc834509c9132628e834589ce138a01dc03b068a35ec45143458076149c2aa85530dc635ec1a28f870afe1df21a2c8af0ffe033c0498091011e0dcc412836118b632246148e73068a1c1c37284c90f9b314443a46e39af6226201dc52717f2155c45487cd005e08a40678093011a020c048808f007611141bb8519103e0d8c5f08c2918b6067406c829f0dc52fe60178229019e02440478c4518460ddc625851906861f6c3d9836310052f9604980910af520d62458144905b) (ReplayFast.packedGroup 6 0x4e609c8cb4887f0adc0638cb701123fb2130c06b1335058e01a83e282b701f4003821c82232b0c65a406b805a009c00680d301aa058c65e881b196a01ac0868cb1010e044408782b7006a12cc661843f0ca6168c2ba8377196e0bf409f81d30c1a18dc7d08f890d3e3e0c130815b096110fe0068163087e32f2259c573087e168a258c40907c20e5c660443f86420dda0b1c02d004e00340698845021a32c440d8cb50222043c01a865302c61fcc6614163806a058c2588cc1108a04346588087056e069c40d8cb500d6043c088802d004e003406986530c2a1a8c1cb806b001a1024261843f0b4615d43c9443f8966147a0b1c845021a32c404382b7034e206c65a806b006a043c088802d004e003406986530c2a1a8c21f8f6d01f2331c4258cc3098e058c1a18cb70aea168c2048397198212d41f0484b99621fce03585770f271fcc65b46538ca6331c22484471982330c1f085730f25194e00684b1198211046628653088a330a329c4610ae6168c259851c896312c41f0443f908a043465881a7103632d40358087056e00d4308884b198e194c220843f1982330c258815c8ca70adc422802d004e00343298cc51ffe29a2425c44907c63302422c027005a003441dc0d501a5206e420803304510ade01982b7103608a2419ccc501e6228a40dc2b7158632e414e8832856f32d414d8cb9001a00b41518cbd004e034c14f8cb70066099415b83728623003418883768d171a340744223834622220cdc8751145013e14d80e5033e01ac1f18e290c8e0e441cc8cc3198e32fc7528e63049a1a2c0278cc8818b155c1268cc8801b00340cd401380460f8a006c0c5002633140068cc107ea3bcc65f40c580263314062843f1986110c663800d225e3302062c013198a039c062819b97a6003466080cd136503160068cc10336088c1f18e290732330c65f808b0189088e5ec822319691f3e044808b17c232da062c0431fd900360098cc5001a32bc07381b11962021c0cd8bd9196a01ac0db8cbd054606e466380c517a60fbc44440c597b232d40358013198a003465780e7088206c46588087033606dc65e82a31f063e847c080cd018a3bf417e8057220a32fc24584e587ce357a006c013198a11045ec8cb500d6066c073800d092a331c0dd81b5197a32c415182ff010e3e0c7d0815117a603165ec8cb5019a01544d7400d80263314073844117b232d4035819b02a22f4c0068cbd036632c404380c509ca3e0c7c083dd07da1de63bc8cc889cb2f6465a829b1972054427240c582a22f4c5ec80c519691de61269106801b004c662844101ce05445e98bd9196a0a8c00680c58aae212a009c0c51972004c272c84517a503160098bd301ca2f6465a829b0f9e3324035819b019a206c5f88eef1dfa13942a8802310761de4328864d1f421a740628ef119811de60728bd9196a0a6c3bc82af197a06fc0d9818f12352fc60098bd31dde1f3c0098bd31992033465f83e9198226ce77e80231de126be2498cb28f9f004c3fc8bd2802720b406f8bf117b232d40cd80131982155c1f8910104470a8c4d9401397b232d41118cc717e2066c7148cc3011626bc65e87cf1f42004c6578315895a0f8401a83151975004e15182ff043a004c7f8819097e3088c6638449088e33047148cc2844706e44cd40c5818a2f6465a85570892088c66381b9037632bc17f8cbc97c315dc6614bd997b2066c0a880df195e32ec0db81b1037208e41168233197a32c46638cc9196632e414e80870082341c66083f108923fb25edc425216520ce4198cbc97b304e45e94b098272228a561c233197529a67f28cb8936732f44d7c1b713370544657414b836e052a112c43f072a101a09cc237197500360d5806905fe00347c186171f42004c112400d801a003c09c4989821e426a457cf6100f9228e0a88bd287070e0c1b8489382a2050c657488988863bda264c1bb0aee132428f48838aae21f62c28cc890eb01bc07880d290d705dc0b6485f83420a7434e485d81120a847c148558a5214721cec39d1c91214e65d8313195d21460dc814490971fe46644829889220a466340e381c601f2424ccb9108b091c65d40e981d21162420c313197520ce1878cba905b160c6644829888a11046618cc50126349a40dc241197520462548cc68fff06748558cb08ff3093465d47f59bae43923f6c2c10b1603cc12c47e98afa28ca3edc57f20a11f5e23691348fa30ad48a5475ba2321d6a3e6cbdb16851efe3db87bf0afe1f023e3cac3160e0d7c55947c195622d141af8b028f7f15fc3aac75514ee0d94560475586c60d8453344ab95860d8c3aa44a1895612842d147b78f6e25b44bd836513311ede85e897906be26223d9c1d704b11eae4448b088f4b3b6455847a194ea0d9455f479f8afa26ca3c9c4b50b45059e27681668efb0dec88c8d5c8eef412463c47299cc635e2371c6e31b06106c66246e3883e105c66146d981ca1ba22c6c6e3052911567e484548aa70d841b18a648107146c04180d289330d8c84f43b395da2a741af8b2e806300c425f84bb0aa6145c85981b5224d04862338498806312fc0188e85024212ec28b8f1509d20ecc86a44bd943e3c24567442b8b62401a1d9c3b3085607040e3891b06a62c4a215c3b3070a3c1c0e3872887672d3c2be8b6a870b15fc2be899a8063))) (q (q (ReplayFast.packedGroup 6 0x167c1d1484b86e23a423bcc3530ef1212609b8365059a43aa422c5b106c23f3c80e85dc9083046481c483b82ba10da41ac1b302e120ce1af81791a4120b62788d70905314c42b2855c8aab155463b41318262138240dc56d1c9920462ea833d0ba6166c17a47ff8ada227a3fcc56f066d1fce6cc815118911f3e27d87fa8f930564690447785a211da1b3c35d06cd192e02483b50c96026a3d3c15b0b3a43e23c9ce0f1e611cce1b08fb88e4b13142bd4711895242c20ddc71103761c9479b83530e66023c7cd82c28ef30af41c747438252121c7d747338e223cdc1a981990e223102392d11106e51c4627684f30ab11b8625488208dbf11bc207912d091104e6299815b10f61e3c02d828302711b1e38386a38cde1ae47a5469982da05cc0da84dc8d2f325420c8c928d2321e46e24095812a09ac3994653a2123bf231fcacf038e2ada31bc35f06ca2c62223c4471cad185e0cd84412065064e0ca80590325183e1a890d48bf344ac7e5416f821205ba2f1c05901650e8e1d183e08b2b0afc6cb457585aa168a25aca6114e112ce2c0857d138912c65c18581138d124e2898166887f00dc13244098a76056a1efc20918350f766b08f2b18210f6e15c858a87070f0c3cc434f869e197402f90e286cf096c1a3431586b2064a188c1bf12810bfe2d485a717750ade1aa82071ef109e614882970baa1c92130c035004604ba027c04f1a1233bc1348d0284830d4c1c4422184f2178c16f421f8afa2b6a0d5c57d15ed06a61b282cd026e3d9a0d2c57f13a1058e0dd851c82b7103c2bd4139816203bc78a411181de02c2071c59f0b2e0c9a062cd8f02f6333a035c3530715013e0278e5104de384a027c27504d6383200bc1b3031d00360738cec80130d3c871400780ba42a2001c009001a044407180c500061a44003800d01ea3314071848b009e2f4c1f7844111060f72001c00d022217e4003800d01ea3314071848b095a12a46608cc70882068c00182a319760c4465e400d81c6031465c800d196a0a6c071848b00d617e43488f6b0272056c0d2821f002e0f6a0adc04f01ee001a09cc06b0bf232e40068cb50536038c245804f17a60fbc66281a5095204e4663406b9972003465a80e30916204414d84490346000e00380d5009e2f4c0338367034a33141f78002801b01ac00688410285000e3078003033504e62248691000e03540278bd300ce0f7c00881a30d39038e035800d028903162568cc08187010c1fa80e2800f002400383151981001e035800d000e030c0ad4007800e33140278bd3027203940628cb5053606940b1882c82b7002441a800900e206a4222815b198506a60038cc50272031465a829b01ca0d9c0d2c5571059056e0068f72801332bc02788a2800f04e40628cb50536013c5e980e5001a0fbc2208009196e02440698071195e067c38880671f063fb43078fa1000e04dc10e400980d6002465e81a5033e32bc68f808f196206a40ad41a5818a32d40e980890882013c5e983ef02720a6c072806700d600347c1860f1f42122c10e8137034900260628cb503a60224220804f17a60fbc09c829b01ca019c035800d00123e0c3078fa10916087417f81a5828a32ba004c441009e2f4c1f78139018a32d414d806b001a06ac65781a5043a18fc7b585f90f4e00240a2848b0d3106960d58caf05fa1ffa062c04f17a601ac00680c5112504e609c8cb883370fbc071413990fa044409c8025001a155c7818cc0827304e40388073195e32d40cd87c905fe32f41c18cba833704e40278bd300ea33041f88073196a037c17e819b196608f465d419b84420104457416387e2165209cc0250271013e424804f198a03cc3fc8cc9004a01bc09cc00d01a5013e09c87f9199201ac006804f195e058c0cd8ff51981066e14d844107da155c07486ab1f023e84637404f853603943fc8cc9033e013c660844107da447a027ccbb0482013c659416380d6148c0adcfdb198d03160a8885280d7058c66081a5196201ac22484450882331c6618cc50a520f32035c84502b612cc65a8163198201ac65782b7033e05441b38bd3018a441a0adc84500d632bc0cf806b195e04dc0ad8cbd02c633040358caf091612cc65a819b198e009c016800d0f9e21546f784091106441c06280f682b7058c660806b195e12cc65a8069056e0bfc3e78f830bfa3e84204855707a63324249815b04c232ca204c2b709661b7c65a4261848a2f4a0cdc027005a003441d8163198203e40358caf033606b424a82b70f9e185a0cdc19b196a01ac65781ad02c6330417e8ac3197232ec0728237045a09845e98cb3008210fa130c239046e33241f88bd2833709840cd8cb884c301ac65781ad02c6330424a826117a61d0c3bc43678d2e1b841ef41a5834a066e0358caf005a00340cd41a580d632bc2598cb5034a0bfc65e82fd001a0dda0d2ccb902c633040358caf06ce32f40d288291145069665c8367197a03940358caf034a021c0b18cc1056e03e4013802d001a185c2458495198e37bc42a80f70ff2162a1b3c0e5096632d40358caf034a021c0b18cc100d20adc013802d001a12c47ea86c706ce1a7c2458495196e331c069857719860e5c20484c3214d12c60b18cc100d632bc013802d001a12c2259c06b161232ba1b3c06b195e021c034834306cd12c6220883301a5) (ReplayFast.packedGroup 6 0x179c4a386230c8a439467f815f018209724fac3c11149251e47e836112a9246629d81ea880324a42be881b129900661ac84b90032100425d89191273071c4a34919837e1002466c57d17051e6613e87988803006425c8351080212ec59e440186a20d6400c81c10976243a0b8c1590d81047e50688cd02b227d208ac17317ee045401a9134823706d40b84027838e24e200cc11b004e047c20080191ff615842b3856906a239345a0411b823e100416480190972046c0e1891918063d142d48bc69233009c2b38019023e100408d81c31e12198437d84b91e622f1a08dc11f0032100478486610df6009c25c8359038e046c2e54027804e071c48c48e791ce15f447649e194ee15f4537491986a20d6401381c11201009e25c83511622047c20082c90032009c4f0891902b229a248cc4b906b22462534c2ff2011278608f801908023c2432b8f9d17a612e45b8490988060ab2470c09d1eee3dba200c3510972100455f8359010510061a8835908020704479479b957215f4560440186b212e40e18be087ff23dc2be88fa879f126456b411f823e12e41aa8351079e06fc50743cf8382047e1aa83590972235c1a8811e84fb05cc08a8035079d047e0e388cc803312e41aa8359003209f41a884010baa0d441aa8359004e12e408c88e100321e2c236848907fe0eec1e7846d070612241dd811f211620dc3cbc7991e39047e3cb879b0f12047c3d74837a11600e429d8f1c87ff17541a8835506b2009c25c811904fa00641ff8d23106e23ae0df88d0906f15f42bc473d8afa286239bc01d22250ffe3c5846d091243041e384010eba0ffa200c9eb1192070c4f043ff88da422c78e8d9f0f320f3e0b881b507c641e200cc35106b2006425c8027023a24244838911038b13fc2fb411f89fe29a208dc567128900660e384b906b220dc13e81190baa0474475873d0b7e11b4244801912860f1c860908b0a66168a00cc35909720464470811d123207140a985d508da12241d687370e76046c08f82c906a215a42e58bf50dee07c4347840107fe2434220857d079e0062470c4b906b22384584811d11f12c261ac835106aa071c5844bf1823a23d2470c355097227f41aa83590382232a13ec35106aa0d644708b09097209f45f0c1c711f109f61a8835506b2238458484b9023a09f2584c8f3023a27d2470c35106b212e4470836521fd271614f81d304b92386166814d1ec5203604682908fc73dc43a747e1805a04ba3ccc59f0b3a04fc08b474591c217e62fc891106ca238a381c9f51f5a2782360c35f1a4117e61b0835f11e115e652488d903862842216c45b0b150c2e0a690a2856715c4018427d838627f2041c1c7037e23e2013c4bb0baa0d6404182b30b7e11d41a88027081e137427186990e8a09f2013c2b3010611d42ea83590e8a0ad42df90a506a2103c87c87f70d3214540138113061608e419790991bdd0c2e2c5845f01a50ace1aa83510682020c23a83590baa0acc89684e30f32143c60a90151dde1b02159c40f01050a8e6b1814d1b5509f628a81132019020e25d89c508ea0d641aa83510baa12e4041848902320a8c87f8f310de2196413e8f091412071c515427d91ee2ae40e18ada81071f8c2ea83590566020c25d8475085a0e6c1e48e1100ae1f841aa835104fa09641a082530b7e0c2c2bc85a2856711d42fc86990493442c24440838fc611d41ac85d5010604641248488810717541ac835106aa27143a284bb097215841518be1161216fc04184a51a81020e2b085d506a20d541ac89c5097212ec15185cb0df21af4378865917c22c243a284751c16145440684890bf209843818c1d1c22014c02c808305660a42041c51509f627141aa85d504fa15e404190b701ee0b1422582e117e1307623a83590baa17e48528573217120362ea83590fc611d4124c24922161a62124c5d506b21f8c2438745085a0e6c1e4880d00ae3054124857705212fc62928a2a97c32c8c5048c0315712c265848bd991a2070c5154b0996122b6c0e188f696130b246018f450b5a2a52151c9291642070c5c442a185460a8471247e386a227141aa88a5078217541ac84bb077e0f1c23a90a509722c2427d84a70a66168c16290ff0fc624a40df8b208fc7169c7a787e314123bd448147e386c20d8c3f18e4a961317541ac87450ffe165c6a042b38566020a4e2c9c5161239325eac901038e2462584c56d13892b0e0f68bd4914b15b44524a6986c23d3a3e0c1b307491d16254850f0e891d563aa87c0938b0d641aa83510baa12e487f84bb097215f44e285a7158629a427d874502ae2c240e38a10961315f479886f10cde2c245e981c111f52f4e1b090e4961315f46314ac395ee250c8668a4894d315f47a78f310df21af45348eb106c22c4a534c57d15a23ac457b49c5968626ce0e38bc08297043c0a546998d32138a4d7c3651f71266e1b28f2e8eff16b42d38a9c8e7316c46d2469587da1ce2205c40b0d291116222877e844b105c11244e588821392457c4f5209d077e0ef910c914700f488e486382f2218a282c5c30a09224e2748d929113021466e4175836205d2218c0ef0861202e4059088910716ac6d1487d8b623c6a282c5a70a0921d65ab8b690a022d8a3d9c7b304ad10b602e839b085a0f221c0c3810bad17ae2cc85ea90ab40fc74e48538b2e)) (q (ReplayFast.packedGroup 6 0x269c3b1c4f51e0d18fe24c863f0ec62a3231fc49909de2a1c2bf8f0712dd126609583cf0c7e1f7424c8ab6961f055c0ac87fb16c52ade7988f4f156e1bc4377866f18c2348448b8159161e070c5b144998c7e0f3c79886f10dde19bc5ac8c611a422d3424c4ab7956e23d40e18ace96b32adc0df88f48fbb247c0df8b188c7f0f3c5468a8711ca29b47a784fb038615f431f8a8482571db40954763950e1f7430787628fbb2a1479886ef1dba30e4541463f905a29fa095c3cf187a32bc31f87dd02562c4479888150dde13fc6308b0e897b21d427f850716b104ae16684f71db23d8c378814d038e196433784bd21760d5c09590388fbb30f431f83cf195e1f745a6c81509f606a441684b916991f760d48c408c7f0f3c61e8caf15a218fc7a784fb105a1f72657cb19195e071c5b84caf95ae0b347b1813709722d8264dc0af09f2065261eca8714da30f40e38a84987b2fdc19184b91879324e27d882c98df04dc166836518de1b9a644d13f0e0d31861b28edd1f3a31847974c7d826e43aa637c6651e4219bc630c4fb1a42316e0ab87fa98af13bc783463789e2433a24ccc7d16c90f3e1e78a6d079e18dc55b43cf879e0d7c24c8a8c989704747c94c4583822daa5f3cbe715a130f64f1896f14ba30f40fa8e0e988312e45ad4c3d95163b6c5404be796e6246c5ad8a210b56433238ac117070600e220bc7150832105c68647159d2a107c688401b80361c5420b841f17cd30de7719110985b11b42604c2993120caa14ac3590529308e12a8251183b03c477e4401825610021d1c2db07452fde27b8f3c90f303b405b4015802a21e23a2c0150e8911ee00a847a905300544144837802a20da5fac0151b111c9600a87248e8700543a14575802a15d25f1c0151ee5001e00a8006873b00541ce4be1802a42825d5c0151b3d2c2e00a8ffe95bb00548544a35802a42e223bc01508ed0b5600a82d4933f005482b4989802a422a161c015058524be00a904a8e27005438942bb802a0aea433c01518c1211e00a8dee840b005410240d3802a034a01cc0150071210e00a8ed6907b44f45b948398b022682418c40f09c120ae1be825b054a332a402c57d16151f762be8ac88f7335ec543478b8afe2572327c64f12391c9e5b986978afe2692348ca3515a1193e0e08b6e898b22e40e1899e852b02bc14a4497817221bc02c8488876b005423d892f00710cee2d182e3802a131209ac01503fe412c29c8690820313ac20787f709c23ba423e816c80eb0d644be4073892a0a2a038c015024e423a037c107028900a64c4814480371a5c5f140158036005419f802880d70fac721402b87260ed200ac01b057e00ac61b84b909de01c400d807300de00543c5883100d61ee419a824f108e1f740f6879280d73b6c37786630b56005400d82c721ce1b9c393835d00d501c66f2801a8057006c0158015186e0cd419d87b902021e2c2d6846d058e3dec00a801b066a1ee42d6833b0f16439c393807300de448c0388253208a0f0444a88391b2a41a2038c01b002a0cd43dc833b15ba1e2a015c135186e130400a811900e601bc12b824f0ac207b403887b91db21bc432c82e30f16125c107802a80e3006c0398071187a01d41ae864f108d17b61a9838e892f006c039806f0562219a014c01b0f96417c01440ff89d235f2068c0ff0986057a00dc805092e034400d833d0bda12e486f47658b4212222f6c35706eb1e8c260401b802a20f43c5837517c2046408e801b0e4d00ae41c857f20d1006e00a88430b52172437786f10cb2437c3ee8fb7059207b400d807910560c8c5d5401b89ee16a400a802b003620e429881f50bda1d9479a83591dca0f225f6c0b5031d2f8600a883d06ea210c2d485c90de219643c58f090fb90c1616385b306c6304438387090cb2199c7de8304975716048344b8f86be430c76a4b0986b20a3a56ec1ed19a122561ac8e1890cf081c127407580ea01cc03885eb1c1503464028867075a03445348497837e2252068c78b01a230dc00a901b026a046400a84b91062125c3ee4a6982560d5c89185a105e9219e038806f026a121c3bb40d181a215c481240d18ae203421bac4bf09760402068c0d106ea201403a8073002a1ee4423836310ce448441e486780e601c489941e98d6607a226dc4db1956219c7664695a21e15ea26dc4db0d2a32824c2cadd0b02261251ac57f12f927d64be8581159106ae0d58ada91032204611494782f605e4001488182fe05e466c479f946a1e7c52044d7810a022c67343a789ae0e9a3bfc5ab0efd21e676b848890532eac5f646799b820dec6d4436b8d26190c1dc41a7834e0dac1a186791ed20582348c5a308f711f423d80388cf721e43488cd5083e3752302c6050d2510d621a867a8c8306740cf8d8c81af035c63b428b89ca190414547458122034a380c0870e0117e63a285f911fd1e7e5278507146d1d2674d8bc28dcb13fc27e8b608c8b3b642f3cedf182111ae044808519f911a62228ff9115510de278845b0b1610e4076810288030ccc44041038872040c21b426384c62e3c2c089d484c715fc3cf425d83da3eda060c359018210020f8c2630a764322060c35913ea25341aa88dd11fa0b243a4874d06a2243c00c893504ce24744a885b50a620f4c41486d70cb219bc37282df08ce11a423581f103ee) (ReplayFast.packedGroup 6 0x2e4a633cc8302a236da06bc0d71b551ca62638ca68d8b054c36247058e521c141f583f51d651ca67568c8507de3aaa146c28d18ce05343944c6d903e410c1f58ce31a8a000a602c3f507de39f2394d02b18091b8e37187291aed319e0a981511a5a0fac6974c43988631d41348c66984305346104705990e0f9c64541d383a61c12635c571098101860308093073631a2626cbb50a0e2e9260bcc4d18910a3660b8d83051930667d489dc851b0a3460c4c6985aa35e2629c4f50875313e2c08b52989b38cc1f78e3690eb385c1f78e1a8dcb39c473783eb18d101ae0358c4d18a512f625e88750dca2dc2626cc4d07ce313a035c06b07ea0fbc720406b80d6391a01fc03f007a000a26dcc6b07ce31b20f9c1f309b5360e1fa83eb1b9d35f65d28bb50a0e2f3a6b8c0551dfa04b417d4cb3996635f242ac8551ae2411c63f4d7f839e036c8a24d7d99063aa41f78ea09af32adc17a4d71a06a0f9c63c4d5d92160564599440b881626222c6cbd3042705e4784407983da01e2101c0790782080c109801485270244046858d052535260e089929a8f0e4c30b4b5196a2293a5f6c2b51a8d22860a488a121ee03345f6496d92da15fc53b4d47851e0a5c06390fa82cb051c0b281489a870f0443d42bd8a9e1d1c15e80789a770d543d14c639a7606fc6318b388397039c0e548af88b63bea205c4eb0815135e04384d682970c640a5447188e222ba3a1c4810e85036e14d80da9a8316e488d461787de185a69fc5ad21cd025615280948dbf13ac36f485f81ca217a006c1a30019072e0d181ca9a77242c0e389429a7304744764d2b9d323a841f38ea89a4f19ac87f48778f7e3a42438c35710ed0d36791834c80c3083403082fa893b04dc24e462189e61884084911085130a244384c5f8922399231dc29b0c7501ce7468e891b563a1c68580731d1d1d2662f87489a4b158c52a4d238afa2a5266dcfb71ac2299a3e3cc7702a6358a054c0a907bd12ae25587c68e07336c69d411f823e1c0a684c2bf0f65049e2898bf480e3049c10681ff00e1049e1ab8fd705f6049c16a407186ae01c416a82f499fb15fc3db4cf58afe22ca41ec83d051d04ae2e1812a99df05641a64ceda14e14b2673c3bf05a62ada672d01504a5202627a8fe283e720240f98c9107e63272659d09718fe0fc474e451588da13a426e84e3196614541d24cdd952a16044bc4ccf99b2272a665cdc70639331e668895c961f170c2b4812a86170c2c7934917820e214229bc547161d14d615885ec863b08441008038857b14d429b8ab6804b0c7440d85c3063a0be415e802509de245c661c35b0bad311e1ad87a297cf25745c6c58114312dae299847896a327f41b08a0e8753158474242bd863a170c17c83a9057a2d4487f40258ac239e4012833305a2083c2a682f70a6a2ada5a8c31d0ac239e40128c13212600e42e18c1309820f8c5f484fb0bed0c7e0e08b3a862f06fc48642bd804a158419a82bf091e162c83d90b301e60af416182570a663a147228317063e32cc7ee4913917216044894b0f88fe168a41ecd4f052511de1ae8ee0877b00e45d583bd0a950816102853508ed0ea618e85610751100622f80d2863b2dac41e8323063a2dac587883d0802330c6238cc713a6159c51089a115a22c7e79886fb0d0e1bc433783610f2642fc7e74b158ace288241ecb0f16d613bc18e85c3198e12e46618b1f162a0adc5f3856710792c7e22d803b0bed20f641e8afe962b274c2b3883990722d424e9cb8d13a52c3e18e8b1f0ac615a45bb8b1516ba2c3c5694b1f89722daa4ebc9d70b022e42460c9250b0223024cac9950b022c7a623cc470b4e116c6d385d8998f2d042b38b1296d7331c665856716d6071c6658567198e333a66cc581170d33562c08b7a999f0c745894ccb998e0c745a081c7177d2e362c08b8c999315f45be4cc78ac615a418e8b15038e2db218ec31d122f37fc1b682bf004a15843ebc8670b1502d600f80b4863b417c2e18dff0982158419a87cb057e0db42c5846d0b7e00942b080d301e61fb412b8e81122e0c7401185590fad331623684b699872dd4660c56717991d263a48bae8327064c05a9110997f10fc2094cbd88de13a465dc6990212138a65cc4750a2a41e265bc0cd0a3532d6066851c996711bc2d14cb180a6122255bc12d156d32be28e81b509c531062d384ff0d9930f6230858a97ef0b240f68fba96c715fc4cc4b598a0e1132587cedb0dde3b742d583610bb52ade0928038857b0cd415e838c90c33edc4308fce922f3844740483d86c23b8240ac10706551f764c485a28d2f0b1c7a442b982562de45b98a8b15aa126415c891d0fba2dbc34b86c786ca0ca427f81590d8d1f765bc8b7315aa24743ee869796ce183c34b47dd86ca056425c8e5f16bd0ae624c812b15162b545b98bf714461a5c15c8b7906ca20f4665889504b607b4710463f86a641da24cc12b09322dbc0e38b16893304ac58b8499037e247224cc12b16e615fc19189a4825704ac24c863f0fba3cc437886ef0cde245c55b8365102a348427d8c6102b206a45ab84b903822c3a55bcf310dde3b745688ab7159e15fc4be860f159a0ca45a6c35d21b92ade277857f1e0e25f248bcf310dde23d440a8ab718c2245a55bc1a9097224523eec4990fba2dd2543c57f134d1f762be857f16aa))))) (q (q (q (ReplayFast.packedGroup 6 0x2fe45f28145219511e63cc84788353071c0d446458776355462981110de918de2d585a91745157e17185a3213a089c42145538a62157a038c35709f2396403844818d821b8c76a433d8666042a16ac57d12fd081e166835f1ec506a60df88be82170a8c0d48d3b021506a682f87bf0216018419e81a9040e0b541aa87411dca0ffc0df913887ff06fc4a642d582161d0416a43478afe25da16ac1a900c2081c19e81bf118a15fc4a642078352042c3a082070fa218dc12d82d50f361c840df88fe85ab0b540df88e685ab2f5c89281bf07fd081e08587410352081c16a81bf0afe231a16ac1bf129d081e08587410352081c16a81bf19e90b560df88ec840f19140d4c10b1a7606a482f8061067a12020d4c10b20be06a45a28d3b16c506a682f810b03521f4431b825b0ec906a682f896d20be042c3a0820717ae06a469082d5068e15fc45b4347a0be042c103874117ae34840ac81a905aa055c892825b0cf615fc3d3899085ab055c5948e1d1ab9081e560857f12f5042e030833d20be042c10382b50fa20b5412d83470f56154c0e383aa8aa70eac3aa855321fe22543b345539e621bc43378553015e07042fc434782161f4412d8061067a417c1a387c717922bec5558b3d1daa19d4401c70d18211f1e1a3810b0fa2096c82f87c71dc22bf43908aac8f8f2cfc55f8a750b4e3294892434780c20cf41a3810b0fa2096c82f81c714f62d2c56285b310fe44923d0c70d0bb50d1e08587d120be0d1a3cdcd2315611d9e2be8b228ecb3cc4378866f0aa72784892879a868f096c0e38ee108222b1c53e8d69068d0eae1d585530f41042e085905f0eca1b140e387368ecb26540e38cce8e6f15f42bf89ac8e0b40f459846e384b6055c3d3410ba02e042a33dc57f0afa1b140df88ba85eb0bd449c867a8217417c030833d0e0a1b8c2bf810a8e0b417c6318cfd1dc243fa371cbc11686070c4a644b389662e02362c57d0afe263233dc2f5121d12062408b4289431d244db857d135912663868e72890315fc4cb4411958e0b3453e42f78926034a00dc6e30036053c33d42e7991e05446e042d586aa0a5a160cbad026e2ad2085c8c5037e265a058c6c518423022039ce2907c600dc3b34061a0be018403982c102160dc41aa80b10ca61efc3e340b1821601cc05883c308e20b9c032824501920b5417b42e7a0be01841aa807305821efc1b887c68583083c442859f05ed078e5f08766816301840f1810b0ca60d5405887371eb2442c34a8265041a2f8439240b1841e424c05842a3841e123a0f9c39d05ed078e0308073021615b482f83550f7e442c1b882a30f8e050c066806482e7015411f8c3c821701cc03085d50ec901ce2438072816315b473c87ed1dfa1a52039c06105e204b403984bf0972170405887ed18463bf434a848103c502c603984b900c212fc096812505ce02c477e80c909020b02058c07300c212fc82f82f110f61264173837106aa1efc208407380c20d5c096835505e201cc3f680b1024a175482f8c231dfa031c0b982590d2a1c942c380371c5210f40f9841310ee042a208c5850e0a093c0f2822880e701842b8905f05e20d5c096812505ce0dc41aa84110f56200c31a87c304963bf406480cd05c6182c26084810942168c25380729007417c2b8806108221eac178887b093204b409282e706e205cc17187048823417c03082f110f615841aa83570baa223440187bf0822318a446d05f00c215c4178887b093204b409282e706e205cc171888d0e0b160c38284a10321223682f80610ac20bc443d90610dee1a6c7df84ab0eaa14c42b085852292157a329c0571dde194a3b2c765091207fc10682e890ef42ac37087fa90e333b477e47658eca0bda41cc83906ca0d8c55c483994be0d84537481185d21222401c6350f8610f225ac88d08f6137a137ce5b1c3e09bc68b407180e214e421fc43f190d0eae57e8b3f06be2ab2030c0611f2e01c41d5820710e10eae0118035006e0184534839f873e0eaa1d9c3b3096a0d945308aba8fe32ddc5bc856316e90bee17d8bce870b21541c288388ed7323475a83ef1d791d9e29c90908d2b08a412a45558ed61d9a208c66b0fb50bee2bf89dc85eb07040df8b3c85d316745f2884285a70dc443b42c185c641f20b9c37102e501ce857807280c31e8c82f806101922fe46b8817398a23b3c067851b0aaa32047e187f11d76200a085c371079e1552030c061040e2fb2030c10b041a083c0ff905f18d205cc0308d71048a03cc83380350a7242441d5849907420b047488e8907da3a32160c4ab0eaa1594695406182e6018426041738bae15c4242881080c312ec08581ff041a31a429c80351086083c82f82f3093205cc8488061081a0e8405c82c105ea0b4c2cd90b319890b060ff905f041e12ec24c820d10860ba417d82c101ee160c3d943ab95ba424217dc5390942121c1d58855081a118a179c03509d2104434c42d386e231b42fc870482170bcc17d810b19ce21ea085c2f305f60b4c55b8cbd025a167c2cd85a120be1a54206810b045231ac611410b85e616842cf859b0d2a3c3c17d810b0976126466280cd1a5933160a1851b198934b617982d30b42167c2cd869500c235c42318854997b104465e4ce39fa22eda653cbe5105122a67c68fc11151321e206857a990b147426f4c838b02) (q (ReplayFast.packedGroup 6 0x24ac57085ad058e0d7c36d81791e89086e10d8dde869b042c2be88390cd5094e1298a4885f7253c69f8ab084a7250c7648aa682170bec012856109420bec012810b091e094c03085eb0382230217dc48f04a60bec4a7848f00c229543b2835105620a3c3078b03179a096c5db82c91f1a05641a642fb85f6123c1298925021607045c342fb8bd23f043778edd21fa096c307848f0216094c03087cb066a17ac61c82fb148517ae4a18a491a7e2a9a2f4c10b091e094c2c088c10382272a2dcc0610969157e0308a5884a7094c2b1857d084e00944938d3f1521109e0308a2e84a716e412984270afa24ac69f85551529109e129848f0ec9094e7e086ef1dba16e42bf857d0abe183c030810b06f21f2c19a84271872094c49044278b4e109c8668ada8abf169c2af45b980c2042c3f480611f821bbc2be84b51dba0bc6515860f05e1136e4a78c4b1605042e247810b0cba155425c84db05c614144c290cd1181136e26d810b09721554282857f0abf15f487788ba8aab0cd43e544db82160cd432e87cb096b15fc2be895e89430ac41a88c9718be0a3a085c48f0942315c08544a189663b845a684a08967170c3f88569198112862e182b90ad2159c4e9449d89da12d2179c46f05e511e629c8c86886f16e424e43b588e21c5219ec1230e850cce03086308447018474040e781ce088a18bc379062d0b3e16783b4841b25e446390e712d1042e247810b041a1d9419e86d2841b123c7df85c50de219bc32c86ef00c211e419986d309f6316c106410b891e10dc0308fbf0b8a1bc432c847906661b4c25985070972042a23cc57d03fe15fc4af8d3f117510de24780611f7e1714378866f0dde1d94369846f09f607cc0ab820c867b0cf421b84b309fe272a21bc7370afa13fc4d5433d8afe0cf42594375a216204219ec4ff19b10cce4a78a551d922ac2106c765041a261463088e7219a27b2106c57d0afe083217bcfe705ed0bee7e086f10cde0bec47d8b4d19fd0bee7e086f10cb243440e08af685e330e4514428990de17a489480b701fe0a22171c9650b0228b216dc2db1aa90b3e047809309c10af6259857f20a90ade3cf844c853f14cc7ee857a84ab119c86b40b5816a09520c9c4f306a6064a144c4ef0a5a12e4853427da0ea2144192425f8fda41ea12ac4f30c4230da0dcc1b90ff5094e5478d3f145108ae1d983cf07a612aa107c29f04bd08364b889b51f5a25fa0ffc57d0afe25c20f9c4e709bd042e08589ba83d72144197419b817202dc00f819a83c718347c589c4826b016c144412d8b5a0b347ad412588ce4062085c57f19a901860308d7b021501c66388c0509b501860f1901700c204b409281e303d6042c2df8135056e0b4419980710dda157a030c1eb03c6042c2df82d1066601c482f8dd900c2184c0ff82cf08f209f40f9822b011a2fe43a788250efa1f8a0f5c10b056e078c27a82d10666417c1068125025a19ec1ba82e303fe07aa106c1e302160b4419982b71bb207fc10682e9041e103c26090f92122094c28790d8841f042c1998dd903fe08340f182b700e604d482f82d100e20dd4260845b05e2094c12a813b06e6083c19342a3a18a2de2129c22b046210b2107c2fb064204ec28f820f0afe261c4cb8c19134a0d843b5420f883a2dcc626876a826b083c15e40e38ca6094a030c0611e7217547a88dd9041a07fc2df82d120be04d409f80e31c09078e19e80611af60cf403082b70546078a20ec7cd179d0e7e5608af7038623ea1c2c59d0a720f2424442f1848a05ca124c46d049108d6010822883c701c4131419b819a05b2038c071056e042a020c041033501c6151807081c72fe423d86c080e3078c11a820d03fe07b4085833d20be038c167822b046201c41c282f11bf50e16039842d05a2329c29780250c26162c1d683850f3210fc4548d270de21b542a2841d11390e166288cb90801038e0f18235041a07fc08582d1067a170c82f8e5506ea00b409280e3098210dc216840f04562fd409d825486eb19ec21f40e3846a08c482f810b046a07fc10682e903c60cf472a84f50b86130413280e305a21dc421f82550276147c41640e382b61b0407142558bd6045c41a832483c708d40ff820d02160cf40f182cf0b8609541c282f106e90b3e10681ff05a2417c2df8ca706560c9c29c813f17f224ba0f1c23503fe0834085833d004a0b440f18ca70a720f2416783859e72175440842cf8aaa2ada0f1c1e1045e08c410681ff059e175417888110792442c0f142cf9e72417c17481250cf61c941678c6684ab0f24885839e846b042c168833d1bb23de47eb85d5046a09542df812d024a191441b808d0126032421c8efd0de9095611a810b1ef21754168833d1fae376482f812d024a19ec21f82e303d7089c0f58c230aee16142c1824f0c6a10e211ac10b067a37641688235025a049478e855505c508d6085833d1bb208d43e186f4846b042c19e8dd9024a04b482f867b05c60b447eb8f790baa009411a8227213a166412a86c10dd60c940dc850f0ff508d6085833d1bb20494096905f0cf60b8c7bc85d505a23f5c0128039212232f41cd83a1046a095612a88710eca1b4c3a4857f094108d61c2823b04691d963ed89d684ab093c2c28254846b08d42c5443f85c610fc01c46f58b06161c12c46c1985e3cdc26f467b819e) (ReplayFast.packedGroup 6 0x14c1308c28816b41240a883eb1b5d01fe15f807f0ada02d419a8d150fad02d63fc84c080ff37fc3a28d7b057e03dc05a83350f960db41c785ed0baa034c03f80f30a5a162c853824508de08bc0ad8265111e13220adc3350bda436c0ad810b04c508be23790b10642051403790f905a60dd207bc0b506da0cd415f87cb071e17b412785d50556034c230852d01ee429c14484090e5d02d619a836d016a08ec11787ed01a502d615f83350f960db42f680d308c203dc05a82888ecf00cc00f8216889338cc2248e388e8b35ec2604743804a19aa39bcefd00ca32c238ac94719d2352a329c5bf0ca501c641d8070878b0b643cb40b589de02d21dec56d1cf20f141de46f58ada39e42478b6b1d062f84742469989d6103c34c46ed90a619f42a546eb8a96153403188288db7085c8768dca8da7100421e43bf8b7a0f1c23f83bf0fb91a5e05380f68c07128c301467b811a0074017808f222e085c440465385b23fda30bc03f0c2d1046130847083e3273c0e088c483cf0b5c0f840b5816a0afc1c6882d03ce211c237840f21f232ec40490b101d630520f3cd15133e147c29640b598ae0d4c6fd80b483270b5c1138f0503ce246205ac2410ef20db40c980b4837342c40dc84108c7700647924631934e07d4512405b80b604422bcc15709d620c229fc1f513991046274841083e307f40f844db8fee056c87c8cb5036a1d12266c2a317a110462378c84881b05e47e9439f80be085a196c50709990ca627a847907761034141843a85ef024440642d380660b5c1138e7e8257047c776853d161e04ac0e480610b860d042c182d2825714f458781c900c2170c095834105a504ae0e485c300c20d0408f81770a7a01cc1b8812b05ee3a3474483e707de3a1c63b8487202a092c122823b1ac6342c8578e6d1c5e011431d42f7839233f2169c1c905a5083632c866f04190b4e29e82d2814b3c042bd80a50e890b3e2768dc7059d0bbe1bb8388841b3c2442090e4832711bc17b40b5832602d477141c98eda047a0b8c3511e49047e030811e824b0564267411f873e083409282ef023e0ca40b8832d038608342fc88f111fe16b47ba81c90be21ba4390432d94fa24442088f9482e32ab41d5894915fa05c45d84329865a071c7e086ef1dba08340e085f9120e0ca4471432d841a0eac335417182b21b6a08fc8570b8e1bbc76e86f10cde047c26d832d148e281446f817113e50cb60e1832c89b729041d589eb11ae1f244fe432d8bf2232419488d485df049426d82ef081e11bc44990f9036a147400c8dfa824b0bbc26d820d1bf600647df84390b8e0494177820d1f7e171c3778edd0de219bc6fd8019087214f4095832d0af218c47ba865308ce14fa329c3b315da1f2449b4631953a2acc310c531110515e67d283b30cd50cb67df85c70dde3b74378866f0cb208342bc832d0c4230444a0883315e9188676489068af3188453941258dde3b74378866f1f7e15e408f81250c6230440b88a048c6327cc4ef8b5913cd047e08f8a168c432a94531858d11d115e63778edd148e27a46088a0c88731dc422d84f1081e3c9478a843900ba029c14287a70e4a05ac06944db85de0834250c35b1bf50836106839f8ad214f4095420d80c2128410641259196232446a88db11a60b34092420d873e136c2d6857f0419136e2bf8978873f01841cf84a18ec60bba1cfc57f073e0bbc7e086f10cb2128426d8ec90b4e43344b544db9f821bbc76e895712c630e44b0846f1f821bc433790f902ae3eb44ac44a185de0e7c7e086ef1dba1bc433788bf118622cc45885311b4230e423288bd21f2055c7d688b4884f11bc84287f6873f0bbc178cc930da50bbe03082ef0afa0e7c17782f10b5a1a5c08542f185de15f408581ed152216a41788f98873f042c2b181ed19a22a42178c2c914bd0bbe2be84a10afa0bbc2b1842685df15f417789e50b5a171c2bf895f0dde3b741788a3285df315c25a412d80be3c4c097410b80c204b4085839f004a0bbc2478a55174e16ac26d410b825a00941cf810b091e0bbc2d385c7037e1bbc76e86f10cde236449888fb17a62d6422681570f9e24ea085c02505de042c247890b1652284456082c90b5604747a2412d80c204b42bc45e98de21964337858c825b06fc24782ef11b223b4318832d11f60d7c0a6812c8af3042c24782ef121627840308d3f14210e7e03085e90af2123c17784b90c42194c012839f0bd62c0a1cfc02505de123c0858fc10de21964337858d073d194e01282ef091e230400c86528c4306fc177848f11da3b6437d86870de219bc47688c1003218822bcc2ef0216123c25c85788ca723ec4a783610b4e302c69b85f08c630bbc247891b0ace252a310d13111f517a6030848f02160bbc508890b023a34fc53b80251ff62b021a6c01906b50bbe03082ef0afa0d342f486310c4119167918d348c6b00642eb46318afa2b845ca90cc8c43042c48181c7124517a6085857d0bd20d36177857d069a24ac51984ef004a042c62386310b8e1bc432c86208c6316ac2eb801916fd18868688ae085df15f4177834d004a042c0df8a091572183608e8c0285df15fc1a6802502163f0437d86870de2196448188f711a23f3c6058fb701ca0bba2f5c11d1ff517a65ec8a08894323ac504434d891e2c3c0858061069a15f45198a951646))) (q (q (ReplayFast.packedGroup 6 0x1a0c32c866f1e12303c87243139f9e0a9464d889502ae2b0a187c323060f0c045a381bf12a10c06180881b06022f2c1a88dfb22750c061898951061e276418089d9160a320c18984b9175201841838a56862727647748c82861f07045e243078782254443d813903da2ee47db815908ce195c5ee86b704b62424268430380c2295a180c57f17950b9e2db85af15690b365f98a24846f13642094233872a106c22390410135045e2ce859f022d08b60c8822d21ee44146c08153194108b62e88dd283f3284c0e38a4a810301840fc8a590b86020411682cd142e08cc11b823906820c3c18982e6859b43c469241f980c2170c04081f9004a0d020fcc5a700c202041198237045a08e410c85c70dee1a6c0fc830f06260b346a982e70aa62842166c061059a284a173c3750cf2054464742cd80c228041b082e683f3169c2e386ef0cc608640fc89ef1426434c50041f99aa6169c2e386ef0cc608640fc8a1113da434c4ff41f98432169c2e386f70d36154a040c22d066a02040e4848f060d02061168335067e0c0404041e580424452040c061067e02044b381e5066a031c1bc8233046e08b411c8c4314b627c4181831d03f20b34730431d93e20b3473d430393e2388c166c3651405020619a80c7046608b404041e5866a08a40f2822d110a018419f833513e20d7452b85b704320c1c16683030bea1c342ed8a5a859b01840e489f1059a280a183c33f00c2294c11c8237063a0cd40e4833f046608b4183431d80c20cd40e4831c860f031c10c806106ce215c24789ed21fa259462181510b8a1bbc331830686cf294c2c590fd0aa236ec0278966860f0c1c16689fe8603018418081c921e20c7658a8a508603018452b8a23091e159452942af893606ea143c4c30a2d084640d87f9005a1bd4260402d80c200b425c807e805b0184017801d005a3f9c3ae812f057e401410b8d7b0ee2042c33d874e83a742fc2f8416b86ca31f2088c16b03a62d6c5b08301122a123c0f681111502358432b8edd1f3a10ac56583651f5a17840ab815909f61fec5ab4111850e2c3415f81d316b6365c18082af091e0844088856d1cf2267419a8d7b04ca2d7c012871886030a1c58681d316b60be40d781d316b60a1c58682f905d715ac1a98e2d1a623ba47428e69053d0abe0e9881b16b50a1e5b08acb08560b241b08bfd0bb607b4383870d0cde1a1c0a7907f1f9e245412d82a504d22c244ce41d396c210ac56581d3050e07d45fe4287933a2d745b08acb03a607645af8d7b15020f7460881ed0e0e1c343378687029e44c41ac891483b30d842b1866a83a72b2c164853d16c210ac5ae8b0d03a62d7c15c85630b8e41bc2bf86f103da267419a866f06a20e1c1b390fc83a715fc4ce81af867e1f2a0b5c0611435053e33086750b1904d65128fb715ad049e32c86b905be3edc2c98acf159a132c56b40938b8e3f04049411391ba255447e8c0d121d04365bc8b1706c22b52049c5a916ed00fe5ff8413007e162c15f8d53021a018c1e68bff0126332c15a810d09aa0184661410d8a6615345ff809321aa175408684df08fa0c72086c2bf09b2134c6a985d70ae60a1c049854b0736018409a835b063a048c0c74063807e024c2c585730a9615347ee8063021a139c26c852c821b049c0f9820108f500fe0498e851aa60c047ee839b007e11843fd8be302d60c7201fce851aa6018c1cd8fdd0a66024c01f81d904520efc086403f8a663a146a98fdd08de0c043fd811300c60e6c049803f0b7a043651a84c0807f3a142998d531fba11bc18087fb0226118c07a80f3007e17042e787b2807f354c10085331d0a354c7ee846f06021fec08985bb05f20e6c1f1815708c603d407980ef01aa13a40f68be102120434154803f00c21ffc3d983410bbe02c40a781d3035e3e7c1578b9714ae27c46448e72855f3b842b3855e835f06bc7708567160d074e5f38f9f13e9053e1bc8061053a0abc32681d3029e1cac5f38cd10b0225ba0e9c1af172e0d94549858112ed06be56f8a6b11fa261c30d8a02829f19dc0d7856708461a740e98503029e2be20e9c37912a60da469f855e829f140c1b28aa8807f095c6a98e4d1cd2175c175834106f2053c2ef80b1053a0abc32885fd074e00fc0e98c64807f00fc03e83f111210e9e62a81531aad074e5f581d3180d053e6b98c8d029e36fa089c5a31e0a044c5f043019d0a354c0318fdd01260e6c29985ed10ce147451a803105f210c426c83af074e13ec2539095090e168c2ba82c50452227c0f6844b0bae0d6c1bc874919c21c0c18085f70d9a293c6688aac86032e5c180852515f60d9455543018d961b2432c8edd05be176418089f08e93451c8a086cd9f7e1b32395cb5514fe0d9456445ed9d0a3f7428990b2863f0a6c3954317921a0c5c18f440988121d245d3451f8afa2d521a3c1db00c2085a156c51f0bda103c1a38aaf055a0994019869988de1a621a3c3470a3f17b4477851f155605c40e18a7a8bdb05dc3b585ed12ed1dae0608f248a3f103c22d843912ee3c5c28f472f8e1a1cca2f6c57f05f22aba1d1c3a307c1147e2bf8aae899316fc28f44098e92338a1c7c565009d0dd633c837b02a231d2190cbd5038206fc58842d39a1e2f7c1f58d0c8513309c6fa83ef1be108be6878bdf07de344a0adc261025e262440a40f79e1a) (ReplayFast.packedGroup 6 0x3446f0406f81e238ac03680050016167c2cd80cd1c5e0e341bd8905005209f46cc813711c501b60738177008a38c407a8e3701aa03c40758e2b19e6037406186070caa0abc717837b2015011607e80f51c6e03540748c4901e203ac7158cf30c4e38cc0368441033a02742438d51008a030c04c860100de06ec717409d81d231240758cf3033a03c4005800501fa067c0a5809c833f38ac717838d1fe5067600280cd02ee05be0bd83a51bc104260d0819f1c5e052c6cc40e980ee039e00580050b3e166c06680290fe5030e002859b0b42099c13580e6801703a400584a51c65002e0618e3101d633cc02480f51c6e107c24584e50d261a7c7c8800a81d3122c0618e3101ea38dc62484a51c66010c6a340e7a21e3892061c4a9013b36640a68386802303d42108e36801703ac67981d51aa20354066809b01ce05dc0bd84c302de3782002c00b002238cc0618cf301d20274718806d01ea38dc220841f021238bc07e80d5000a156485385210916114c77c84e4821303c4715808501fa03d471b80d5053a068479f400581ea38dc20f839301fa130c0848de109b238d4234848b0009042607a8e37083e03f406a817b0c95027607480f11c56030c679808501ea38dc0088e33088201b400580d5013a105420c8e3507363f7411b84c31bc2121c0ce8d5110c63db41ba8610813b03a40788e2b018633cc07a8e37002238cc22080fd01aa04247008455013904260618cf3002238cc00580fd035a001607a8e37088203f406a80cd196a429c29084c308a61aa47b4869f1f22039c22281d5000a38d46a884d90212245c6f0864102bd06b625384a9093e0cac2d1854709760ae2074c0690015039e06a80cd03aa026c22282248187002c075806880df0d741bd885f071a201a034c39518910046323800b81ea38dc71c85231c72002c719801119e6021403680f51c6e03f407380f51c6e110c07e8069189203c471582991c4a06b435586a91f021a7c2bb8e35072e10644558447080a12546f084c302ea3662034c0f51c6e110c07e80d500d21aac210845280d301dc07a8e37019a3e043f981531aa201bc24584e50083121c7184011801638cc71c80111c6a03ac62480f51c6e38e407e8069008238c2034c44300862132020ce35011603b4715806d01ea38dc07e80411c4a0a64073404180ba03b407580f51c6e01a402082831cce0d1a020cc4900823802034c5ff0d1a01a2008c0f51c6e110c07e80d500221162034c0fd01ea38dc2218068802303ac03680f51c6e110c07e80d50d561a9c7c0837d001a1c0400887f31bc20f5c24590b0801738e400580c31c6a03a4679837d81da0df2074ce390016030c71a80e9189203c41bece2b06eb0a641b4c5771c4903a607a8e37088603f40d686ab0bfa228a061c0f51c6e110c06680e90d561aa42fe869f1f22030c71580ed01e233cc20c81d51aa21fcc256806e818703d471b829d1c5e030c679836907aa037426184c702ee20d46f040c381d6312407a8e371de6030c71840e981fa03d471b80d508a6106467980ed01d238aa005c0f51c6e38e4221800b19e603ac0d68c4900ce03d471b844301aa1a9c38087f30ebe37820d6c0fd01ea38dc034c0d508b1002e07a8e371c72110c07e80d5010a002c6cc8069035a1a7430a86a70cfe114c20a841f083238c471a8f0f09861434245867c8017021407a8e371c72110c1ba848b06fa1a24006800b02ba38d420c840686fb03f407a8e3701aa1a9c229841f0cfa38c21bace390346021407a8e37088603f406a837d0d3a192435384c308a6105420c837486fb03f4256882e844b35440848e3481fb03d471b80fd044a38ec1f9836886eb3c3c71a422581fa03d471b8ef31c620dd471480f101d638d420b8e2b19e60ebc3008689044903f607a8e37182e38cc1f383ed1c6238ec0788e2b00da03d471b844101d633cc04280fd0c02217c71786090d1a1a247d1805701aa0efc2158e3906fa38d422284c30ab2148477f437d81e238ac2bb8e25079a0df2215c0f11c5603ac679805701ea38dc07e86011f460efc304868d088203542918456879b3e8c45343bf81ea38dc20a84191c6a0e6c2bb83c91c4a15244538e0081fb015c1d784191c6a0e6c07e8386875f02741bec2451c0103f61be80fd0a923802084c17702f63784084876881eb03cc07a858304ad0e9e243885a872b1fcc0a984a9122e35421c3c4871aa10df61e48487082a07546a84375989238dc60b83f506d33bcc718436798921fcc0a9860b1aa10c4e0f6848e861f065c12d8c2a82d305a423e90f8860f07b4878430393121bfa180c56d1d09097612e8b04851f207408c8f090cae19647ce8683105633fa12ecbd104ba0c0a136c4ff02b21a8a12ec301168e0a3c1368fb7181a1964341825d06ce2f12136c2dd060e0c3c832826c861f0c045a38361062633fc337868304ba0c3c5e2431383da0a3c152825b04d227645848306851f0c045a3836106fa218434181ed0cde33fc12d827113b20a3c5c9857d179641ac183428f852a0c1a12ec301168e3f3c0e1895104ba303413b89d906b20c4c5c9857d04db0be45e5425d86022d1c7e782a505ba096c13689d906b20c4c147825d17260c045a3836114ae195c32c8f9d0d0633fc7e7825b04da15f44ec906b17950d9e136830f13b10c761b080af0626)) (q (ReplayFast.packedGroup 6 0x37c0f688950105037e2bf898318e6046408e881d11f1037657b80dd0afe260a06ecaf700da2bec2aa80dc80db2bdc0d58d7b00d902d605a80df15ed02d625d80b481bf01b410f40dd8256087a036c0dd00c227f42b880df067e335c2dd806c81bf2afc03089fd14ca2bf406f898303ea0f7206fceed010503760958afa80db037c03640c5826e08b40c88ea0816b2b945678d7b14ca2be41e9806113fa02d432b8d051a6102d603089fd15ca299433186b1086e0d74036833f075501b65728a65026e01b44108dab075602d447c811d07120e3406e8351085e3c7c06240b580da299457281371042039a036cae514ca04dc16e8acf00da23e4764811d0cbe03742f990f7090e09840aa83e1016901b657e8ae509ee03a457785071d1e36d41d5835300d903a60dc80e79b5609041d540dfa0e22994572813706ba43d437386650cb23b2447c81631b6a2bf41b8850706a62bbc237816705dd03765328ae5026e34a441090ab1ada1fec57e850715dd0366575813714d5034603f8b42819315ac74240c38a663d02051ceef00aa154204fd03b03ad02760a980be813701845114099a15a1532040c5af0b6a2eb203ec22f051205f4387406380c613c42eb882d00fa018415a856d057e00c417c835a80fb018c22d8d9680c715b403e858b0a56354c2eb8e4500fa1d742c5846101a614cc2a580631fba211c0d9845080fb15b4040807d00c613bc1c040818ada01f42998d530a96018c27787a305560a7c23786c080fb14cc2c28d531cd615ea03bc92b11a223dc605890280df033405186d280db43dc0b24069855a2a8a033c2bf0859017e1b0866a809b11746e44047a19602041974045926a0f4c48e40438a0e2cca020c4f906b202bc1878294806f00dc0118216807b0d843a1402b86c63e9a014c4f109e6042a008c5a905cd003606781b5022e00e2005ccaf0a2d00162618214800300040028c49001636640a686d11aa1002e0028c490016003471d80111c6e00040328e312162122c3af8245049638cc80a8e011c5633cc13a828a8023003471d800b011e00146248001048a1f0c80a824b1c0235446798e2b02fe1bf468f8e2e801b002c0d8808f000a31240008561001a38dc5859062801b42c424580010ebe01943888e331c6238e41f484e51f021aac367400b800a3124000800b22063f6c71c8d5100020194718804d1bc205e402a90151c0233cc0c780d9046638d40068e3b049638ac37e8e2f036e050c0a285730c0500367008fdb1c62150c006815d1c660fa443d891a801b013424584ad1c6611241c983e906d6357a005c00518920004368400580ee1fcc683800500ee01a471c81531aa21fcc08380df1c6600a46f080410016121c3fd8e3110b6010c1c98061025e098402c8cf302f608cc3258e35082a104a005c1b7019e041c03b84871c62216c022814705fa420c19381670b4a38cc1c9804302ee06dc7178de1089238e40d180df00ce12140058cf3032a0044119864b06b2003471a8415197d002e0bb81b71c5e38cc0d180df00ce01dc01e848d001a002c1c98043036e38bc04381a301be019c01583d9008e17ec03e404783b638040e68393010e190c2f283b9020a15042a1863880571a4c7c086431f0600ac14e84151d1638aa01ece330086037c01e404580ee216c71884491c66041c24584a3095e004467980590675010603b8069089238cc0a98d510fe6041c06f81450916121c718885b008600f63128d5e805301dc0348449000a38e40a98d510fe6041c06f81b11f1e33cc43590b10946122c85581b11c66041c03b803d005238d40208487008a38c4455841b2061010624585bf011e38cc0208f0500be08141ce82231c62216c13386051abd01067eb816c805306c40008be2800b01dc0348e3902a635443f980df00020014679803d00820bf418c82d1090e38c402280471c6611240148de102ea143c0d890b117c641ca014c03d1c72068c06f817b046638d47178e3900ce00a42bb800d9c4a0a840064047895a42c46f0817b0466057471a4045890e38c401e807710b612b40ae83e1216238d41308de102ee08ca020c00519e601dc03481531aa21fcc08390f71f0a122c7198449074e00a6020801187260dbc1eb40058b3e01dc0348e390346054c6a887f3020e037c033800100b2001400890f71f0a063405983e50a9e121c25d885b057100460d88de1010e06dc7178059011a38e40d1810705fa0b5c1688989028204bc1c88177093a121c0058e2505420d0c0068ae3098e38d41d08e330892216c2f7400d8686021c7e28343010e05840d38f6d0a11002e6188264800b0164046859f0b3601a43f9810706ce00a418c82d705a20c0c24584ad1c5e04bc1c88e330892121c19e885b07ae3e0442e83688003032406680050b36000467980eb1892002c0bb815306ce3544168805902b5002e0008cf301da38ac0058e3901ea38dc291844301fa0034345862e801b0004679804501da38ac075800b1c7203d471b8005019a072c1bd8e2f06320d9a000c00b1c7203d471b8523088603f406a80850022114c35486a70d5a3e44316819d0396026c0008047007a00347008c49047e38ac153809e808b03ac3f9400b81ce01b400280cd01d633cc0b780451c6203d471b80eb19e601b4002800b02120374300861f00de052c3e090a71b32) (ReplayFast.packedGroup 6 0x1a843fe40958f7a070438d407f8afa15fc0e4812b00fe26c44d6407f8b86072429e807d80ba1302037c57d1635015e09b8206805f0f8c146401d857e0074016802f0a323b2c1c6852d1ea6211a017c01d0b0600b415f858b1a1205cc2308efd046a094200ec2bf020a05bc1088179003a1f2c2c584c1022616fc236825903261b6a00ec12f0ea204140b7821102f23c1c039806f00ae023c017801d011a149c10b807c80af0afc0b7875102f20414783807300fe34542df821108da064c03780d300ae0e0c0be843e80af0924783846d092e1b6c24485d7019a09943e9809500ae01f62c1864f00fa03b446288dd03ea253204ac7130e4901be082821102f23c1c03982bf03ca02a41cf807f0b7e11b4243806f092e1c9c1328095047603da04ac2d30dca02540f8406f81ce01bc32786d10b062152097c75102de08440bc8f0700e60afc0bf81e501520e7c03f810b090e039c0378f43087a3454200406f815201bc65b8be9025d05fe08284c10ea205bc10881791e0e16fc23681930db6042c1c1817d087e160c30c417d827e194c11d8c1482f30afc765416f857e3b2c082875102de15b415f81791e0e30b40be8489071a30540db876f0286093c01990ec82fb15b415f81e5073e450a0bccecb02ea30b439b41759ea60e320b7c105057e162c684811381e63bbc3e1863d20f5041615f8d7b1e6615c42cc858b1a121f0c7658eef091102a600e87e0814305bc015407781fa288a02ec013000e12e402cc2f5023e318a00dc57d1769004e27b8634800f018408282d9000e004c61f812e8027001c02c80a8800f001c009801a800f006c10481050b3e006c011846d0706001c0a084bb00ee12e400c810b02260284248805d0c9e09fc231885506120e2c17a4141882615ea089c01b015300641ef4007820a006c03b801d05b20b5c2cf85bf0032145465c80ff1c22001c15d829680ef0064054401b987e041416b82d90032006c7ef8039097611c425c810b0aaa0bd200dc1050b3e2f94082859f05ae0b640be81130972018401c832900360bcc0ba84bb114a129416b82d900720e440f682c50032122c2aa851b019a42cc77e8d4f028201dc12d82b5107905d624186348283410c38a8617103d044e00c846d09ee448c08981968037041416c82d70b3e0064236801b09ee448c0cc811395ba0a0c2bd401b80320bb4082801b06360c3400084bb06320b5c16c8039065205f4162806100320e2445281ed05fa099c0f180770eb60a0c6ac81791bcd01de08980250b9601dc378857d0cb20b7c46c401b8036041416b82d9007212e42cf85bf003211b425b84bb07320e84069857b04f605040ba8561004a3a1412e864f0aca0e2c631417582ea160c07980b082eb162c118817482830c241618372803705f43fd810505ae0b6401c832903da12e42cf82c500c211b4066814120f23bf46a784bb07320e842bd827b0af6096c859858b0ac205fc00d8b89038224a20bfc5cb0de205fc337865905be237c5028cef148d05fe3a1835d037905f608282d905ae16fc236808f007205f40da9079073206320bec10505ae0b642cf801902da3b8c27b82cf09b215ec1418198820b05fc0be8f1d00c216fc00c863509ee13a408283c5041214e4299853b052600e20bfc17d0b7e00642368fdf02fe0cec1e282ed08da063607f9123020905fe25d855502fa12e4236838302fe448c08582f481c3038414d8f0b063d05fe00c805d183505f600c902c82f7018451d417584860c920b7cf0900d9059e030802a82cb06a46a488b682c715c466941619f6e01b20adc21321c905560308340829700942e541458b5a196c3798d61060e171a093c571056a10b208bcfcf0db2302a08ac5cf0dda32ca040c5a90101020e3a38082821314cc1c241058236045207ec0f101be018c2b68d7b05f2354c10881ed04163a0c20180f5004a024c3788659024e3edc20789f481eb2dbc48e81c3162d03c606f856d01e223940318a851aa63a141058e8312de160453f842503863d3453640f18ada2a3417c8d531b620bac0f68a6d151216bc5fe8a5c81bf037c56840e988660a5a06fc0e901be1ee407a80df01e22c4c1a982bf21e503c606f80f116ea1d5c25d81110a0e31bc5b240f196ea0bf407a87070e1a1964337868719b63b547e781ed171e03c207ac0df123612fc62240df96ea2dcc15c80251806037c08e891a81bf0ae407a80df162503d65ba8b730b4e0ae401285c70df61a1c378866f20de07b41b08c0b1f9e074c078c25b054a2c244d040e980c22882015c0e5149a00ac074881b149215540e440e5805606bc07440c582b201b2015ca4b018a00ac0128d7b149900ae5278a0f00da27ac60887090cce1c1c3378ed50b6e03a4133802b21a6039410d40c5941e293c0628a4d183e1bbc76e80f1182227aa078c0c5149a293c5a88742818b35ec2b884bb143e28dc1e980c513d503b643a8c3a814703cc05140e992c603b4074830081db15fc52440e992c60f0407440eb8b860be2074c5811455039e23780ff0f1e1b7c0c190f881bf0cd43a840dd82ae1fd205ad0b501fd020e27a820280db020c57d806d159e01844fe80b514ca16b457c85670b8a1bc432c8d05091d02d604184c100da123c10586f4810735ec05a406d959e2bdc03089fd00da2bec2b480dd157e15fc4c181ab056a)))) (q (q (q (ReplayFast.packedGroup 6 0x2bd204ac311010e025417c8bb6812b15fc19189c8810f022c0438b3681170184044c33f0039021e25f8083838e2ec2020c57d17090086251901080330464020400f85f2237a004c01900421bc40a58083100202dc0448009010e3b54338865b00321a0401086f10b5a199486980bb001e02f40458d351aea3d5a045c089003200240438ed50ce2051444d408780421bc400c85cb00c21e04044808717ba07b487880950f8a15f43dd408380321a94010c0210cde0b7435080830ec215fc05480f6810702bc16e866f010607b40458d4301ed022e057866f0d42006409580070fce1f7c31084228107105433786a100320b7435c86590daa021c04582e505be358408c85910b261ec4041802501ee15141d680e709a21faa057c66f0d420b743f285810ec215f440d80f6812b006409587c4804301843378009010e02243c1883f0f59002600480610042021619a801c8013008404280950012418400c40958b2a206c2b690f10752075c7798dbb0202108a042c0190042072400480df0f8a16b40428567084502162e38018801300843788095010a0184337860f01ee19bc00c800903910216378866f0d72018407681ed0cb2021c045810301ee02bc3d180850fd62004267806c820700640e487c51ac21e72076c66f003203dc07681c881ef1c2c3ce40ed80321db40578dfb021502be3378351001315fc00440958de21ae4043808b012a018c03680af06a2200426790d50fd502be03087830153123c3b086b90cb2021c04581ed05be16042c987e509a23a0c20787ea812b018403180858de219bc350802b0d72021c04587ad099e02543ca408381061f92004c53d010e021404487610d421d641a783310cba00241a38cf91bce3e3c0c18f54804300840308313103200642118645015d008605486f100c21e1c00c8cd1004102a63378061015d00862e580250f690066076802100c21e1c00c80a901ee18a432d8ec91af61ed207bc0ed004201843c3808500320474043818081db06fc00c40e58cda3f3a028c57f01bd006602880190e3a35ec054401980a2018438d80190e2e021c04480e504ee2f7438f40e580a2006438b80610e360b1c0548085011208840f681f51a621cfa05cc4fd1da2119c2da83d31e8d006605480510116006403080b9097603b439a873b0e361cc40728ed081db008405c81bf0382205a072c6bf0cea1a8438f40b9897e02a2057c7870d421f6200cc05100321d4c00c80a9015e12fc44540af8032070c05740b780c21eb2057c021104d006605b90d500a2006405c81c30e3e02bc39886750e5d02e6028802103821c8a05bc0a9004202dc25f8816816f01440df873b00c610e439f857d0e5902be0288021010e022438f883f0e4502a6010882300a206fc3a6405180a202a405c877a815301440108823011602143fe80b70ce61ad40768873115a0d84054884f015e103c68c8c2f09ad02a602880a90afa0392076c0a900a2021c04584b91b862192054c051110e01843d480ed10e602a4043808b099e22b2076c4ed00a205dc076877b0182175a05cc0f700a21ff40438089017103b60288087011201843d487fd01732f740f681f5091e225a028c021097e03b40288339010e022c0428d11017237ca076c051010e022c042837101da041440087b106c6040a082c05101da0dc4043808b010a04143ea835f0205041602880ed06e2021c045808506c2040e6fc80b91a3103b6043808b0fb2209c40b87b506ca3eb433986750d6a1c342678f2f135e204c27d9073101d0146043805109f603b46bd81030fb21ed47d68fcd1335040e02884fb01da040c0e3806c8207021c0448103069503b644581c7104d0146044857701da014404280b91a0103b62118051017201442bb81050226021404480ed19f60dc40d983b719f20dfc7148e0a81db04e4076812e82730d8c1b287d8825f1ed41b087b081db021404480ec822702e44008827010a02246178cfb06be03b43ea41058aee0144042808902ba041409788690172044c235412f810e022428085af0fce42044074113892a42c466640518aee021c0448ded111230fc0438089020a148c6f584291b0a014469e8153184904160438089102e222c0369081020716bc21140ed867233e205cc1870312175a010c021097e02e43bd80210afe039603188968173315c01040b78d4203da010c0b7004202e40e0876d0e9902a635f8675015102e603080b901ca022c0768ed109761db40e0873081db1aec35f86b30cea1a8421180ed09761f9a076c46709fa3cec3ef40e5810e12ec3c8878d08ce13f47e986bb0d663cec21140b983821db439a40b78042221c43684bb10b2119c043808b00c2134407286bf0cea1a84036402181da1ef40d78021066e00c405c833f016e108c03981050203040c080410583ae0afc12f4103884602140448105020615dc67841058846040404280890aee340a081c5570aee11aa080c08b010a346c67b40b9881e224a010c1af0f7a17442e6802109d6103c2c18103019a40bc08040218f7a021c0428021016e337c7da8585071902de43c8175016d00863de8087010a02240108cf90336379a010c7bd03c200841b69083221d00860438085221e099423e802102da02e466f40ed81da1ef43a640f780c21ea2076c60f0ef605dc2c0857f109e225c1e081388153) (ReplayFast.packedGroup 6 0x1bec34386f10cde3f3c36c907e804f009c014408781322a82013c0df010e02f401381bf1669009e06f80e3037e009c05e80631665038e17f80df01c6047405e85691f2606fc55e40e381be018405e81bf1419037e04380df125a24fc49e80e30c4224ea071c063004d037e25c8026810f12fc013c0df004e02f404340df817a021c48340bd817a031e0308084817b031c05e80df023e0104550893b0b4e439a06fc0c701162ed406f808b06a237ec46640df8116416a063c0c70186022c40d84b0818f02f4061810b03da206c6688972817b01840458a45023e290c030881b12c2030c2c08a28816f02645cd409b81360bf408f806114220b1c7ca890a8137018404d86f11db1026e04d82fd023e29544a786590cde1d540ad8b0281370d8c33582fd0b86158406382a5013602dc10c80bd07b9026e17e811f0136018452840c7a0ba356c342409b80f2026a05ec1ed066502de1b18fe90bea3ec204dc3630cd501e62b3802880a30a6c470402d87ce00a601484bf00a200b203bc3630cca1b9a016c029005a2db45448b77097604444248ad280a335ec014402d80a201e458c802d00ee0d640df891e80ef014403b80e701bd01e6028807701be00b43b1851e80ef00b46d8802880a301440f680290132037c0168061035e15c46bd803100ee0f3c73987070cde01e477681270136233c01589e313ee1b1c2408a1c813719bc1ee8a8514ba239413682c9217615e454140798afa01e450c407780a207b4014802d035e35ec5368061140e0f3c8098e7280a300a404c80df005a01440d780771009014602880290132037c0168d7b0afa01dc03cc07914fd01de0148d7b056a15c403b85d501360a44063857701c610ea04dcd7b056a058c2b88285085215ec29d822919c901de15a816301d2175a028c05106f200a404c80df005a01846bd802b13c60b344fb8e730e0e15f43378a191dda120446786c714390146014809901be00b403081270e7900b6014809901be2a1c06f8077005a00a40288d7b12de01e61b18e730e0e1c2432c8667061501de030878a805b00b40458028805b262c0288099005301e415c807901be01dc028809b005a02f401480b700ee052c37d806101ea03dc0158b11029e01b207bc077004a001c7b2811081eb240401e88f4817b01e403b809b123e037c0168b190052070c5b8402d80f2037c05e8351005a039e2be8dfb16a900b605e835100f2037c016857d01ce37ec5a740e780ee02f40738111169a4132073c007017b01dc03c805101360094030895d134e22e43068690813701dc03c805101361db405780df00ee269c4d180f70d21026e01480de80f301dc29e806100f20bf404d82f901fa099c0a586f10d72233c2c08a19091e018c0158a251d0627dc201840f024a287204dc07700f2052c3788659004a018440d848f03da02f203cc07900c214f4073831300ee206c663407980ee018417c82670a7a039c2d685330ada3d7c5c682c71dea244a03bcad500f201dc4d2881b00ee2694057812f16a6026c0868b1716f201845118077134a2b54147825d123a053c24c409b80ee315c4d2407780a2026c17e80610a7a01da04dcad500f301e45b38a8b0572018c5b78b7905f21b1c48e4079813603d44d28c4f02722a2c09a81450cae3c9c6b0811900f1051656a813915163e745bc91250dc63eb209cc1350a7a0b7417e8076826b1c9c07ac81b01be44f40b88b1708722b542758b7900c203d4511813386b20c72097c57d01bd045603082e282271c845c7820f21a504165338ec911f5040e030801c813f0ea42e24099813215ac01840998976027c15f80611b6215ac04c8d31047a174c1a281031e4a0ef46e3835a8207027c6988d7b057e040a064c55b193d02662b5809f1a6208f42e98587047e064404c80631d3e045425e4099813e026411e8d308133027c2b585d30b2e373411f8ceb01320f2c6bd82bf1b62018c2438f5f182a052445090b319660c8204fc56b0b16028c6bd856b013e0cfc0828113020a15ac2c584250191044e2b5806320f6419c01f41059b623a0c247409f84ae027c12c41039b6215ac078c371007e3a0a076c1610055039e07889e2817702ec0738ba28177332405d8b2b01da3bb40df893281db26f407680e781762cac03181c7173d02ee07389bd017603b62bf8ba2817702ec800856f0b2e03b47af8b7c81db039c2c089bc81cf06bc05dc17b04ba02ec5d181c90afe26f419a85050a6a2ba48668932817709740308a3b01762a6c0a586f10cb2123c0f68fb715d102ee1898cd0812706945e1407580ea1dd2004c009026501d600485e4805302ec073802500c200a43188c3f15ae17ac48f40298f46039c05d81f5004a024c3778edd005a03b401485a700ea042c080cdfd105901d67758075134603de0ec898a817715fc05d87a281db07b4073c7a30afe009405d809301ce1bc205dc06112ba0d6462b80ba81cf196482c8fb700ea2fc205ec95d026a41bc4be40bb919e06fc50340b7898a262a057c007098102a6423882c8087010c5a24095838e270a043c1c1037e2cc2041c06120a501065b48061148e021c5de8041128204740548087177a159c5dd404181062cdc04a81ed091e2edc2bf89c9056222540204095810e2ef40308a4719a22a9401285cb0de219647db8af48107025404140a99ff6)) (q (ReplayFast.packedGroup 6 0x102c23d90f909ba136c2878f370b2e011a049c03b0256001c03c80610256052c37786b11dba00a40498a590c4228fa049c01b012a024c500908713f5025650990870061024e22684fb105a1e7a047c14b0dde3b7401d853d011e024414987710f5e1e143c487a7069a0ada03fceed007501e6063812a807703a401d406f89ba006a02fc7fb0035016e2d582548077018401d857d0942016a01dc03b0afe0b5401d86c500fe052c03780950b7100ee02f857f133214f401d805f038e024a02fc03b0afe017c03681c712f5017e030857f00fe009403c805f12b501e601d857f00fe052c3778edd004a01bc32c82c91f6e02f44c9842700f100ee03f814b0dde3b7401d80970b4e040204bc57f0052276c25c8621138100ee03f814b00de00ec2bf86c505aa025632c853d05923edc05e876480ff14f4013406f8a7a1bc40a58026807715f42bf803b0e82257a01dc57f0256052c3778edd09e6116c83b835712b2256c4b4803b0899016e08f810b03da052c37886590afe438425a40578dde3b747d2404b8036423427f89b88083010402580950082025c02b40419782016c020404b80ae012c1bc8bcf16021074164806f174a35f42d888450bba0a94383870d0cb219bc0a78fb720fe25340f6825b04d22c244ea406f897226ca02dc07f1781012e1ff804b08ea018452987bd00b6098c5e790f9160210740ab806e80b71ef45a183231365012e5e78ba5160216c43de8b4300c2294c1b082c900961774383866f00b60d22025c06114a60b243de8b4306c213b40bb84c309f6142c04d86590cde0b8416f907f069203ec02581d102ae057c27086230c6607ec133840f04c5026e3de8b4306c216c438385da812f253404d8b01003613bc08e8f0902b2195c32f81bf1f3a18ac5a18d1d012e060204dc94d023a0b7444c8bcf16023c2432b8c61155e06fc25c80d0812f3c1c13989d4812b18fc5a1406f968601bc1478f9f04ee275203fc4f7038e3c645a1406f81ca2f4a02dcb010cb23c247db84ed0232055c18a89d50cde0b24138907f179d015e0308a52808713c47834031965e010c6bd8a7100c2282c2b8805700b62ca42bf898f024e3bb405d8b2700622414298806f0cae3b22037c5b31dba36842ec84650fee3eaa02bc05700b70264021c043165900667db8f0903da006202bc06f1651010e02180571651010e075804280af170c2bf898f165a30fc021c905000601840128a0b023a3fec55d40418382253201fcdbf02a23232007ca3d023a24d2001c0271036009c2b680030a66123c7af80f08007009c061802700c6170c17c85952166123c0f68061000600fc02081c1001d00fe2ca844b0ada11dc2fb8c411f6600fc27d801b0baa04c2020ccd119b9000e24781ed0b2a016c1bc80630056451c0208aad1716274408e85ad1ac2025c33080030df6121c04f40418f2601b2013c041004e01fc08f84b9064604ac2bf857d03fe25fc02b89a8804f009c020807f023e0c8c09586c48083009c0208a770b5a010c59c85c90dde3b7404a801b18722d1204aca77158231845a24043804e010453b87551582010c25c8b2880872d1476d8f4f0dde318402140899ba2088a020c0610082022452a85ad012a33440f786f10dde1bec025866f0cc61a1c0898b0281130224020c06100822ac44ba89ed163e299a020c02700c2010404d88ed13da2ac453385e91e6101060138013012a1bbc76e804115622a6405b8323154d02de3aa8fb88083010425980898bce0252020c0130efe0d6427b80610b8e1bc4020866b14aa083458140418eaa009e05b80270082072431f82fa808302dc044801b039201040138f310de21bbc32c866f0d6203146b084b910fa26ec06f8ae6818b19640e480e3194502de0e48027016e0314071c76d1a7103160e480270082022400d80950dde3b7437880c518721db417d40c58cb235843378bc31396037c03640b78392025437886591e1207bc0e48a668113072401380950de219640448f0903de299a044c1c9012a022437840959e621e92044c027039219643de82fb01121bbc7984089820a34e463082fa810f10340624041810e072462b802720be0bec79880410de219641294041838a0102043cc570b86004c2604027a0be07244f6802914aa29442b3802680f330e400d40418c1e006a013cfeb13fd006e02080270976006a013c079004e021c5398b2500c22834163801b097e01e4013808714e62cc40b58abc810f417c044801a810721540144027804e021c00d80610132290a013c027012a3bb40438082812b021c2bf806112c1021e04a857f01c6010400d8087058e0d8c63e84bb016d021e03c808681c7039c00d84bf01c6006a043c0870035039e2bf8095804e025400981c701ce01041bc8b9900f22a7c38282c70dce17d44014095812a039e25f801a81c702645d740799af6006e020801b004e038c17c80f71f8201e45d940e381c6006c095853d004e01fc19182bc81c7006c07180e701fa264401e898081fb006c0a5802705f215fc07bc6f10cb2038c599806115e2290c07acfb7059202f2073cc3f004d038e0138c3f01ce038c15e40e9818e0722073c2f9004d037e13891248037037c5c1801b103612c406fc02701be0be45da40e39dd2009a06fc02709f23c645798041166a0d84013857f138e0a3c0308a44817b) (ReplayFast.packedGroup 6 0x103c00d40918a26006a03cc51100350156274801a809f13e4099404b81320be200fc04b003a007c2c080910afe030c001404b809606fc03c404b802a012c03c8015009e000c2bf801f0646071c015404f85f20052025c01d06a6007c2c08ee70121005e2c38eef091635ec2b8809901e61b4425f802903223bf4293901500aa03fc00d80bd0b32407c83d8c53080615dc069809f002e012c02780b904de1fbc1f48e5c81730eac05c84aa8097145c02587b71d5e3ad41f48ec0817b0e0c83d40b38afa023204fcc63062e0e3c0b2404785920b1c023408580c60292017c09f0f45008e2278028803b417c04283510f46437461f802906a23e1c00e8c97202a02f42eb8dfb1ea6347c21a80b30bc6008c01740bd803a325c1a880ef1bf6118a00ed0dd20be00741a8824307b637ec8598376803319643378018808315fc001c0030081003e001800e80d3000c03440b78006036205ac00305e901160018044815f000c12e40ad80061332055c00303e102a600182a2814f000c16040a58006098a04fc0030181026e00187aa812f000c5754095800628f2049c003167902460018a30811b000c590408780062e2203fc003125101f600188c480f3000c50a40758006280a038c00313e101ae00189ce80b7000c4cb405780062772028c003169501360018986808f000c535403d8006296a013c003137d007e0018966802b000c46e400d8aca00a2001c00d0006042c6a1800d00e2007c00a8c62804b01440004003800600560308015001a01c462340038006009c0018015001a0184096802500c2000c00a90ed05ae077c23f8e7721d1009600180250c2643a2012c14b002a01e2001c56d1d0a151c001856d18260804849875d13121bac8744015801a0134085820b008e01c42e1805d003e18dc00a800d009a042c1058071003e000c012820903da018417983c9016a284401e89fe808f01c400f800d009a042c105800302961bc432c85c300ba08240fe81ed00c2006c174805709de011c084811905ca236451c806b14a9015e001814b00e2007c006804d0216082c00d86f90d7a1bc432c80290b8601740f68061081203b475880571721011e006804d021608240fe806109de1e8c023857b028200d4389404d8b86000c057881b000e007c31b802505e2005600f800d00c2253c58190cd14a90036001800d0b7e43a427b85d7001a166400185bf00fa0054416800300fa165c29480a5081e132200ac07d08b637dc27d8493003603ac00f80290006052c37786b100b601d42c78ba71e762f32006c01508fe30fc001807d002a0f0c1dd806101d6064c87680871312168c297804d02d2006c02d807d0786000c0c983bb00c203ac8768087009a26242d183e302d2048c03e83bb0786000c8748be9027e003428d405b81d6000c0a586ef09ee007c25c85d700ea01fc581805b174d021e03e80eb0006009427b801f012202343b986190b0e160c027401580fa000c27b80150026184c23685bf0252048c863804d832610fa00ad0e900fa000c27b808708b622bc772804d0156062c00a9123015220b4019822705ae16640f5408f88de006a043c77100f901fe075800302961bbc76e807100c2007c5088a3914aa2d644ff407d8006052c03e801301d601e203ec4f70bae43a41ac80eb0eca01d6001802906b2052c37786b10dee1a3c012808700ea01f4001807100c2007c5a0807f14a101d60388061003e28e403a89ba810f000c014801f02961bbc35886f70d1e00945738aff00fb421c00d846f00fa112c1fd83ad01fe14a40c281f280fb000c0a586ef1dba01c42e18da7101501e600f8071010e01f43b280791329015e001814b003e015c5bd4087803e045203fc14b0de219647db86fb0d0e009408b407d803e261203cc6f10cb203d203ac01f16522c7c573407180c2007419a800280d7052c37886b9003e141c796815913fd011e14083590215007e2be801e807703fc00d401f807630fc08f801f021607b40a586f10d7200ec003804700d6183c00d806100e227e447b8ae115b241642838c57010e3cb2038c01b023e052c37886b90076001c00f80751466289c19688d080d7042c0f6802516462ae4481906f14120d543d181c11639011e0358047003e2b82035c06b00e201d600f811f02162fdc0a54071987e00ea035c04700c2007c519404786f2011c00f853d0b8600ec02e8fc10dde3b74035807100ea01840158733144d01d6030832311d501c67e082c9017a41ba035c0471f821bc400f803b00d61e8c1918355021623dc4fc81ed023a4162035c3790a7a170c03e803a808f14f40128026803f00ec095814b0de2009400f804703da416408c874b075a079c10484f5218e0052023c03b056a04ac2e1806b008e10b4057406b807601e400f82dd025601ac003874480d70ad417b889503ce00a422d8ee5087209e41a68285032202b4053901508f2034c42a80391312121c09d807e808f01e400f82dd00760ad444a82f70256079c014814b0de2196417e82670472093402384f108b63b9421c8279069a0a140c880ad014e11e40698039131203e409d82a900fe04642439059059601c403581f703c60a6c0708c5d076201d203fc473076a046c4164047825600ec2e180ae803f01e4030812b0076079c03f808f012610e431d8047003e1a62023c40f09d6))) (q (q (ReplayFast.packedGroup 6 0x42ac37080108003000463f8153201e35ac243810701063f6c256815d2162006c02f4001800612fc01e80f11ad6014c60e8e75202a344c36880d5000e36cc2438e97009200d411d82450322000470d8e9d039e35fc14d80db072603ac004821c806b00f40788d6b000e121c74b86d1019a3aa428e80d11d3a0f840ae8035004202f400d403d800e000c6bd91048073000c019809917862cfc2bf89d1037e30fc4a44037897e000a019c08b000500be6bd8002805300cc3b38694804f001c87b90110911008e06280d11939007600e80e101b203a4648401d803a32640168ca0803f3b340738caa803b038c0728ec4803303440628c7a802715c4001400f8132000e007881b0005003e001800f00260064061808c8033003c009858100b5004e00180c30006012c03180770006018c04381c300fd000e00c8013000615f4052801d0646011a00ec019002600e200cc003001e02cc009c0270052116c3b8801d0032000c0038061003e104400982b5085a1584126802f015e1a5c08e85310102157441686d70dba13ec06986590d5e02447848023012d004e22d8007005e04741f08d671d3a121c4579015002500a6020800f00b600740df807c803b0074013c007098100760018323003a15fc02b401d8052007400383230082009c2d883610032000c05780ed0a621b0c2ed401d80060c8c00e4029801e000c61f857f00b500660078007005203dc01b803d008a013400c8707009e00c402887390125013e01480f7006e00f40268007009e02b2026c00f000615f40468045000615f4023c1c7010d011601b802902ee00ba021c5b10bba13ec283805e8073000c0df8038806f000c2bf8007006e009a01ec007012e00de06080ae805302bc00380a90182011404b803d001e001c01883610102053c3d0402589ea001c047809f0016027c010400f800e003c260402381820482010c08f00dd00762bf804c8027004c63c80e51d25004e01680e318f5001e25d802901da001c00e84bb000e00a402e4007800e12ec0108155002600a4030823d04861d9c23685191cd2008c096858b00d2184c1c184250e49008e25d800700421db40aa40218976001c08180210136212a010c01308da00a403084bb048a01a427a8089020600dc003809b06e231dc0108487095e035a010c3e31d0e039c74440138026003c25d802900260074001806909ea3c640384013800e12ec0aa8029008e000c04d83711c2a010c00984b902aa3a440108023202a092c11d8d0b004a39b2011cc7701c603947438ef31d1100860118020808712ec02140478976019c0358069008e00a4003845b00b101ae01484bb00ce01a40238003003a116c03840678976004c003804700d211b462c845f1dfa1db40aa809b06e23a4470a8c770b1201ec736824f03c21ba4729404780ce003c035801d097600a402340718afe02aa035c0691dd2019e00384bb02aa019a034c029097602ea01cc57d00fd00a62b68e85097601a425c80290072003405180b080730be42ca80b4805300a400384af0286043c29b8d5280530f1c6098069186a12e425d800708da033c01484af027a2eac01c854d03ba168a014c0cd00ca42cc2ca802880d315b42438e8480cf0dc404d8e8c800f12ec063800705f2010e25c80b4800f12ec02184f5000e0292023c0410155010e25d80030afe010c25d8007097201ac78c81c700b5010e25d8007097202aa01ec061012900862bf806a803703bc75140159b0e362c2638d4c8023008400d400f801e315c25f8084801f20b400e84bf010a3ba4081833509f6018425f804300c600740578011001e005401e807100ea05641b28fad1f9a1782007c0030022003c02386571dba15fc2ec80568087040c19a809100f2052404f84bf066a01a402184f100c2003c0338fc708b601cc126848701ea023c05380b7026e02e41b280dd0129011e02382e081ef018400f40f59a5e2fbc0728d32813b35bc04e8d650cfa359c06f80e917f63bbc6b5409d81a206446b3400f89de3c6425f8063003a029425f84b920be003c25f845b023211c425c84ef0a5a0f84081833500ce208412680af01820272079ccad0e5230ca05fc0e101d202fa078c14d1b6503be75384c71be902ee052801d00b901be02a806e805305542438c14801b00a400680ef01da0f04043881b0b0201aa014c00d01de03b41e0881b01da0be401480778b0202aa014c0ed05f2070403f400d8ac212ec04c80f105fa03bc22583ad00c23bbc079800d017600a45088a55005628e41b18f29018204dc6a08708805300a401881c7173900a60608029168a071c5e14029826e0b1c07a8b39214601dc33486590d1e02840a9802881eb04dc16382fd0eaa43aa05dc0bb179a2efc5288b410a020b1c09b9136801b003405d80f51692071c5e340f581ea2cec01581bf026e25148138c3f0a7d03d617e84ab03f20b1c63e40f19af615840788eef01e70cfc68440f181de03c4079809901ea071c53b40f5801a03c2079c099001a2a9a078c0ef1af62aa404581c714f103be25f806301db02bc006800280530ff401440eb87a200a2074c3ed0051039e1f5802881cb0fbc01440e387ea00a203dc07b005103861fc802881bf0fc401440d987e600a2068c3e9005103161fb802881830f4c01440bd89863b8a00dc4df003502e6271801a813f) (ReplayFast.packedGroup 4 0x18401c802b0026007c0058029023200ec14380231d5e3b0406883a31d6900a63fa8f0902ae195c76e80428017001c241847f0cfa003475b800b1d82008c24a80011b81002e28e8bdb0015002601b8167006e00248388035002600e42d880290b62119c011861d1d823af42ee80e903d21c22014c03900da017c0ab887f21c900260038287011e015465a84fb05ba00d401c85b10bba1c1c32c80a10232053424480130dc2189c0328dc1017e36f2000c0090001007e0238000803b091c000401b803603a40708c00803730240728d80803303a406f8ca8801f000400d801d003d0006017800f00020184009804b008a44140a38029056a1eca000c0070032064400087c3005a3bbc0288dad01a2014a028c007003200043e1814d00a100b602b8dae8003001c0c88001002600b475080d900b100b600380e9005a36dc74c814d090e027202ccdaf1d26121c02bc14d1acd006660a84870eee001c0c880130032319a029c0131b6d0146009809c804713f42838038803f0144011801e80a3325476380df1d85000e1598002802f005c0014033806608aa027c0330755013601983b280973ccc0014049806617e2023c5cf000501162dd8002808300cc471403d80662442018c033006100d60198370803717440014011806623ca004c0030672)) (q (ReplayFast.packedGroup 3 0x3405880012156001400a815301e5003e003800b003e002401a81c7038200c400c801109ee003c01384fd007d0046008803d1092010200cc049000e007c00c8061074500660058007009a002400f800f09fa13dc01380330191003e030805f004200ec0c282db20d9002e00380090a42000c1438cb5004a118a001c003003e001c03083a30026002401a8007001e002c00c80330036032c64e401b8a46006c0a98c9e803300742918ec100323ad200eceb31d7e037c645400b8026002a007c013090e003c005c01d0b1500260048037009d00260038009006e01840188a9717420c140154009801200dc0368035000e) (ReplayFast.packedGroup 1 0x2f0012001c00081c70061000600180010f86405400481c70382004427b819906b2005a000c00b0006004c00784870906))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27264 : (runProg 6 (evenMask 217) (s27264,get4 s27264 0) p27264).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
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
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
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
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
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
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h54 h64 h76 h84 h93 h100 h106 h108 h117 h119 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u55 := (R u119 Z2825 119)
  have u115 := (R u120 (R u119 (R u117 Z2852 117) 119) 120)
  have u127 := (R u120 (R u119 (R u117 Z2853 117) 119) 120)
  have u103 := (R u120 (R u119 (R u117 Z2854 117) 119) 120)
  have u87 := (R u120 (R u119 (R u117 Z2855 117) 119) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27264 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4419 u93 93) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z894 84),(R (R Z5335 u93 93) u115 115),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1844 u44 44),Z6741,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z3372,(R Z7491 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4655 u115 115),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1107,(R Z5445 u100 100),Z1107,Z1107⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6845 u28 28),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3614,Z7712,Z3614,Z3614⟩⟩,⟨⟨(R u1 Z401 1),(R Z4979 u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1359,(R Z5575 u93 93),Z1359,Z1359⟩,⟨Z2407,Z6979,Z2407,Z2407⟩,Z3875⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5227 u93 93),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1634,Z5726,Z1634,Z1634⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7156,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z4255⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4462,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z941 u20 20),(R Z5357 u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u54 Z1940 54),Z6762,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z3443,Z7533,Z3443,Z3443⟩⟩,⟨⟨Z285,(R Z4703 u115 115),Z285,Z285⟩,⟨(R u7 Z1143 7),Z5482,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2217 108),Z6867,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3666,(R Z7752 u28 28),Z3666,Z3666⟩⟩,⟨⟨Z472,Z5004,Z472,Z472⟩,⟨Z1386,Z5606,Z1386,Z1386⟩,⟨Z2454,Z7037,Z2454,Z2454⟩,(R Z4068 u93 93)⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z5252 u100 100),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R u65 Z1698 65),(R Z5801 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2963 121),Z7231,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4294 u115 115)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4496 u100 100) u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1010 84),Z5390,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1984 7),Z6801,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3517,Z7605,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z314 7),Z4931,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5515 u93 93),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6894,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3750,Z7794,Z3750,Z3750⟩⟩,⟨⟨Z538,(R Z5035 u127 127),Z538,Z538⟩,⟨(R Z1443 u76 76),(R Z5638 u115 115),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2570,(R Z7058 u28 28),Z2570,Z2570⟩,Z4100⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R Z5284 u127 127),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨(R u106 Z1755 106),Z5841,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z3069 u115 115) u127 127),Z7263,(R (R Z3069 u115 115) u127 127),(R (R Z3069 u115 115) u127 127)⟩,Z4340⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4603 u115 115),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1049 u53 53),(R Z5422 u93 93),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u120 Z2076 120),Z6823,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3570,Z7658,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z340 7),(R Z4952 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5541 u93 93) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2345 u125 125),Z6923,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3830⟩,⟨⟨Z623,Z5200,Z623,Z623⟩,⟨Z1557,(R (R Z5679 u100 100) u127 127),Z1557,Z1557⟩,⟨Z2666,Z7123,Z2666,Z2666⟩,(R Z4199 u93 93)⟩,⟨⟨(R u65 Z849 65),Z5314,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6722,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R Z3237 u55 55) u61 61),(R Z7322 u28 28),(R (R Z3237 u55 55) u61 61),(R (R Z3237 u55 55) u61 61)⟩,(R (R Z4376 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4424 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z902 84),Z5341,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1897 u53 53),Z6746,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3380,Z7503,Z3380,Z3380⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4670 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R (R Z5449 u100 100) u115 115),Z1114,Z1114⟩,⟨(R (R u106 Z2187 106) u122 122),Z6850,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3620,(R Z7734 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z418 65),Z4984,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1368,(R (R Z5586 u93 93) u127 127),Z1368,Z1368⟩,⟨Z2418,Z6990,Z2418,Z2418⟩,Z3883⟩,⟨⟨Z687,(R (R Z5234 u93 93) u127 127),Z687,Z687⟩,⟨(R (R Z1655 u80 80) u128 128),Z5736,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u120 Z2923 120),Z7165,(R u120 Z2923 120),(R u120 Z2923 120)⟩,Z4264⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4468 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z969 u87 87) u115 115),Z5365,(R (R Z969 u87 87) u115 115),(R (R Z969 u87 87) u115 115)⟩,⟨Z1954,Z6770,Z1954,Z1954⟩,⟨Z3454,Z7572,Z3454,Z3454⟩⟩,⟨⟨Z290,(R (R Z4708 u115 115) u127 127),Z290,Z290⟩,⟨(R Z1203 u20 20),(R Z5489 u115 115),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 Z2222 108),Z6875,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3690,(R Z7761 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u106 Z484 106),Z5010,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1390,Z5619,Z1390,Z1390⟩,⟨(R u108 Z2485 108),(R Z7043 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,(R Z4076 u100 100)⟩,⟨⟨(R u7 Z720 7),Z5259,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),(R Z5809 u115 115),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z3020 57),Z7246,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4307⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4518,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1014 84),Z5397,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u7 Z1995 7),(R Z6808 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3524,Z7620,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z318 71),Z4937,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),(R (R Z5521 u93 93) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2313,Z6899,Z2313,Z2313⟩,⟨Z3758,Z7818,Z3758,Z3758⟩⟩,⟨⟨(R Z544 u76 76),(R Z5041 u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5646 u115 115) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2602,Z7062,Z2602,Z2602⟩,Z4113⟩,⟨⟨(R u16 Z778 16),(R Z5291 u127 127),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1761 u100 100),(R Z5852 u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7269,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4350 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4619 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R (R Z5426 u93 93) u115 115),Z1077,Z1077⟩,⟨(R u57 Z2097 57),(R Z6829 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3577,Z7675,Z3577,Z3577⟩⟩,⟨⟨(R u7 Z344 7),Z4958,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1322,(R (R Z5554 u93 93) u115 115),Z1322,Z1322⟩,⟨(R u126 (R u106 Z2380 106) 126),Z6927,(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,Z3839⟩,⟨⟨Z632,(R Z5207 u127 127),Z632,Z632⟩,⟨Z1578,(R (R Z5686 u100 100) u127 127),Z1578,Z1578⟩,⟨Z2680,(R Z7131 u28 28),Z2680,Z2680⟩,Z4218⟩,⟨⟨(R u65 Z856 65),Z5319,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1821,Z6726,Z1821,Z1821⟩,⟨Z3322,Z7337,Z3322,Z3322⟩,(R Z4388 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4436,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z906 84),Z5346,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u117 Z1914 117),Z6752,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z3386,Z7516,Z3386,Z3386⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4675 u115 115),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1125 u118 118),(R Z5459 u115 115),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2204,Z6856,Z2204,Z2204⟩,⟨Z3642,(R Z7739 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z428 65),(R Z4990 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1373,(R Z5591 u100 100),Z1373,Z1373⟩,⟨Z2428,(R Z6995 u28 28),Z2428,Z2428⟩,(R Z3927 u100 100)⟩,⟨⟨(R Z700 u80 80),Z5239,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1659,(R Z5742 u127 127),Z1659,Z1659⟩,⟨(R u57 Z2946 57),Z7179,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4279⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4478 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1000 84),Z5371,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1963,Z6774,Z1963,Z1963⟩,⟨Z3489,(R Z7589 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z294,Z4921,Z294,Z294⟩,⟨(R u84 Z1219 84),(R Z5498 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2233,Z6885,Z2233,Z2233⟩,⟨Z3716,Z7776,Z3716,Z3716⟩⟩,⟨⟨Z493,Z5023,Z493,Z493⟩,⟨Z1421,Z5625,Z1421,Z1421⟩,⟨(R u57 Z2509 57),Z7047,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4087⟩,⟨⟨(R u71 Z742 71),(R Z5263 u115 115),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1715,(R Z5822 u127 127),Z1715,Z1715⟩,⟨(R u57 Z3030 57),(R Z7251 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4548,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1018 84),(R Z5403 u115 115),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2048,Z6812,Z2048,Z2048⟩,⟨Z3547,Z7641,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z327 71),Z4941,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1265 121),(R (R Z5526 u93 93) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6909,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3763⟩,⟨⟨(R u16 (R u12 Z551 12) 16),(R Z5049 u115 115),(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨(R u126 Z1541 126),(R Z5657 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7097 u28 28),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,(R Z4118 u127 127)⟩,⟨⟨(R u1 Z817 1),(R Z5297 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1771,(R (R Z5868 u115 115) u127 127),Z1771,Z1771⟩,⟨(R u108 Z3117 108),Z7275,(R u108 Z3117 108),(R u108 Z3117 108)⟩,Z4364⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4631 u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u54 Z1083 54),Z5434,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6834,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3593,(R Z7690 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z366 71),(R Z4965 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1331,(R Z5560 u93 93),Z1331,Z1331⟩,⟨(R u126 Z2388 126),Z6959,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3859⟩,⟨⟨(R Z649 u93 93),Z5211,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R Z5692 u100 100) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u120 (R u84 Z2710 84) 120),Z7139,(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩,Z4228⟩,⟨⟨Z873,Z5325,Z873,Z873⟩,⟨Z1828,Z6732,Z1828,Z1828⟩,⟨Z3333,(R Z7355 u28 28),Z3333,Z3333⟩,(R Z4396 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4447,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,(R Z5352 u100 100),Z917,Z917⟩,⟨Z1928,Z6757,Z1928,Z1928⟩,⟨Z3427,(R Z7525 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z268,Z4688,Z268,Z268⟩,⟨(R u7 Z1132 7),Z5475,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2210 u44 44),Z6861,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3651,(R Z7746 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z440,(R Z4995 u100 100),Z440,Z440⟩,⟨Z1379,(R (R Z5597 u100 100) u127 127),Z1379,Z1379⟩,⟨(R Z2449 u103 103),Z7003,(R Z2449 u103 103),(R Z2449 u103 103)⟩,Z4056⟩,⟨⟨(R Z704 u80 80),(R Z5246 u127 127),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u65 Z1689 65),Z5789,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2956 121),(R Z7217 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4286⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4490 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1005 84),Z5384,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1974 u118 118),Z6795,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3501,(R Z7594 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z298,(R Z4925 u100 100),Z298,Z298⟩,⟨(R u120 Z1223 120),(R Z5510 u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6890,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3735,Z7782,Z3735,Z3735⟩⟩,⟨⟨Z519,Z5029,Z519,Z519⟩,⟨(R u84 Z1429 84),Z5632,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7054,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z4094⟩,⟨⟨(R u71 Z749 71),Z5278,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1736 u42 42),(R Z5830 u115 115),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u57 Z3034 57),Z7258,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4595,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1022 84),(R (R Z5411 u115 115) u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z2055 u56 56),Z6818,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3564,(R Z7650 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4946,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u121 Z1277 121),(R Z5533 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2336,Z6918,Z2336,Z2336⟩,Z3787⟩,⟨⟨Z609,(R Z5194 u93 93),Z609,Z609⟩,⟨(R u126 Z1546 126),(R Z5673 u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2629,(R Z7108 u28 28),Z2629,Z2629⟩,Z4191⟩,⟨⟨(R u65 Z840 65),(R Z5305 u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,Z6717,Z1788,Z1788⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),Z7281,(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4648 u127 127),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R Z1097 u30 30),(R Z5438 u115 115),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2125 121),(R Z6840 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3608,Z7699,Z3608,Z3608⟩⟩,⟨⟨Z387,(R Z4972 u93 93),Z387,Z387⟩,⟨(R Z1339 u122 122),(R (R Z5567 u93 93) u115 115),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u126 Z2394 126),(R Z6972 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3863⟩,⟨⟨(R u16 Z653 16),(R Z5221 u127 127),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1606,(R (R Z5707 u100 100) u127 127),Z1606,Z1606⟩,⟨(R u117 Z2764 117),Z7147,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z4246⟩,⟨⟨(R Z885 u20 20),(R Z5329 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1837,Z6737,Z1837,Z1837⟩,⟨Z3351,Z7364,Z3351,Z3351⟩,(R (R Z4404 u93 93) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4420 u93 93) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z897,(R Z5338 u93 93),Z897,Z897⟩,⟨Z1871,Z6742,Z1871,Z1871⟩,⟨Z3373,Z7492,Z3373,Z3373⟩⟩,⟨⟨Z194,(R Z4656 u115 115),Z194,Z194⟩,⟨Z1108,(R Z5446 u100 100),Z1108,Z1108⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z6846 u28 28),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3615,Z7713,Z3615,Z3615⟩⟩,⟨⟨(R u1 Z402 1),Z4980,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1363 u28 28),(R (R Z5576 u93 93) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2409,Z6980,Z2409,Z2409⟩,Z3880⟩,⟨⟨Z683,(R Z5228 u93 93),Z683,Z683⟩,⟨Z1637,Z5730,Z1637,Z1637⟩,⟨(R u120 (R u119 Z2910 119) 120),Z7158,(R u120 (R u119 Z2910 119) 120),(R u120 (R u119 Z2910 119) 120)⟩,(R Z4259 u93 93)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4463,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z942 u20 20),(R Z5361 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1946 u46 46),Z6766,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z3445,Z7537,Z3445,Z3445⟩⟩,⟨⟨Z286,(R Z4704 u115 115),Z286,Z286⟩,⟨(R u7 Z1146 7),Z5486,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2219 108),Z6869,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3670,(R Z7754 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u106 Z473 106),Z5005,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1387,(R Z5607 u127 127),Z1387,Z1387⟩,⟨(R u16 Z2463 16),Z7040,(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z4071⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z5253 u100 100) u115 115),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R u65 Z1700 65),(R Z5802 u115 115),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7232,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4295 u115 115)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4506 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1011 84),Z5391,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u7 Z1986 7),Z6804,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3519,Z7607,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z315 7),(R Z4932 u115 115),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 Z1228 120),(R (R Z5516 u93 93) u115 115),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2295,Z6895,Z2295,Z2295⟩,⟨Z3754,Z7798,Z3754,Z3754⟩⟩,⟨⟨(R Z540 u76 76),Z5036,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1461,Z5641,Z1461,Z1461⟩,⟨Z2576,Z7059,Z2576,Z2576⟩,(R Z4102 u115 115)⟩,⟨⟨(R u16 Z774 16),Z5285,(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R u106 Z1756 106),(R Z5842 u127 127),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z3071,Z7265,Z3071,Z3071⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4614,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u117 Z1056 117),(R Z5423 u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z2078 u100 100) u103 103),Z6824,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z3572,Z7661,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z341 7),Z4953,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5551 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2346 u125 125),Z6924,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3833⟩,⟨⟨Z625,Z5201,Z625,Z625⟩,⟨Z1560,(R Z5680 u100 100),Z1560,Z1560⟩,⟨Z2668,(R Z7128 u28 28),Z2668,Z2668⟩,(R Z4200 u93 93)⟩,⟨⟨(R u65 Z851 65),(R Z5315 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1814 u100 100) u103 103) u115 115),Z6723,(R (R (R Z1814 u100 100) u103 103) u115 115),(R (R (R Z1814 u100 100) u103 103) u115 115)⟩,⟨Z3318,Z7323,Z3318,Z3318⟩,(R Z4378 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4426,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z903 84),Z5343,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1902,Z6748,Z1902,Z1902⟩,⟨Z3382,Z7506,Z3382,Z3382⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4671 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1116,(R Z5452 u100 100),Z1116,Z1116⟩,⟨Z2189,Z6851,Z2189,Z2189⟩,⟨Z3632,(R Z7735 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z421 65),Z4985,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1369,(R Z5587 u100 100),Z1369,Z1369⟩,⟨Z2420,(R Z6992 u28 28),Z2420,Z2420⟩,Z3885⟩,⟨⟨Z695,(R Z5235 u100 100),Z695,Z695⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5737 u127 127),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R (R u120 (R Z2930 u118 118) 120) u128 128),Z7170,(R (R u120 (R Z2930 u118 118) 120) u128 128),(R (R u120 (R Z2930 u118 118) 120) u128 128)⟩,(R Z4266 u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4470 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z997 84),Z5366,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1955,Z6771,Z1955,Z1955⟩,⟨Z3456,(R Z7578 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z291,(R Z4730 u127 127),Z291,Z291⟩,⟨(R (R Z1205 u20 20) u56 56),Z5492,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u108 Z2223 108),Z6876,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3691,Z7769,Z3691,Z3691⟩⟩,⟨⟨(R u106 Z485 106),(R Z5011 u127 127),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1391,(R Z5620 u115 115),Z1391,Z1391⟩,⟨(R u108 Z2491 108),Z7044,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z4078⟩,⟨⟨(R u7 Z722 7),Z5260,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,(R (R Z5810 u115 115) u127 127),Z1706,Z1706⟩,⟨(R u57 Z3021 57),(R Z7248 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4308⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4532,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1015 84),(R Z5398 u115 115),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2030,Z6809,Z2030,Z2030⟩,⟨Z3531,(R Z7633 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z319 71),(R Z4938 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1244 57),(R (R Z5523 u93 93) u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6901,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3759,Z7820,Z3759,Z3759⟩⟩,⟨⟨Z545,(R Z5042 u115 115),Z545,Z545⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5652 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7063,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z4114⟩,⟨⟨(R u16 Z782 16),Z5292,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1765,(R Z5855 u115 115),Z1765,Z1765⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7270,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4351 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4620 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R Z5429 u93 93),Z1079,Z1079⟩,⟨(R u57 Z2099 57),Z6831,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3579,Z7676,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z361 71),Z4959,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1325,(R Z5557 u93 93),Z1325,Z1325⟩,⟨(R u126 Z2382 126),Z6950,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3841⟩,⟨⟨Z638,(R Z5208 u93 93),Z638,Z638⟩,⟨Z1579,(R Z5687 u100 100),Z1579,Z1579⟩,⟨(R u120 Z2703 120),(R Z7132 u28 28),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z4220⟩,⟨⟨Z859,Z5320,Z859,Z859⟩,⟨Z1822,Z6728,Z1822,Z1822⟩,⟨Z3326,Z7338,Z3326,Z3326⟩,(R Z4391 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4439,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z909,(R Z5347 u115 115),Z909,Z909⟩,⟨(R Z1919 u103 103),Z6753,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z3388,Z7520,Z3388,Z3388⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4676 u115 115),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1126 u118 118),Z5462,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2206,Z6857,Z2206,Z2206⟩,⟨Z3644,(R Z7741 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z430 65),(R Z4991 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,(R Z5592 u100 100),Z1375,Z1375⟩,⟨Z2431,(R Z6996 u28 28),Z2431,Z2431⟩,Z3939⟩,⟨⟨(R Z701 u80 80),Z5240,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u1 Z1663 1),(R Z5745 u115 115),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2947 57),Z7182,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4280⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4482 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1001 84),(R Z5372 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1965,Z6777,Z1965,Z1965⟩,⟨Z3491,(R Z7590 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z295,Z4922,Z295,Z295⟩,⟨(R u84 Z1220 84),(R (R Z5502 u115 115) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2234,Z6887,Z2234,Z2234⟩,⟨Z3719,Z7777,Z3719,Z3719⟩⟩,⟨⟨(R u12 Z496 12),(R Z5024 u115 115),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u84 Z1422 84),Z5626,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7048,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z4088⟩,⟨⟨(R u71 Z745 71),Z5266,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1724,(R Z5823 u115 115),Z1724,Z1724⟩,⟨(R u57 Z3031 57),(R Z7252 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4590,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1019 84),Z5406,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2052,Z6813,Z2052,Z2052⟩,⟨Z3548,(R Z7643 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),Z4943,(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨(R u121 Z1270 121),(R (R (R Z5527 u93 93) u100 100) u115 115),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2323,Z6910,Z2323,Z2323⟩,Z3775⟩,⟨⟨(R u16 (R u12 Z557 12) 16),(R (R Z5050 u115 115) u127 127),(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨(R u126 Z1542 126),(R Z5661 u100 100),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2616,Z7101,Z2616,Z2616⟩,(R Z4119 u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z5298 u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1773,Z6713,Z1773,Z1773⟩,⟨(R (R Z3119 u122 122) u128 128),Z7276,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩,(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4643,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u54 Z1086 54),Z5435,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6836,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3595,(R Z7691 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z367 71),(R Z4966 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1336 u122 122),(R Z5564 u93 93),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u126 Z2390 126),(R Z6961 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3860⟩,⟨⟨(R Z650 u93 93),Z5214,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5696 u100 100),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u119 (R u117 Z2757 117) 119),Z7142,(R u119 (R u117 Z2757 117) 119),(R u119 (R u117 Z2757 117) 119)⟩,Z4232⟩,⟨⟨Z881,(R Z5326 u127 127),Z881,Z881⟩,⟨Z1830,Z6734,Z1830,Z1830⟩,⟨Z3337,(R Z7356 u28 28),Z3337,Z3337⟩,(R Z4399 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4448,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z932,(R Z5354 u100 100),Z932,Z932⟩,⟨Z1931,Z6758,Z1931,Z1931⟩,⟨Z3428,(R Z7526 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z269,(R Z4691 u127 127),Z269,Z269⟩,⟨(R u7 Z1135 7),(R Z5476 u115 115),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2212 u44 44),Z6863,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3656,(R Z7748 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u12 Z443 12),(R Z4996 u100 100),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1381,Z5599,Z1381,Z1381⟩,⟨(R (R Z2451 u103 103) u127 127),Z7016,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,Z4059⟩,⟨⟨Z705,(R Z5247 u100 100),Z705,Z705⟩,⟨(R u65 Z1692 65),Z5790,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2957 121),Z7218,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4288⟩⟩,⟨⟨⟨Z35,(R Z4491 u100 100),Z35,Z35⟩,⟨(R u84 Z1006 84),(R Z5385 u115 115),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1975 u118 118),(R Z6796 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3503,(R Z7595 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z302 7),Z4926,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u120 Z1224 120),(R Z5512 u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6891 u28 28),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3737,Z7784,Z3737,Z3737⟩⟩,⟨⟨Z531,Z5030,Z531,Z531⟩,⟨(R u84 Z1431 84),(R Z5633 u115 115),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7055,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z4095⟩,⟨⟨(R u71 Z751 71),Z5279,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u106 Z1743 106),(R (R Z5831 u115 115) u127 127),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u121 Z3047 121),Z7259,(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4327⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4596,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R Z5417 u127 127),Z1023,Z1023⟩,⟨(R u120 Z2070 120),Z6820,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3566,Z7652,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z337 7),(R Z4947 u115 115),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1282 u93 93),(R Z5535 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2339,Z6919,Z2339,Z2339⟩,Z3789⟩,⟨⟨Z615,Z5195,Z615,Z615⟩,⟨(R Z1547 u93 93),(R Z5674 u100 100),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2633,Z7112,Z2633,Z2633⟩,Z4192⟩,⟨⟨(R u65 Z843 65),(R (R Z5306 u115 115) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,Z6719,Z1789,Z1789⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),Z7285,(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩,(R Z4372 u93 93)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4650,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1103,Z5441,Z1103,Z1103⟩,⟨(R u121 Z2126 121),(R Z6841 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3610,Z7703,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z392 1),(R Z4973 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1340 u122 122),(R Z5570 u93 93),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2401,Z6973,Z2401,Z2401⟩,Z3864⟩,⟨⟨(R u16 Z654 16),(R Z5222 u93 93),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u16 Z1614 16),Z5719,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7150,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z4247⟩,⟨⟨(R Z887 u20 20),(R Z5331 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1839 u44 44),(R Z6738 u28 28),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z3352,Z7377,Z3352,Z3352⟩,(R Z4414 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4422 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z899,(R (R Z5339 u93 93) u127 127),Z899,Z899⟩,⟨Z1893,Z6743,Z1893,Z1893⟩,⟨Z3375,Z7495,Z3375,Z3375⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4666,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1110,(R Z5447 u100 100),Z1110,Z1110⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6848,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3616,Z7720,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z404 1),Z4982,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1364 u28 28),(R (R Z5579 u93 93) u115 115),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2412,Z6983,Z2412,Z2412⟩,Z3881⟩,⟨⟨Z684,(R Z5229 u93 93),Z684,Z684⟩,⟨Z1643,(R Z5731 u127 127),Z1643,Z1643⟩,⟨(R u120 (R u119 Z2911 119) 120),Z7160,(R u120 (R u119 Z2911 119) 120),(R u120 (R u119 Z2911 119) 120)⟩,(R Z4260 u93 93)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4464,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z943,(R (R Z5362 u100 100) u127 127),Z943,Z943⟩,⟨Z1951,Z6767,Z1951,Z1951⟩,⟨Z3446,(R Z7568 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z288,(R (R Z4706 u115 115) u127 127),Z288,Z288⟩,⟨Z1182,(R Z5487 u127 127),Z1182,Z1182⟩,⟨(R u108 Z2220 108),Z6871,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3672,(R Z7756 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u106 Z476 106),Z5006,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1388,Z5617,Z1388,Z1388⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7041,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z4072⟩,⟨⟨(R u7 Z716 7),(R Z5256 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),Z5805,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z3018,Z7241,Z3018,Z3018⟩,(R Z4296 u115 115)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4508 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1012 84),Z5395,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1990 7),Z6806,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3521,Z7612,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z316 7),Z4935,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1235,(R Z5519 u93 93),Z1235,Z1235⟩,⟨Z2308,Z6896,Z2308,Z2308⟩,⟨Z3756,Z7801,Z3756,Z3756⟩⟩,⟨⟨(R Z541 u76 76),(R Z5037 u115 115),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1464,(R Z5642 u127 127),Z1464,Z1464⟩,⟨(R Z2584 u58 58),Z7060,(R Z2584 u58 58),(R Z2584 u58 58)⟩,(R Z4103 u115 115)⟩,⟨⟨(R u16 (R u12 Z775 12) 16),Z5286,(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,⟨Z1757,(R Z5845 u115 115),Z1757,Z1757⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7266,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,Z4347⟩⟩,⟨⟨⟨Z88,Z4615,Z88,Z88⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z5424 u93 93),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2083,Z6826,Z2083,Z2083⟩,⟨Z3574,Z7667,Z3574,Z3574⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4954 u100 100),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5552 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2347 u125 125),Z6925,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3835⟩,⟨⟨Z626,Z5202,Z626,Z626⟩,⟨Z1566,(R Z5681 u100 100),Z1566,Z1566⟩,⟨Z2669,(R Z7129 u28 28),Z2669,Z2669⟩,(R Z4206 u100 100)⟩,⟨⟨(R u65 Z853 65),Z5316,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u115 115),Z6724,(R (R (R Z1816 u100 100) u103 103) u115 115),(R (R (R Z1816 u100 100) u103 103) u115 115)⟩,⟨Z3319,Z7326,Z3319,Z3319⟩,(R Z4379 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4434,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z904 84),Z5344,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u117 Z1903 117),Z6750,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z3384,Z7510,Z3384,Z3384⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4672 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1119,(R (R Z5453 u100 100) u127 127),Z1119,Z1119⟩,⟨Z2200,Z6853,Z2200,Z2200⟩,⟨Z3633,(R Z7736 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z424 65),(R Z4986 u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1370,(R Z5589 u100 100),Z1370,Z1370⟩,⟨Z2423,(R Z6993 u28 28),Z2423,Z2423⟩,Z3886⟩,⟨⟨Z696,Z5236,Z696,Z696⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5738 u115 115),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u57 Z2939 57),Z7175,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4267 u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4472 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z998 84),Z5367,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1957,Z6772,Z1957,Z1957⟩,⟨Z3472,Z7582,Z3472,Z3472⟩⟩,⟨⟨Z292,(R Z4731 u127 127),Z292,Z292⟩,⟨(R Z1206 u56 56),(R Z5493 u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u108 Z2224 108),Z6881,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3692,Z7771,Z3692,Z3692⟩⟩,⟨⟨(R u106 Z486 106),Z5021,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1392,Z5623,Z1392,Z1392⟩,⟨(R (R Z2504 u80 80) u128 128),Z7045,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z4079⟩,⟨⟨(R u7 Z723 7),Z5261,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,(R Z5816 u127 127),Z1712,Z1712⟩,⟨(R u57 Z3022 57),(R Z7249 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4535 u115 115),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1016 84),Z5401,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2035,Z6810,Z2035,Z2035⟩,⟨Z3545,Z7634,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z320 71),Z4939,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),(R (R Z5524 u93 93) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6905,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3760,Z7825,Z3760,Z3760⟩⟩,⟨⟨(R u16 (R u12 Z547 12) 16),Z5045,(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5654 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7066,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z4115⟩,⟨⟨Z811,(R Z5293 u115 115),Z811,Z811⟩,⟨Z1767,(R (R Z5856 u115 115) u127 127),Z1767,Z1767⟩,⟨(R u108 Z3105 108),Z7272,(R u108 Z3105 108),(R u108 Z3105 108)⟩,(R Z4352 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4623,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u54 Z1080 54),(R Z5431 u100 100),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6832,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3589,(R Z7688 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z363 71),Z4960,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1326,(R (R Z5558 u93 93) u127 127),Z1326,Z1326⟩,⟨(R u126 Z2384 126),Z6953,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3854⟩,⟨⟨(R Z646 u93 93),Z5209,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1585,(R (R Z5688 u100 100) u115 115),Z1585,Z1585⟩,⟨(R u120 (R u84 Z2705 84) 120),(R Z7134 u28 28),(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩,Z4224⟩,⟨⟨Z864,Z5321,Z864,Z864⟩,⟨Z1824,Z6729,Z1824,Z1824⟩,⟨Z3327,Z7340,Z3327,Z3327⟩,(R Z4392 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4442,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z910,Z5350,Z910,Z910⟩,⟨Z1924,(R Z6754 u28 28),Z1924,Z1924⟩,⟨Z3390,(R Z7522 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z247,Z4686,Z247,Z247⟩,⟨(R Z1127 u118 118),(R Z5463 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2207,Z6858,Z2207,Z2207⟩,⟨Z3645,(R Z7742 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z431 65),(R Z4993 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1377,(R (R Z5593 u100 100) u115 115),Z1377,Z1377⟩,⟨Z2440,(R Z6999 u28 28),Z2440,Z2440⟩,Z3947⟩,⟨⟨(R Z702 u80 80),Z5241,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u1 Z1666 1),(R (R Z5746 u115 115) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7207,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4283⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4484 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1002 84),Z5382,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1968,Z6793,Z1968,Z1968⟩,⟨Z3498,(R Z7591 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z296,(R Z4923 u93 93),Z296,Z296⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5508 u127 127),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2235,Z6888,Z2235,Z2235⟩,⟨Z3722,Z7779,Z3722,Z3722⟩⟩,⟨⟨(R u12 Z499 12),Z5027,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u84 Z1425 84),Z5630,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2541 121),Z7050,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4091⟩,⟨⟨(R u71 Z746 71),(R Z5267 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1734 u42 42),Z5826,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u57 Z3032 57),(R Z7254 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4319⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4592,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1020 84),(R Z5407 u127 127),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z2053 u56 56),Z6815,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3550,(R Z7645 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z334,Z4944,Z334,Z334⟩,⟨(R u121 Z1271 121),(R (R Z5530 u93 93) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2330,Z6911,Z2330,Z2330⟩,Z3776⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),(R Z5056 u127 127),(R (R (R u12 Z570 12) u28 28) u44 44),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨(R u126 Z1544 126),(R (R Z5662 u100 100) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2621,Z7102,Z2621,Z2621⟩,(R Z4120 u127 127)⟩,⟨⟨(R u1 Z825 1),Z5301,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1779,Z6714,Z1779,Z1779⟩,⟨(R u126 Z3209 126),Z7278,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4644,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,Z5436,Z1088,Z1088⟩,⟨(R u121 Z2121 121),Z6837,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3596,(R Z7692 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4967 u93 93) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1337 u122 122),(R (R Z5565 u93 93) u127 127),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u126 (R u106 Z2391 106) 126),Z6962,(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,Z3861⟩,⟨⟨(R Z651 u93 93),Z5216,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5697 u100 100) u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u119 (R u117 Z2758 117) 119),Z7145,(R u119 (R u117 Z2758 117) 119),(R u119 (R u117 Z2758 117) 119)⟩,(R Z4234 u115 115)⟩,⟨⟨Z882,(R Z5327 u93 93),Z882,Z882⟩,⟨Z1831,Z6735,Z1831,Z1831⟩,⟨Z3339,(R Z7357 u28 28),Z3339,Z3339⟩,(R Z4400 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4451 u115 115),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z938 u20 20),(R Z5355 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u54 Z1934 54),Z6759,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z3437,(R Z7529 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z270,(R Z4692 u127 127),Z270,Z270⟩,⟨(R u7 Z1137 7),(R Z5480 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2213 u44 44),Z6864,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3661,(R Z7749 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u12 Z452 12),(R Z5000 u100 100),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1384,Z5601,Z1384,Z1384⟩,⟨(R (R Z2452 u103 103) u127 127),Z7024,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,Z4063⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z5249 u100 100),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u65 Z1694 65),Z5796,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2961 121),Z7220,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4291⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4494 u100 100) u115 115),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1007 84),Z5388,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1976 u118 118),Z6798,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3505,Z7598,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z309 7),Z4929,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1225 84),(R Z5513 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 Z2274 108),Z6892,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3739,Z7788,Z3739,Z3739⟩⟩,⟨⟨Z532,(R Z5031 u115 115),Z532,Z532⟩,⟨(R u84 Z1435 84),Z5636,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2560,Z7056,Z2560,Z2560⟩,Z4096⟩,⟨⟨(R Z754 u80 80),(R Z5280 u115 115),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1744,(R Z5837 u127 127),Z1744,Z1744⟩,⟨(R u121 Z3048 121),Z7260,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4334⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4598,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1046 u53 53),(R (R Z5419 u93 93) u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2071,Z6821,Z2071,Z2071⟩,⟨Z3568,Z7653,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z338 7),Z4950,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1288,(R Z5536 u93 93),Z1288,Z1288⟩,⟨(R Z2342 u125 125),Z6920,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3791⟩,⟨⟨Z620,(R Z5196 u100 100),Z620,Z620⟩,⟨Z1553,(R (R Z5675 u100 100) u115 115),Z1553,Z1553⟩,⟨(R Z2634 u55 55),(R Z7118 u28 28),(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z4196⟩,⟨⟨(R u65 Z845 65),(R Z5312 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,Z6720,Z1790,Z1790⟩,⟨(R (R Z3234 u61 61) u64 64),Z7290,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R (R Z4374 u93 93) u100 100)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4652,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1104,(R Z5442 u127 127),Z1104,Z1104⟩,⟨(R u121 Z2128 121),(R Z6842 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3611,Z7705,Z3611,Z3611⟩⟩,⟨⟨(R u1 Z396 1),(R Z4977 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1341,(R (R Z5571 u93 93) u127 127),Z1341,Z1341⟩,⟨Z2402,Z6975,Z2402,Z2402⟩,Z3866⟩,⟨⟨Z657,(R (R Z5223 u93 93) u100 100),Z657,Z657⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5720 u115 115),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7152,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4248⟩,⟨⟨(R u84 Z891 84),(R Z5333 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1840 u44 44),Z6739,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z3353,Z7383,Z3353,Z3353⟩,(R Z4415 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4423 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z901 84),(R Z5340 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1894 u53 53),Z6745,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z3378,(R Z7502 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4667,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1113,(R Z5448 u100 100),Z1113,Z1113⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6849,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3619,(R Z7733 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z415 65),Z4983,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1365 u28 28),(R (R (R Z5580 u93 93) u115 115) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2413,Z6986,Z2413,Z2413⟩,Z3882⟩,⟨⟨Z686,(R Z5233 u93 93),Z686,Z686⟩,⟨(R Z1654 u128 128),Z5732,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u120 (R u119 Z2914 119) 120),Z7161,(R u120 (R u119 Z2914 119) 120),(R u120 (R u119 Z2914 119) 120)⟩,Z4263⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4467 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z945 84),Z5364,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1952,(R Z6769 u28 28),Z1952,Z1952⟩,⟨Z3447,Z7569,Z3447,Z3447⟩⟩,⟨⟨Z289,(R (R Z4707 u115 115) u127 127),Z289,Z289⟩,⟨Z1184,Z5488,Z1184,Z1184⟩,⟨(R u108 Z2221 108),Z6872,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3689,(R Z7760 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z483,(R Z5007 u115 115),Z483,Z483⟩,⟨Z1389,Z5618,Z1389,Z1389⟩,⟨(R u108 Z2481 108),Z7042,(R u108 Z2481 108),(R u108 Z2481 108)⟩,(R Z4074 u100 100)⟩,⟨⟨(R u7 Z719 7),(R (R Z5257 u100 100) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R Z5806 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z3019 57),Z7242,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4306⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4510 u100 100) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1013 84),(R Z5396 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1992 7),Z6807,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3522,Z7613,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z317 7),(R Z4936 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1239 57),(R (R Z5520 u93 93) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2310,Z6898,Z2310,Z2310⟩,⟨Z3757,Z7810,Z3757,Z3757⟩⟩,⟨⟨(R Z543 u76 76),Z5040,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5645 u115 115),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2596,Z7061,Z2596,Z2596⟩,(R Z4104 u115 115)⟩,⟨⟨(R u16 (R u12 Z777 12) 16),Z5290,(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨(R u106 Z1758 106),(R (R Z5846 u115 115) u127 127),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7267,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4348⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4618 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R Z5425 u93 93),Z1076,Z1076⟩,⟨(R u57 Z2095 57),Z6827,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3575,Z7673,Z3575,Z3575⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4955,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1320,(R Z5553 u93 93),Z1320,Z1320⟩,⟨(R u126 Z2377 126),Z6926,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3837⟩,⟨⟨Z629,Z5206,Z629,Z629⟩,⟨Z1574,(R Z5685 u100 100),Z1574,Z1574⟩,⟨Z2674,(R Z7130 u28 28),Z2674,Z2674⟩,Z4212⟩,⟨⟨(R u65 Z854 65),Z5318,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,Z6725,Z1819,Z1819⟩,⟨Z3321,(R Z7333 u28 28),Z3321,Z3321⟩,(R Z4387 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4435,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z905 84),Z5345,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u117 Z1905 117),Z6751,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z3385,Z7513,Z3385,Z3385⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4674 u115 115),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1124 u118 118),Z5456,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2202,Z6854,Z2202,Z2202⟩,⟨Z3641,(R Z7738 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z427 65),Z4989,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1372,(R Z5590 u100 100),Z1372,Z1372⟩,⟨Z2426,(R Z6994 u28 28),Z2426,Z2426⟩,Z3899⟩,⟨⟨(R Z699 u80 80),Z5238,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5741,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u57 Z2945 57),(R Z7178 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4278⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4477 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z999 84),(R Z5368 u115 115),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1961,Z6773,Z1961,Z1961⟩,⟨Z3475,(R Z7588 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z293,(R Z4732 u127 127),Z293,Z293⟩,⟨(R (R Z1207 u20 20) u56 56),Z5497,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u108 Z2225 108),Z6884,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3696,Z7773,Z3696,Z3696⟩⟩,⟨⟨(R Z487 u76 76),Z5022,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1393,(R Z5624 u127 127),Z1393,Z1393⟩,⟨Z2507,Z7046,Z2507,Z2507⟩,Z4086⟩,⟨⟨(R u7 Z725 7),Z5262,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1713,Z5817,Z1713,Z1713⟩,⟨(R u57 Z3029 57),(R Z7250 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4312 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4547,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1017 84),(R Z5402 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2041,Z6811,Z2041,Z2041⟩,⟨Z3546,Z7637,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z324 71),(R Z4940 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1250 57),(R (R Z5525 u93 93) u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6907 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3762,Z7834,Z3762,Z3762⟩⟩,⟨⟨(R u12 Z548 12),(R Z5046 u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u126 Z1539 126),(R Z5656 u100 100),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7090,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z4116⟩,⟨⟨(R u1 Z814 1),Z5296,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1768,(R Z5862 u127 127),Z1768,Z1768⟩,⟨(R u108 Z3107 108),Z7273,(R u108 Z3107 108),(R u108 Z3107 108)⟩,Z4362⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4624,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,Z5432,Z1082,Z1082⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6833,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3591,(R Z7689 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z364 71),Z4964,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1328,(R Z5559 u93 93),Z1328,Z1328⟩,⟨(R u126 (R u106 Z2386 106) 126),Z6957,(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,Z3858⟩,⟨⟨Z647,(R Z5210 u100 100),Z647,Z647⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5691 u100 100),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u84 Z2707 84),(R Z7135 u28 28),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z4226⟩,⟨⟨Z869,(R Z5322 u115 115),Z869,Z869⟩,⟨Z1825,Z6731,Z1825,Z1825⟩,⟨Z3328,Z7347,Z3328,Z3328⟩,(R Z4394 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4443,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z915,(R Z5351 u127 127),Z915,Z915⟩,⟨Z1925,Z6756,Z1925,Z1925⟩,⟨Z3425,(R Z7524 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z267,Z4687,Z267,Z267⟩,⟨(R Z1128 u118 118),Z5474,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2209,Z6860,Z2209,Z2209⟩,⟨Z3649,(R Z7743 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z436,(R Z4994 u100 100),Z436,Z436⟩,⟨Z1378,(R Z5596 u100 100),Z1378,Z1378⟩,⟨(R (R Z2448 u103 103) u127 127),Z7001,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z4055⟩,⟨⟨Z703,Z5245,Z703,Z703⟩,⟨(R u1 Z1672 1),(R Z5752 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2955 121),Z7208,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4284⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4486 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1004 84),Z5383,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1971 u118 118),Z6794,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3500,(R Z7592 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z297,Z4924,Z297,Z297⟩,⟨Z1222,(R (R Z5509 u93 93) u100 100),Z1222,Z1222⟩,⟨Z2241,Z6889,Z2241,Z2241⟩,⟨Z3733,Z7780,Z3733,Z3733⟩⟩,⟨⟨(R u12 Z503 12),(R Z5028 u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1427,(R Z5631 u127 127),Z1427,Z1427⟩,⟨(R u121 Z2542 121),Z7051,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4093⟩,⟨⟨(R u71 Z748 71),Z5277,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1735,(R Z5827 u127 127),Z1735,Z1735⟩,⟨(R u57 Z3033 57),(R Z7255 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4320⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4594,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1021 84),(R Z5410 u115 115),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z2054 u56 56),Z6816,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3563,(R Z7646 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z335 7),Z4945,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5531 u93 93) u100 100) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2332,Z6912,Z2332,Z2332⟩,Z3786⟩,⟨⟨Z599,Z5193,Z599,Z599⟩,⟨(R u126 Z1545 126),(R Z5672 u100 100),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2623,Z7104,Z2623,Z2623⟩,Z4190⟩,⟨⟨(R u1 Z827 1),(R Z5302 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1787,Z6715,Z1787,Z1787⟩,⟨(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),Z7280,(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128)⟩,(R Z4368 u127 127)⟩⟩,⟨⟨⟨Z141,(R Z4646 u127 127),Z141,Z141⟩,⟨(R u54 Z1089 54),Z5437,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u121 Z2123 121),(R Z6839 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3606,(R Z7695 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R Z386 u80 80),(R Z4968 u93 93),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1338 u122 122),(R Z5566 u93 93),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u126 (R u106 Z2393 106) 126),Z6965,(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,Z3862⟩,⟨⟨Z652,Z5220,Z652,Z652⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z5701 u100 100) u115 115) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u119 (R u117 Z2761 117) 119),Z7146,(R u119 (R u117 Z2761 117) 119),(R u119 (R u117 Z2761 117) 119)⟩,(R Z4235 u115 115)⟩,⟨⟨Z884,(R (R Z5328 u93 93) u100 100),Z884,Z884⟩,⟨Z1834,Z6736,Z1834,Z1834⟩,⟨Z3341,(R Z7359 u28 28),Z3341,Z3341⟩,(R (R Z4403 u93 93) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4452 u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),(R Z5356 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1937,Z6761,Z1937,Z1937⟩,⟨Z3441,Z7531,Z3441,Z3441⟩⟩,⟨⟨Z271,(R Z4702 u115 115),Z271,Z271⟩,⟨(R u7 Z1141 7),Z5481,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2216 108),Z6866,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3663,(R Z7751 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u12 Z454 12),(R (R Z5001 u100 100) u127 127),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1385,Z5602,Z1385,Z1385⟩,⟨(R (R Z2453 u103 103) u127 127),Z7025,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,(R Z4067 u93 93)⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z5251 u100 100),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u65 Z1695 65),(R Z5797 u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2962 121),Z7221,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4292⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4495 u100 100) u115 115),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1008 84),(R Z5389 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1981 7),Z6800,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3506,Z7599,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z310 7),Z4930,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5514 u93 93),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6893,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3741,Z7789,Z3741,Z3741⟩⟩,⟨⟨Z535,Z5034,Z535,Z535⟩,⟨(R u84 Z1438 84),(R Z5637 u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u54 Z2567 54),Z7057,(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z4099⟩,⟨⟨(R u16 (R u12 Z770 12) 16),Z5283,(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨(R u106 Z1746 106),(R Z5838 u115 115),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u121 Z3060 121),Z7262,(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4336⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4602 u115 115),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1047 u53 53),(R Z5420 u93 93),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u120 Z2072 120),Z6822,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3569,Z7654,Z3569,Z3569⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4951 u127 127),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5540 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2344 u125 125),(R Z6922 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3823⟩,⟨⟨Z621,Z5197,Z621,Z621⟩,⟨Z1554,(R Z5678 u100 100),Z1554,Z1554⟩,⟨(R Z2635 u55 55),Z7122,(R Z2635 u55 55),(R Z2635 u55 55)⟩,(R Z4198 u93 93)⟩,⟨⟨(R u65 Z847 65),(R Z5313 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1791,(R Z6721 u28 28),Z1791,Z1791⟩,⟨(R (R (R Z3235 u55 55) u61 61) u64 64),Z7314,(R (R (R Z3235 u55 55) u61 61) u64 64),(R (R (R Z3235 u55 55) u61 61) u64 64)⟩,(R (R Z4375 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4654 u115 115),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1105,(R Z5443 u100 100),Z1105,Z1105⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6843 u28 28),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3613,Z7707,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4978 u93 93) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,(R (R Z5572 u93 93) u115 115),Z1358,Z1358⟩,⟨Z2404,Z6976,Z2404,Z2404⟩,Z3868⟩,⟨⟨(R u16 Z663 16),(R Z5224 u93 93),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1633,(R Z5724 u127 127),Z1633,Z1633⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7153,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z4250 u127 127)⟩,⟨⟨(R u84 Z892 84),(R Z5334 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1842 u44 44),Z6740,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z3359,Z7385,Z3359,Z3359⟩,(R Z4416 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27264 ok27264)
