import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s34346 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375485) (lf 8191327250706466537534) (lf 155653)) (node (lf 123708011454621) (lf 7896161310237346398232) (lf 123708011454621) (lf 123708011454621)) (node (lf 14295801989) (lf 117655797973078) (lf 14295801989) (lf 14295801989)) (node (lf 9076870068535266394278) (lf 7305793433487435923464) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1663115) (lf 810742494416699403) (lf 1663115) (lf 1663115)) (node (lf 96768164659336) (lf 85769021243420) (lf 96768164659336) (lf 96768164659336)) (node (lf 121509793800333) (lf 1130512367516958732) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507124990184) (lf 8191120057635816423436) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 29139004497941) (lf 131948912001035) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452263) (lf 98963160514612) (lf 16040452263) (lf 16040452263)) (node (lf 119311441748167) (lf 137999715794980) (lf 119311441748167) (lf 119311441748167)) (node (lf 3277079) (lf 8781370837496880168982) (lf 3277079) (lf 3277079))) (node (node (lf 972865490711134356) (lf 131950724382810) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 11584834534455804051482) (lf 123153356161082) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6510338139) (lf 1130525566756962392) (lf 6510338139) (lf 6510338139)) (node (lf 3162443) (lf 855771895499833376) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1204359) (lf 774702707851493400) (lf 8560262136579375169606) (lf 1204359)) (node (lf 11208532131) (lf 1080947481506611224) (lf 11208532131) (lf 11208532131)) (node (lf 7047012421) (lf 131949449314394) (lf 7047012421) (lf 7047012421)) (node (lf 61030076604459) (lf 8560262102494514708488) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7527046280383705464964) (lf 94567328989228) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 95669055742090) (lf 8264952087519248678956) (lf 95669055742090) (lf 95669055742090)) (node (lf 6375989319) (lf 1130514567077117972) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 5903633724897170210836) (lf 1859795) (lf 1859795))) (node (node (lf 117108257235077) (lf 1035933474257109003) (lf 117108257235077) (lf 117108257235077)) (node (lf 16174686383) (lf 918833288083767348) (lf 16174686383) (lf 16174686383)) (node (lf 9076798002144061472918) (lf 1130507971483648042) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260709) (lf 7453340372176197894166) (lf 3260709) (lf 3260709))) (node (node (lf 85772310036618) (lf 126452897874022) (lf 85772310036618) (lf 85772310036618)) (node (lf 4362592315) (lf 8855392024062220468288) (lf 4362592315) (lf 4362592315)) (node (lf 1585320401457315872) (lf 5903624711100845686792) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3408215) (lf 8781623046772594769956) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630618117) (lf 1008889885857349643) (lf 4630618117) (lf 4630618117)) (node (lf 11611185315) (lf 7822230220953321111580) (lf 11611185315) (lf 11611185315)) (node (lf 7047094281) (lf 138001863581764) (lf 7047094281) (lf 7047094281)) (node (lf 1941709) (lf 7969660049559096819724) (lf 1941709) (lf 1941709))) (node (node (lf 1140957193) (lf 98965375369268) (lf 1140957193) (lf 1140957193)) (node (lf 90673421238057828838834188) (lf 7822284272944942678060) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1728595) (lf 1130534358420930582) (lf 1728595) (lf 1728595)) (node (lf 7449862207) (lf 747678907372978196) (lf 7449862207) (lf 7449862207))) (node (node (lf 963853893275631750) (lf 1080976070084001868) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 483379) (lf 8486511179185817124916) (lf 483379) (lf 483379)) (node (lf 8120901717) (lf 1130534360165761072) (lf 8120901717) (lf 8120901717)) (node (lf 3211569) (lf 1044917583902015510) (lf 3211569) (lf 3211569))) (node (node (lf 88521223348365) (lf 7526974227183351070744) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362592289) (lf 1080969471202246720) (lf 4362592289) (lf 4362592289)) (node (lf 15504007363) (lf 7969669054559328321544) (lf 15504007363) (lf 15504007363)) (node (lf 3514795) (lf 8191327237512327004198) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122439) (lf 918820095219302428) (lf 1122439) (lf 1122439)) (node (lf 6912598055) (lf 7527136358968959959068) (lf 6912598055) (lf 6912598055)) (node (lf 927853687049044106) (lf 1130514566271811592) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131957436039342) (lf 7453178237092054122508) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1204243) (lf 105562444922938) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 963864886311043116) (lf 4228259887) (lf 4228259887)) (node (lf 121510599237829) (lf 1130494776672829472) (lf 121510599237829) (lf 121510599237829)) (node (lf 3227913) (lf 1044916484390387732) (lf 3227913) (lf 3227913))) (node (node (lf 5972893717) (lf 1008923973335646294) (lf 5972893717) (lf 5972893717)) (node (lf 4228177943) (lf 1080969471201902650) (lf 4228177943) (lf 4228177943)) (node (lf 52232909905995) (lf 1130514570432561222) (lf 52232909905995) (lf 52232909905995)) (node (lf 3391803) (lf 7453340374375221149722) (lf 3391803) (lf 3391803))) (node (node (lf 6375858207) (lf 8264952076524132401176) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 1080976068272013388) (lf 14161584323) (lf 14161584323)) (node (lf 61029808365607) (lf 7969732104954111623176) (lf 61029808365607) (lf 61029808365607)) (node (lf 3482023) (lf 8191327239711350259754) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548871) (lf 3473789) (lf 8781695118660283990078) (lf 548871)) (node (lf 123708011454609) (lf 954846691940007960) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217821735768159698950) (lf 1035945570093285462) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870067985174806694) (lf 8191237149027105013768) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 42334217805837) (lf 864785695783780396) (lf 42334217805837) (lf 42334217805837)) (node (lf 127555161325704) (lf 8855446047466539712540) (lf 127555161325704) (lf 127555161325704)) (node (lf 1062962225558880396) (lf 1130525561656688652) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132506990739632) (lf 855760900383555596) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 83417800140907063963435012) (lf 9329115194) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62125695688749) (lf 7822284277342989189172) (lf 62125695688749) (lf 62125695688749)) (node (lf 122610110881943) (lf 1130496976098770982) (lf 122610110881943) (lf 122610110881943)) (node (lf 3375389) (lf 7453232285785140805654) (lf 3375389) (lf 3375389))) (node (node (lf 1269787) (lf 1035951066443415559) (lf 1269787) (lf 1269787)) (node (lf 4362575931) (lf 131948912394298) (lf 4362575931) (lf 4362575931)) (node (lf 105784551419033653416149022) (lf 1130534363923857512) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3342667) (lf 972865486348484640) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335435) (lf 810731499300257803) (lf 1044946171204337738) (lf 1335435)) (node (lf 11476983971) (lf 7527046286976412385308) (lf 11476983971) (lf 11476983971)) (node (lf 5436399625) (lf 1080987063925211232) (lf 5436399625) (lf 5436399625)) (node (lf 13355938164705535279146) (lf 5534689831825006821388) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 81605370723245044590002182) (lf 94567329103916) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 810742498980167724) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 1130491477466808342) (lf 14966972619) (lf 14966972619)) (node (lf 991349) (lf 7969669061156398088212) (lf 991349) (lf 991349))) (node (node (lf 117110136283269) (lf 105562445267008) (lf 117110136283269) (lf 117110136283269)) (node (lf 16174686381) (lf 8855392017465150701620) (lf 16174686381) (lf 16174686381)) (node (lf 5973401685) (lf 138000118448170) (lf 5973401685) (lf 5973401685)) (node (lf 3211559) (lf 8560145016600784257046) (lf 3211559) (lf 3211559))) (node (node (lf 18143888236557) (lf 131948912394251) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228341791) (lf 8486466149786613104704) (lf 4228341791) (lf 4228341791)) (node (lf 123710025179297) (lf 7305577260705321746440) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391835) (lf 7231979452087373643814) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074084997) (lf 83572212711448) (lf 11074084997) (lf 11074084997)) (node (lf 12148056227) (lf 810733701947621404) (lf 12148056227) (lf 12148056227)) (node (lf 12101532535098593280008) (lf 138003608412254) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 62129856929895) (lf 5682272791614206427148) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 2214731785) (lf 1035926877187244043) (lf 2214731785) (lf 2214731785)) (node (lf 95119232770189) (lf 864785693569187884) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430150867) (lf 765696606900404250) (lf 14430150867) (lf 14430150867)) (node (lf 210014103650366) (lf 8781505944386189901844) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 18143619768341) (lf 963886877818667092) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482805) (lf 1035926877456089140) (lf 1482805) (lf 1482805)) (node (lf 6510288921) (lf 138001460625470) (lf 6510288921) (lf 6510288921)) (node (lf 3375413) (lf 8781623039076013375510) (lf 3375413) (lf 3375413))) (node (node (lf 990879889489084556) (lf 774702702684110872) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115691323553) (lf 954875279242330188) (lf 106115691323553) (lf 106115691323553)) (node (lf 15906709701) (lf 7305604282303086018568) (lf 15906709701) (lf 15906709701)) (node (lf 3539303) (lf 8560081977201117233194) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1122313) (lf 85771235835932) (lf 1122313) (lf 1122313)) (node (lf 15503581351) (lf 864776897476165660) (lf 15503581351) (lf 15503581351)) (node (lf 1679437) (lf 1130531058946473992) (lf 1679437) (lf 1679437)) (node (lf 62129856946257) (lf 7010483400919983849484) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3422773267) (lf 117657073008698) (lf 3422773267) (lf 3422773267)) (node (lf 7449468971) (lf 1008900882584829996) (lf 7449468971) (lf 7449468971)) (node (lf 990910679573217476) (lf 1130512368859136032) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3195149) (lf 6272586621870053474326) (lf 3195149) (lf 3195149))) (node (node (lf 88520954929301) (lf 117657073172566) (lf 88520954929301) (lf 88520954929301)) (node (lf 991285) (lf 1035940071326974010) (lf 991285) (lf 991285)) (node (lf 1558297154224275530) (lf 1130531063107223622) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522875) (lf 7969885237237047148570) (lf 3522875) (lf 3522875))) (node (node (lf 53330676293661) (lf 810731503863889944) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235342531) (lf 963886875604074580) (lf 15235342531) (lf 15235342531)) (node (lf 128108608643271) (lf 747672310303211528) (lf 128108608643271) (lf 128108608643271)) (node (lf 3424627) (lf 1071953475720052784) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548899) (lf 3383707) (lf 972885277557784644) (lf 548899)) (node (lf 1008911880453062800) (lf 83569997987864) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 127008023109831) (lf 123152416637018) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121032807) (lf 8191246156226359771144) (lf 8121032807) (lf 8121032807))) (node (node (lf 81000834017453136398098442) (lf 954857688331354156) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 58827831894059) (lf 1035913684256079900) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695823) (lf 1130488178797658132) (lf 1695823) (lf 1695823)) (node (lf 1666395640378834994) (lf 8560181039900245147660) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 117108257235091) (lf 954868679756480523) (lf 117108257235091) (lf 117108257235091)) (node (lf 11216124835161333678124) (lf 8486367063997741006900) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 118211661586583) (lf 1130512369261789222) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178785) (lf 8560036930209727168534) (lf 3178785) (lf 3178785))) (node (node (lf 50031738740763) (lf 123154631311456) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362575925) (lf 8265060184905422045248) (lf 4362575925) (lf 4362575925)) (node (lf 15034212558) (lf 7010393326728413020168) (lf 15034212558) (lf 15034212558)) (node (lf 3457357) (lf 8560081973902582349860) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597603) (lf 864774700667502616) (lf 1044953867785797712) (lf 1597603)) (node (lf 15235113123) (lf 8264916049926136627228) (lf 15235113123) (lf 15235113123)) (node (lf 5973352517) (lf 131949449314410) (lf 5973352517) (lf 5973352517)) (node (lf 7315742797) (lf 6124985642184786214924) (lf 7315742797) (lf 7315742797))) (node (node (lf 1695889) (lf 864790093830291508) (lf 1695889) (lf 1695889)) (node (lf 33538124898341) (lf 963864884029112364) (lf 33538124898341) (lf 33538124898341)) (node (lf 16040845519) (lf 1130500273559961622) (lf 16040845519) (lf 16040845519)) (node (lf 8121032793) (lf 7305604288900155785236) (lf 8121032793) (lf 8121032793))) (node (node (lf 7822230218758660702340) (lf 105561169854475) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953460881) (lf 963869283418030132) (lf 12953460881) (lf 12953460881)) (node (lf 66526963769431) (lf 1130534359763107882) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195179) (lf 882787995705966614) (lf 3195179) (lf 3195179))) (node (node (lf 33537319477261) (lf 9329115242) (lf 33537319477261) (lf 33537319477261)) (node (lf 12886466734) (lf 105560230543424) (lf 12886466734) (lf 12886466734)) (node (lf 123709958095008) (lf 8559955857719852957704) (lf 123709958095008) (lf 123709958095008)) (node (lf 3539291) (lf 8191210143922015158310) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221601413) (lf 83570936971275) (lf 13221601413) (lf 13221601413)) (node (lf 12148056197) (lf 918820090991296540) (lf 12148056197) (lf 12148056197)) (node (lf 58829979639883) (lf 1130488177992351752) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076833839) (lf 7231799293808627335180) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5436088337) (lf 1080962875676033076) (lf 5436088337) (lf 5436088337)) (node (lf 792728653582860428) (lf 8486421102795223040044) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134419) (lf 1130507970409906202) (lf 14430134419) (lf 14430134419)) (node (lf 3227907) (lf 7969876226739257507860) (lf 3227907) (lf 3227907))) (node (node (lf 2214797335) (lf 116555346771979) (lf 2214797335) (lf 2214797335)) (node (lf 12148162724) (lf 98964100431924) (lf 12148162724) (lf 12148162724)) (node (lf 119311441764505) (lf 1130531062570352702) (lf 119311441764505) (lf 119311441764505)) (node (lf 3506485) (lf 7969714100451206758426) (lf 3506485) (lf 3506485))) (node (node (lf 2214846487) (lf 774702705905336344) (lf 2214846487) (lf 2214846487)) (node (lf 106115624206496) (lf 963882478497087564) (lf 106115624206496) (lf 106115624206496)) (node (lf 127558517031076) (lf 7231844327605877866504) (lf 127558517031076) (lf 127558517031076)) (node (lf 3457387) (lf 7969849217236121141290) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1138699) (lf 1035913685531148316) (lf 1138699) (lf 1138699)) (node (lf 15637733541) (lf 8486421093999130017820) (lf 15637733541) (lf 15637733541)) (node (lf 42336231399437) (lf 1130488178260787212) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856716849) (lf 7969714092754625363980) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013707411) (lf 123154631229498) (lf 12013707411) (lf 12013707411)) (node (lf 11879702699) (lf 1080958476085968940) (lf 11879702699) (lf 11879702699)) (node (lf 990910679573102740) (lf 1130531060557086752) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3244303) (lf 8191048005539336503318) (lf 3244303) (lf 3244303))) (node (node (lf 119307817394327) (lf 117657073287254) (lf 119307817394327) (lf 119307817394327)) (node (lf 8120705077) (lf 116556286296122) (lf 8120705077) (lf 8120705077)) (node (lf 15101305045) (lf 1130525565817438282) (lf 15101305045) (lf 15101305045)) (node (lf 3408193) (lf 1044919782925271066) (lf 3408193) (lf 3408193))) (node (node (lf 87046201075363972919820304) (lf 83570937249816) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5704884293) (lf 8855446078252865290324) (lf 5704884293) (lf 5704884293)) (node (lf 128108608413863) (lf 7305676339897124077576) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375481) (lf 891817185193279550) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 999907975236288582) (lf 1204357)) (node (lf 2885984291) (lf 8855473066865280729112) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575865442438) (lf 1080990361923141722) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16175145191) (lf 999873890375827464) (lf 16175145191) (lf 16175145191))) (node (node (lf 112711552835717) (lf 1008900883591462956) (lf 112711552835717) (lf 112711552835717)) (node (lf 90068884532267570048622602) (lf 7084360466799689891884) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449747535) (lf 1130500273425743892) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 999876089399083020) (lf 2023603) (lf 2023603))) (node (node (lf 86321931657349) (lf 1008911878707740736) (lf 86321931657349) (lf 86321931657349)) (node (lf 11879702701) (lf 918833286070501428) (lf 11879702701) (lf 11879702701)) (node (lf 9076798002144061571270) (lf 1130525563401519142) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293473) (lf 7969759134248457289750) (lf 3293473) (lf 3293473))) (node (node (lf 85232590957989897477251082) (lf 123153356161035) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4094074909) (lf 7896161332227578953792) (lf 4094074909) (lf 4094074909)) (node (lf 53332690018385) (lf 630578719991365640) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391829) (lf 972867685371740196) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483101701) (lf 963853892201398296) (lf 8560289168072744091736) (lf 2483101701)) (node (lf 1315079681447600162) (lf 774704905868115996) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 5973254153) (lf 137999716098084) (lf 5973254153) (lf 5973254153)) (node (lf 7315497005) (lf 7231790286609372577804) (lf 7315497005) (lf 7315497005))) (node (node (lf 1695879) (lf 954862082686615563) (lf 1695879) (lf 1695879)) (node (lf 59926672416805) (lf 94565114003500) (lf 59926672416805) (lf 59926672416805)) (node (lf 62128917192781) (lf 1130514567211335702) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056429) (lf 6272613642368306118676) (lf 2056429) (lf 2056429))) (node (node (lf 5838675991) (lf 1008918476045942860) (lf 5838675991) (lf 5838675991)) (node (lf 8855301943827497320592) (lf 1035926877187555380) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526426882073) (lf 138000521101360) (lf 66526426882073) (lf 66526426882073)) (node (lf 3457325) (lf 8191246163922941165590) (lf 3457325) (lf 3457325))) (node (node (lf 10478020867438799912972) (lf 6346382606463792283672) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1564846) (lf 8855446067257749012544) (lf 1564846) (lf 1564846)) (node (lf 7181492323) (lf 7010438362724686807048) (lf 7181492323) (lf 7181492323)) (node (lf 3375457) (lf 882796791798988838) (lf 3375457) (lf 3375457)))) (node (node (node (lf 73735) (lf 810733704162213916) (lf 73735) (lf 73735)) (node (lf 12148121765) (lf 1035913683047759900) (lf 12148121765) (lf 12148121765)) (node (lf 99740291233317385855918090) (lf 1130496974085505032) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132507192058031) (lf 7969669056758351577100) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11879456909) (lf 98964099989515) (lf 11879456909) (lf 11879456909)) (node (lf 1062946280693858444) (lf 7896161321232462676012) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308434414017740820) (lf 137999044706330) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3482023) (lf 909808493958610964) (lf 3482023) (lf 3482023))) (node (node (lf 18143619751945) (lf 116557293224020) (lf 18143619751945) (lf 18143619751945)) (node (lf 516135) (lf 963875879145439290) (lf 516135) (lf 516135)) (node (lf 1008925627905638552) (lf 138001863278660) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3211577) (lf 7969759136447480545306) (lf 3211577) (lf 3211577))) (node (node (lf 4228112411) (lf 7527082313574408159256) (lf 4228112411) (lf 4228112411)) (node (lf 5570650179) (lf 112158239834188) (lf 5570650179) (lf 5570650179)) (node (lf 61029942616163) (lf 8191075019440519381000) (lf 61029942616163) (lf 61029942616163)) (node (lf 3309935) (lf 909820588586516522) (lf 3309935) (lf 3309935)))) (node (node (node (lf 614411) (lf 1080949681804935196) (lf 614411) (lf 614411)) (node (lf 11879620745) (lf 954848890963263516) (lf 11879620745) (lf 11879620745)) (node (lf 12249124496039062568972) (lf 1130496974353940492) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13577312604388730732592) (lf 8560027917512914272268) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14161207443) (lf 9060565050) (lf 14161207443) (lf 14161207443)) (node (lf 11745452199) (lf 918833285130829876) (lf 11745452199) (lf 11745452199)) (node (lf 47834326425623) (lf 1130500274499485732) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195157) (lf 720658409120333846) (lf 3195157) (lf 3195157))) (node (node (lf 119307280490633) (lf 126450683035659) (lf 119307280490633) (lf 119307280490633)) (node (lf 33539064422427) (lf 126450683035706) (lf 33539064422427) (lf 33539064422427)) (node (lf 14832803997) (lf 138003608223824) (lf 14832803997) (lf 14832803997)) (node (lf 3293511) (lf 8781623041275036631066) (lf 3293511) (lf 3293511))) (node (node (lf 106113677893785) (lf 864774699392434200) (lf 106113677893785) (lf 106113677893785)) (node (lf 14295802051) (lf 116556286476372) (lf 14295802051) (lf 14295802051)) (node (lf 135805726941351) (lf 7453340364479616499720) (lf 135805726941351) (lf 135805726941351)) (node (lf 3473785) (lf 8560199081786545356862) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 8560262132181328658494) (lf 286725)) (node (lf 106113677861009) (lf 8265096191712208519192) (lf 106113677861009) (lf 106113677861009)) (node (lf 954875284410613892) (lf 1008923971389489238) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8781695141208057757862) (lf 7453367386077380771848) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1155085) (lf 810742500255236140) (lf 1155085) (lf 1155085)) (node (lf 127555161342116) (lf 85769960767516) (lf 127555161342116) (lf 127555161342116)) (node (lf 130305886822541) (lf 1130514566540247052) (lf 130305886822541) (lf 130305886822541)) (node (lf 1085498367919587504) (lf 8560054939110678544396) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 46731190542357) (lf 131950724382778) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040583343) (lf 1080962874132086836) (lf 16040583343) (lf 16040583343)) (node (lf 119311441748119) (lf 1130525563267301412) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195163) (lf 6272640665065582018582) (lf 3195163) (lf 3195163))) (node (node (lf 972861642219094152) (lf 9060679770) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11584834534455803985946) (lf 126450951569466) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6510338135) (lf 1130534362850115672) (lf 6510338135) (lf 6510338135)) (node (lf 3195211) (lf 7969849211738563002400) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335431) (lf 774702708119928856) (lf 8560289158177139441734) (lf 1335431)) (node (lf 11476967587) (lf 6641602571436743295004) (lf 11476967587) (lf 11476967587)) (node (lf 4765294601) (lf 1035951067651424352) (lf 4765294601) (lf 4765294601)) (node (lf 58830516477995) (lf 8781623031379431981064) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 7527046286980976582794) (lf 1080958476085461003) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 94569476931722) (lf 8486313016404165951532) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449731143) (lf 137998642053140) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 6272568606372032331796) (lf 1859763) (lf 1859763))) (node (node (lf 117110136316053) (lf 105560230330375) (lf 117110136316053) (lf 117110136316053)) (node (lf 132504104607919) (lf 954862083089530932) (lf 132504104607919) (lf 132504104607919)) (node (lf 9076798001593970114710) (lf 1130511270018580522) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3309861) (lf 855766397941694486) (lf 3309861) (lf 3309861))) (node (node (lf 10403070090) (lf 126451891093515) (lf 10403070090) (lf 10403070090)) (node (lf 4362592315) (lf 954868682172563520) (lf 4362592315) (lf 4362592315)) (node (lf 1585320401457250336) (lf 6051198663690790535176) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424599) (lf 7010528451209908797478) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483200005) (lf 1008889888743620632) (lf 2483200005) (lf 2483200005)) (node (lf 12148056227) (lf 810733700873879580) (lf 12148056227) (lf 12148056227)) (node (lf 7047159817) (lf 138001997799494) (lf 7047159817) (lf 7047159817)) (node (lf 1941677) (lf 8191020978444014092300) (lf 1941677) (lf 1941677))) (node (node (lf 2214731789) (lf 1008905281637974068) (lf 2214731789) (lf 2214731789)) (node (lf 90673421238059478307602444) (lf 7896071249239915102252) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5839167571) (lf 1130491477735243802) (lf 5839167571) (lf 5839167571)) (node (lf 25636487262) (lf 8191102047635353419796) (lf 25636487262) (lf 25636487262))) (node (node (lf 117657945956486) (lf 112159246712908) (lf 117657945956486) (lf 117657945956486)) (node (lf 12148170915) (lf 1008905279691817012) (lf 12148170915) (lf 12148170915)) (node (lf 5973385241) (lf 1130511271360757822) (lf 5973385241) (lf 5973385241)) (node (lf 3244337) (lf 1071939182068891670) (lf 3244337) (lf 3244337))) (node (node (lf 121506840682645) (lf 8855139800492854706200) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738356162593) (lf 105561170198592) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 8191029983444245594120) (lf 15504007331) (lf 15504007331)) (node (lf 3408231) (lf 8560262118987189125158) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1237127) (lf 954848891969896476) (lf 1237127) (lf 1237127)) (node (lf 10847144907794593103878) (lf 7822284264148849655836) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113263389532298) (lf 137997836746760) (lf 113263389532298) (lf 113263389532298)) (node (lf 1080995317645164718) (lf 7969687071156861091852) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1543675923) (lf 112159514787898) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 1035922479141044268) (lf 7449485359) (lf 7449485359)) (node (lf 121510599237781) (lf 1130496975696117792) (lf 121510599237781) (lf 121510599237781)) (node (lf 3260681) (lf 8191327227616722354196) (lf 3260681) (lf 3260681))) (node (node (lf 2214797321) (lf 1008923970718318603) (lf 2214797321) (lf 2214797321)) (node (lf 1396149972701069334) (lf 105561169854522) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 52232909905947) (lf 138001997496390) (lf 52232909905947) (lf 52232909905947)) (node (lf 3440955) (lf 7969849208440028119066) (lf 3440955) (lf 3440955))) (node (node (lf 1318945) (lf 8486313005409049673752) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 112158239965260) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 7010510420318724866056) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506545) (lf 8560262121186212380714) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 286731) (lf 3506557) (lf 891820483728162884) (lf 286731)) (node (lf 864779649611399312) (lf 8265105198911463276568) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 118211393151171) (lf 1080981565830152278) (lf 118211393151171) (lf 118211393151171)) (node (lf 1908841) (lf 8560172030501967134728) (lf 1908841) (lf 1908841))) (node (node (lf 80999653353768227677749252) (lf 918828887084204043) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 1008892086491807772) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464460) (lf 1130531059214909452) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 958563) (lf 7969849200743446724620) (lf 958563) (lf 958563))) (node (node (lf 83418980732527781374738436) (lf 918839886428602432) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62126769446957) (lf 7896071253637961613364) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804250415303) (lf 1130500274633703462) (lf 135804250415303) (lf 135804250415303)) (node (lf 3440925) (lf 747680006884605974) (lf 3440925) (lf 3440925))) (node (node (lf 32437673631771) (lf 1035951068658057312) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124085) (lf 8053932090) (lf 4094124085) (lf 4094124085)) (node (lf 123710025162959) (lf 5460866824533992112136) (lf 123710025162959) (lf 123710025162959)) (node (lf 3375437) (lf 8560262115688654241824) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597579) (lf 810731505138958360) (lf 1071967769371213898) (lf 1597579)) (node (lf 12013854883) (lf 7822194192156302082076) (lf 12013854883) (lf 12013854883)) (node (lf 7047159879) (lf 1080990361923174502) (lf 7047159879) (lf 7047159879)) (node (lf 13355929156955920744490) (lf 5682263784414951669772) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1187979) (lf 98965375107124) (lf 1187979) (lf 1187979)) (node (lf 33538393350187) (lf 864785690750566444) (lf 33538393350187) (lf 33538393350187)) (node (lf 16040714443) (lf 1130493676490096662) (lf 16040714443) (lf 16040714443)) (node (lf 958549) (lf 5903651739295679725588) (lf 958549) (lf 958549))) (node (node (lf 6641530511650192507012) (lf 1080969472745799744) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751766673) (lf 954862085102796852) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426882133) (lf 1130522265135022122) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227943) (lf 8781505945485701529622) (lf 3227943) (lf 3227943))) (node (node (lf 15944730714125) (lf 131950724382826) (lf 15944730714125) (lf 15944730714125)) (node (lf 516155) (lf 963875881427320896) (lf 516155) (lf 516155)) (node (lf 123709890961569) (lf 7453151213295266594824) (lf 123709890961569) (lf 123709890961569)) (node (lf 3440987) (lf 7305766428382346068006) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221568645) (lf 1080947482513244184) (lf 13221568645) (lf 13221568645)) (node (lf 12148121765) (lf 8855247889082935050268) (lf 12148121765) (lf 12148121765)) (node (lf 1663051) (lf 1130480481410842632) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 5903633720499123699724) (lf 7584211051) (lf 7584211051))) (node (node (lf 3288473609) (lf 98965107064884) (lf 3288473609) (lf 3288473609)) (node (lf 97318390243469) (lf 8855301941074556616748) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 1130496975293464602) (lf 14295916739) (lf 14295916739)) (node (lf 3187075) (lf 7305793440084505690132) (lf 3187075) (lf 3187075))) (node (node (lf 13745439023113) (lf 116557561413716) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557072917) (lf 8855473082258443518004) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769369) (lf 972881980969123902) (lf 66526963769369) (lf 66526963769369)) (node (lf 3391797) (lf 6272613645666841002010) (lf 3391797) (lf 3391797))) (node (node (lf 990878240020267148) (lf 7084324427007554584600) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115624206496) (lf 963882476483821644) (lf 106115624206496) (lf 106115624206496)) (node (lf 15637979301) (lf 7969687068957837836296) (lf 15637979301) (lf 15637979301)) (node (lf 3359083) (lf 7305766430581369323562) (lf 3359083) (lf 3359083)))) (node (node (node (lf 9739988966106397196292) (lf 1008892087498440732) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1035923583015338118) (lf 8855301932278463594524) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921925) (lf 1130534357481406472) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856946225) (lf 7305631306099873546252) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5570256915) (lf 9060433978) (lf 5570256915) (lf 5570256915)) (node (lf 4228243495) (lf 1035922479409578028) (lf 4228243495) (lf 4228243495)) (node (lf 990910679573217428) (lf 1130514567882424352) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3244301) (lf 6493947550754970746902) (lf 3244301) (lf 3244301))) (node (node (lf 84122774184073) (lf 1080981567373705302) (lf 84122774184073) (lf 84122774184073)) (node (lf 532505) (lf 112157300195386) (lf 532505) (lf 532505)) (node (lf 1558297154224275482) (lf 1130534361642156102) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277117) (lf 7969903251635556663322) (lf 3277117) (lf 3277117))) (node (node (lf 53328528744465) (lf 864774695634288664) (lf 53328528744465) (lf 53328528744465)) (node (lf 15235375299) (lf 963886876543598676) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777095) (lf 8191102041038283653128) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473779) (lf 7305793463174249873470) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 1044942872669454404) (lf 77978150488493595035746308)) (node (lf 1008911880453030032) (lf 83570937511960) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 963883583311200390) (lf 1080987063388209242) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121098345) (lf 8560181037701221892104) (lf 8121098345) (lf 8121098345))) (node (node (lf 112710479126669) (lf 963864887317676076) (lf 112710479126669) (lf 112710479126669)) (node (lf 58827831861283) (lf 85769960898588) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436465227) (lf 1130491477332590612) (lf 5436465227) (lf 5436465227)) (node (lf 2056439) (lf 909804095912099852) (lf 2056439) (lf 2056439))) (node (node (lf 99516339626131) (lf 954868683447631936) (lf 99516339626131) (lf 99516339626131)) (node (lf 11216124826914795126800) (lf 864790091615698996) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122609976533143) (lf 1130514568285077542) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211553) (lf 8781397859094644441110) (lf 3211553) (lf 3211553))) (node (node (lf 50031738707987) (lf 1080987064931844192) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362575917) (lf 918839884214009920) (lf 4362575917) (lf 4362575917)) (node (lf 123160269340878) (lf 7231754255613330292744) (lf 123160269340878) (lf 123160269340878)) (node (lf 3490125) (lf 855774094523088932) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7158066364012550996100) (lf 918817896196046872) (lf 1071975465952673872) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 8486276978811053899804) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047094341) (lf 137997837049864) (lf 7047094341) (lf 7047094341)) (node (lf 7315742765) (lf 6272559594774731063308) (lf 7315742765) (lf 7315742765))) (node (node (lf 1433739) (lf 918833285130780683) (lf 1433739) (lf 1433739)) (node (lf 24741897609229) (lf 94564040261676) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071978770998051014) (lf 1130507970141470742) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1693419988130267224) (lf 7453178241490100633620) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 7822230220957683957892) (lf 105562445381696) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16174817457) (lf 8855401024664405458996) (lf 16174817457) (lf 16174817457)) (node (lf 53332287348761) (lf 1130507971886301232) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244331) (lf 7969876227838769135638) (lf 3244331) (lf 3244331))) (node (node (lf 10478020867438799962132) (lf 131950456012912) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1573055) (lf 1080969471202115648) (lf 1573055) (lf 1573055)) (node (lf 123709958062240) (lf 5682272789415183171592) (lf 123709958062240) (lf 123709958062240)) (node (lf 3211615) (lf 8560145025396877279270) (lf 3211615) (lf 3211615)))) (node (node (node (lf 11074183301) (lf 83572212826136) (lf 11074183301) (lf 11074183301)) (node (lf 1482917) (lf 954848888547131420) (lf 1482917) (lf 1482917)) (node (lf 58829979607107) (lf 1130491476527284232) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449960527) (lf 7305586270103599759372) (lf 7449960527) (lf 7449960527))) (node (node (lf 5436219409) (lf 1080962874132037643) (lf 5436219409) (lf 5436219409)) (node (lf 1062946280693907620) (lf 918828889097732140) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1744981) (lf 1130511268944838682) (lf 1744981) (lf 1744981)) (node (lf 3252619) (lf 891794095449096212) (lf 3252619) (lf 3252619))) (node (node (lf 1677910025) (lf 116557561544788) (lf 1677910025) (lf 1677910025)) (node (lf 12148162708) (lf 1080962874669400116) (lf 12148162708) (lf 12148162708)) (node (lf 123709622509721) (lf 1071961172771455038) (lf 123709622509721) (lf 123709622509721)) (node (lf 3522869) (lf 7969741122048971030554) (lf 3522869) (lf 3522869))) (node (node (lf 4228128799) (lf 774702706844860440) (lf 4228128799) (lf 4228128799)) (node (lf 12953452704) (lf 1008918473160212556) (lf 12953452704) (lf 12953452704)) (node (lf 129757540286628) (lf 7305631303900850290696) (lf 129757540286628) (lf 129757540286628)) (node (lf 3506539) (lf 8191210146121038413866) (lf 3506539) (lf 3506539)))) (node (node (node (lf 106507) (lf 85769020735499) (lf 106507) (lf 106507)) (node (lf 11879637129) (lf 918820093944234012) (lf 11879637129) (lf 11879637129)) (node (lf 44535388872717) (lf 1130491476795719692) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454063665) (lf 6125057699778824273932) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161191059) (lf 126450682773515) (lf 14161191059) (lf 14161191059)) (node (lf 11879702695) (lf 94566053920812) (lf 11879702695) (lf 11879702695)) (node (lf 1761367) (lf 1130534359092019232) (lf 1761367) (lf 1761367)) (node (lf 3260687) (lf 6272613643467817746454) (lf 3260687) (lf 3260687))) (node (node (lf 119307280507017) (lf 123154362794074) (lf 119307280507017) (lf 119307280507017)) (node (lf 8120606745) (lf 117653784674362) (lf 8120606745) (lf 8120606745)) (node (lf 15101305037) (lf 1130531063375659082) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 1071941381092147226) (lf 3547567) (lf 3547567))) (node (node (lf 87046201075363972919787536) (lf 7822284261949826400280) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 11953868503918561476612) (lf 1008922872817385556) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 131407143526599) (lf 7010555456314998652936) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408249) (lf 7969885257028256448574) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1335429) (lf 9329115143) (lf 1044943972181082182) (lf 1335429)) (node (lf 2886000675) (lf 1035911485232824344) (lf 2886000675) (lf 2886000675)) (node (lf 8486466157489704943750) (lf 126451891093594) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974505) (lf 1044909887320621064) (lf 1974505) (lf 1974505))) (node (node (lf 112711552966797) (lf 1008900883859898412) (lf 112711552966797) (lf 112711552966797)) (node (lf 90068884532267569981440010) (lf 7527082324569524437036) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 855765300913094676) (lf 5302214727) (lf 5302214727)) (node (lf 2056419) (lf 1044912086343876620) (lf 2056419) (lf 2056419))) (node (node (lf 99516339658901) (lf 1008911876090232843) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751783085) (lf 8265060178308352278580) (lf 106114751783085) (lf 106114751783085)) (node (lf 8191327264458147414166) (lf 1130531060959739942) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178789) (lf 8560081966206000955414) (lf 3178789) (lf 3178789))) (node (node (lf 85232590957988797898440714) (lf 123154631426144) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4094009373) (lf 8265096213702441074752) (lf 4094009373) (lf 4094009373)) (node (lf 53332689952801) (lf 7969624018563054534664) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424597) (lf 999889283538616356) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630585349) (lf 83572212580376) (lf 4630585349) (lf 4630585349)) (node (lf 1315075282931302404) (lf 810733698726395932) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 7046995977) (lf 137999850315814) (lf 7046995977) (lf 7046995977)) (node (lf 1974509) (lf 7305577262904345001996) (lf 1974509) (lf 1974509))) (node (node (lf 1695919) (lf 954862086377865268) (lf 1695919) (lf 1695919)) (node (lf 33538393350157) (lf 1080958476085575724) (lf 33538393350157) (lf 33538393350157)) (node (lf 7584096337) (lf 137998776270870) (lf 7584096337) (lf 7584096337)) (node (lf 2056413) (lf 7010483405318030360596) (lf 2056413) (lf 2056413))) (node (node (lf 84023517438318590189256710) (lf 112157300195339) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466419) (lf 98963160776756) (lf 1466419) (lf 1466419)) (node (lf 6510288981) (lf 1130522265537675312) (lf 6510288981) (lf 6510288981)) (node (lf 3506477) (lf 8560181045397803286550) (lf 3506477) (lf 3506477))) (node (node (lf 88521223397525) (lf 6641530511643681980440) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581121) (lf 1008911877701107776) (lf 1581121) (lf 1581121)) (node (lf 1892579) (lf 7231799291609604079624) (lf 1892579) (lf 1892579)) (node (lf 3408225) (lf 891803991053746214) (lf 3408225) (lf 3408225)))) (node (node (node (lf 188423) (lf 85771235573788) (lf 188423) (lf 188423)) (node (lf 11611185285) (lf 85769020981276) (lf 11611185285) (lf 11611185285)) (node (lf 99740291233317385788735498) (lf 1130500272620437512) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957436235982) (lf 5903651734897633214476) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10805715081) (lf 98965375615028) (lf 10805715081) (lf 10805715081)) (node (lf 1433647) (lf 8265096202707324796972) (lf 1433647) (lf 1433647)) (node (lf 12544308436063486509076) (lf 1130522264061280282) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3514795) (lf 8191264177221939052564) (lf 3514795) (lf 3514795))) (node (node (lf 2214797333) (lf 116556286296075) (lf 2214797333) (lf 2214797333)) (node (lf 516119) (lf 105559156588602) (lf 516119) (lf 516119)) (node (lf 119311374647448) (lf 1130522266879852612) (lf 119311374647448) (lf 119311374647448)) (node (lf 3227961) (lf 8191120065332397817882) (lf 3227961) (lf 3227961))) (node (node (lf 6375596059) (lf 7822230218754297856024) (lf 6375596059) (lf 6375596059)) (node (lf 6644392003) (lf 1008918474770874444) (lf 6644392003) (lf 6644392003)) (node (lf 61029942616135) (lf 7231862342004387381256) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375473) (lf 7969903260431649685546) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1155211) (lf 85770967646236) (lf 1155211) (lf 1155211)) (node (lf 15637815461) (lf 8265105201110486532124) (lf 15637815461) (lf 15637815461)) (node (lf 12249124497688531337228) (lf 1130500272888872972) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132507192107185) (lf 7231871351402665394188) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013756563) (lf 7114014731) (lf 12013756563) (lf 12013756563)) (node (lf 12819226795) (lf 954862082686664756) (lf 12819226795) (lf 12819226795)) (node (lf 52232641372183) (lf 1130507971080994852) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227925) (lf 7969714098252183502870) (lf 3227925) (lf 3227925))) (node (node (lf 119307817394313) (lf 126453166162010) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638576050203) (lf 7114276922) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832738461) (lf 127551201411152) (lf 14832738461) (lf 14832738461)) (node (lf 3342663) (lf 8781650062872800903194) (lf 3342663) (lf 3342663))) (node (node (lf 123705863938201) (lf 8265060162915189489688) (lf 123705863938201) (lf 123705863938201)) (node (lf 14295867589) (lf 1080980466855444564) (lf 14295867589) (lf 14295867589)) (node (lf 131407143297191) (lf 855758701360300040) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506553) (lf 8781560010671462629438) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 8781623061066245931070) (lf 548869)) (node (lf 123705863905425) (lf 954846691000483864) (lf 123705863905425) (lf 123705863905425)) (node (lf 1630279) (lf 8855446079352376918102) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 882780299124572168) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 24740957921293) (lf 94567328596012) (lf 24740957921293) (lf 24740957921293)) (node (lf 127554490237064) (lf 8486511165991677591580) (lf 127554490237064) (lf 127554490237064)) (node (lf 1062970472097464516) (lf 76973666336780) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507124990128) (lf 7010555458514021908492) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 46732801155093) (lf 9060679738) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959783715651750) (lf 98964100038708) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610110881991) (lf 1130531060825522212) (lf 122610110881991) (lf 122610110881991)) (node (lf 3244315) (lf 7010510428015306260502) (lf 3244315) (lf 3244315))) (node (node (lf 972865490711134344) (lf 8053800971) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 11584825526706189451290) (lf 1080990361923141690) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6376087639) (lf 1130531064717836382) (lf 6376087639) (lf 6376087639)) (node (lf 3260747) (lf 8191210140623480274976) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1597575) (lf 810731499300257799) (lf 972888576092667978) (lf 1597575)) (node (lf 12013838499) (lf 774704901707366428) (lf 12013838499) (lf 12013838499)) (node (lf 5973352519) (lf 1080987063388291168) (lf 5973352519) (lf 5973352519)) (node (lf 13355938164705535475786) (lf 8560289124092278980616) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 7527046286980775231620) (lf 1080958477897957420) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 95668988559498) (lf 810742498040643628) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449862223) (lf 1130534358286712852) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 7305586274501646270484) (lf 1728691) (lf 1728691))) (node (node (lf 99516339626117) (lf 105562176831552) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953460909) (lf 8265096207105371308084) (lf 12953460909) (lf 12953460909)) (node (lf 1777753) (lf 1130512369530224682) (lf 1777753) (lf 1777753)) (node (lf 3326245) (lf 7969849206241004863510) (lf 3326245) (lf 3326245))) (node (node (lf 1286173) (lf 126453166309478) (lf 1286173) (lf 1286173)) (node (lf 532543) (lf 963875879414054976) (lf 532543) (lf 532543)) (node (lf 1585320401054597152) (lf 6272559592575707807752) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3490135) (lf 7453250308979743342630) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9463472261) (lf 1035911484024225803) (lf 9463472261) (lf 9463472261)) (node (lf 1351843) (lf 8264952078723155656732) (lf 1351843) (lf 1351843)) (node (lf 12101532535098593296452) (lf 138002266234954) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 15906480301) (lf 8559955859918876213260) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473613) (lf 1008905281906409524) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292645) (lf 864785692495446060) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 1130493676758532122) (lf 6107603027) (lf 6107603027)) (node (lf 25636487230) (lf 7453250299084138692628) (lf 25636487230) (lf 25636487230))) (node (node (lf 117657878806662) (lf 112159515148364) (lf 117657878806662) (lf 117657878806662)) (node (lf 12148170899) (lf 8855446060660679245876) (lf 12148170899) (lf 12148170899)) (node (lf 66526426865689) (lf 1130512370872401982) (lf 66526426865689) (lf 66526426865689)) (node (lf 3309873) (lf 8191327228716233981974) (lf 3309873) (lf 3309873))) (node (node (lf 720662262378037388) (lf 702645112806801432) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362477601) (lf 1080969471739166784) (lf 4362477601) (lf 4362477601)) (node (lf 15638225061) (lf 5903651732698609958920) (lf 15638225061) (lf 15638225061)) (node (lf 3424615) (lf 7010555475006696325162) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1368199) (lf 954848892238331932) (lf 1368199) (lf 1368199)) (node (lf 11745419427) (lf 8265006121918684200988) (lf 11745419427) (lf 11745419427)) (node (lf 112163810721930) (lf 1130522262853320712) (lf 112163810721930) (lf 112163810721930)) (node (lf 131407076245678) (lf 6125039685380314759180) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1812111379) (lf 116557292929082) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 94565114265644) (lf 3154468903) (lf 3154468903)) (node (lf 119311307415701) (lf 1130500274231050272) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293449) (lf 6051225692985136201750) (lf 3293449) (lf 3293449))) (node (node (lf 5972959257) (lf 1035945568885194763) (lf 5972959257) (lf 5972959257)) (node (lf 532533) (lf 112156226453562) (lf 532533) (lf 532533)) (node (lf 52232909840411) (lf 1130522267014070342) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473723) (lf 8191210137324945391642) (lf 3473723) (lf 3473723))) (node (node (lf 35736342732825) (lf 810731502924365848) (lf 35736342732825) (lf 35736342732825)) (node (lf 13624729795) (lf 1080976068808933452) (lf 13624729795) (lf 13624729795)) (node (lf 13208364209916567371846) (lf 7231871349203642138632) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3359091) (lf 8560289142783976652842) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286739) (lf 3539325) (lf 7969885260326791331908) (lf 286739)) (node (lf 1008894837687255184) (lf 963853890255241240) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 127007486173379) (lf 117655798104150) (lf 127007486173379) (lf 127007486173379)) (node (lf 66528037642343) (lf 891787498379329544) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81000833945388945089052676) (lf 918828891312324652) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 32438747504683) (lf 1035913683316555804) (lf 32438747504683) (lf 32438747504683)) (node (lf 8707854107422429315212) (lf 1130534357749841932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 882782498147827724) (lf 811091) (lf 811091))) (node (node (lf 86321931657363) (lf 954868679756480519) (lf 86321931657363) (lf 86321931657363)) (node (lf 62125695672337) (lf 864790090541957172) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441649815) (lf 1130507971215212582) (lf 119311441649815) (lf 119311441649815)) (node (lf 3490077) (lf 7969741119849947774998) (lf 3490077) (lf 3490077))) (node (node (lf 50029725442067) (lf 1035951066443415563) (lf 50029725442067) (lf 50029725442067)) (node (lf 4094124077) (lf 131949449314362) (lf 4094124077) (lf 4094124077)) (node (lf 123160269340878) (lf 5534653800828964536328) (lf 123160269340878) (lf 123160269340878)) (node (lf 3391821) (lf 8560054952304818077732) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1335443) (lf 83572212318232) (lf 8560289160376162697290) (lf 1335443)) (node (lf 15235080355) (lf 7895981168451274506268) (lf 15235080355) (lf 15235080355)) (node (lf 5973270537) (lf 126451891126374) (lf 5973270537) (lf 5973270537)) (node (lf 1941613) (lf 5903624713299868942348) (lf 1941613) (lf 1941613))) (node (node (lf 1187975) (lf 864790093561856052) (lf 1187975) (lf 1187975)) (node (lf 26941055131661) (lf 918828887084318764) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 1130494776001740822) (lf 14966972615) (lf 14966972615)) (node (lf 958517) (lf 6272586620770541846548) (lf 958517) (lf 958517))) (node (node (lf 7822122132367603810436) (lf 1080969473014235200) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132504104607917) (lf 963869282344288308) (lf 132504104607917) (lf 132504104607917)) (node (lf 48934106603545) (lf 1130525563669954602) (lf 48934106603545) (lf 48934106603545)) (node (lf 3309863) (lf 7305793441184017317910) (lf 3309863) (lf 3309863))) (node (node (lf 18143888187405) (lf 8053932039) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228341791) (lf 1008911876090445888) (lf 4228341791) (lf 4228341791)) (node (lf 123709958095064) (lf 666607517010395144) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473755) (lf 7453340380972290916390) (lf 3473755) (lf 3473755)))) (node (node (node (lf 10000375941) (lf 1080947482781679640) (lf 10000375941) (lf 10000375941)) (node (lf 11611185285) (lf 810733702887145500) (lf 11611185285) (lf 11611185285)) (node (lf 50032947060803) (lf 1130484879457419272) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584211047) (lf 6051207673089068548108) (lf 7584211047) (lf 7584211047))) (node (node (lf 5435957257) (lf 98963160465419) (lf 5435957257) (lf 5435957257)) (node (lf 130304007577741) (lf 864785694508711980) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916691) (lf 1130500273828397082) (lf 14295916691) (lf 14295916691)) (node (lf 3195139) (lf 7453367392674450538516) (lf 3195139) (lf 3195139))) (node (node (lf 1677910037) (lf 1008922873824018516) (lf 1677910037) (lf 1677910037)) (node (lf 93091568025196665124454420) (lf 1035926878395613236) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8120901657) (lf 1130522266477199422) (lf 8120901657) (lf 8120901657)) (node (lf 3424565) (lf 7010483408616565243930) (lf 3424565) (lf 3424565))) (node (node (lf 990879889489035404) (lf 7822194189957278826520) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12953567408) (lf 8265105227498765598796) (lf 12953567408) (lf 12953567408)) (node (lf 129757943185604) (lf 6125039683181291503624) (lf 129757943185604) (lf 129757943185604)) (node (lf 3391851) (lf 7453340383171314171946) (lf 3391851) (lf 3391851)))) (node (node (node (lf 9731907717) (lf 1008892087766876188) (lf 9731907717) (lf 9731907717)) (node (lf 11879637157) (lf 864776898415689756) (lf 11879637157) (lf 11879637157)) (node (lf 59928820162635) (lf 1130484879725854732) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129856913489) (lf 7453205258689818394636) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10134659219) (lf 6040272907) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 8855473077860397006892) (lf 7449468967) (lf 7449468967)) (node (lf 972894631594852500) (lf 137999447359520) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3162383) (lf 7010456384819777716246) (lf 3162383) (lf 3162383))) (node (node (lf 119307280507029) (lf 117656804851798) (lf 119307280507029) (lf 119307280507029)) (node (lf 991297) (lf 112158239719482) (lf 991297) (lf 991297)) (node (lf 1558297154224209946) (lf 138002265931850) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3350935) (lf 8191264180520473935898) (lf 3350935) (lf 3350935))) (node (node (lf 87045020344130017658339344) (lf 83568923983896) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8338874188302428700867) (lf 116556286345300) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777063) (lf 8781397851398063046664) (lf 131407277777063) (lf 131407277777063)) (node (lf 3506547) (lf 882809985938522174) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 8191327254005001420868) (lf 1106053)) (node (lf 1335331) (lf 8855446045267516456984) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 123153356161114) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175145191) (lf 909801896888844296) (lf 16175145191) (lf 16175145191))) (node (node (lf 95118293049477) (lf 963864887586111532) (lf 95118293049477) (lf 95118293049477)) (node (lf 90067113590792198824411146) (lf 1080949680529866780) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 1130494775867523092) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 8191264172823892541452) (lf 2023651) (lf 2023651))) (node (node (lf 117108525670547) (lf 963875882433953856) (lf 117108525670547) (lf 117108525670547)) (node (lf 11216124835161333678096) (lf 8855301945472603127860) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 135804653068439) (lf 137999850012710) (lf 135804653068439) (lf 135804653068439)) (node (lf 3244321) (lf 7010528442413815775254) (lf 3244321) (lf 3244321))) (node (node (lf 85231410240267290920763402) (lf 1080987065200279648) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362575901) (lf 8855355995265201438784) (lf 4362575901) (lf 4362575901)) (node (lf 14967029966) (lf 7305541231908302716936) (lf 14967029966) (lf 14967029966)) (node (lf 3178833) (lf 8781505953182282924068) (lf 3178833) (lf 3178833)))) (node (node (node (lf 872488965) (lf 954846692946640920) (lf 1044957166320730192) (lf 872488965)) (node (lf 1351717) (lf 774704904928591900) (lf 1351717) (lf 1351717)) (node (lf 5436383241) (lf 137998105485324) (lf 5436383241) (lf 5436383241)) (node (lf 7584194637) (lf 6493920523659648335884) (lf 7584194637) (lf 7584194637))) (node (node (lf 1695883) (lf 918833289358835764) (lf 1695883) (lf 1695883)) (node (lf 59926403964941) (lf 1008900880973905964) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510223437) (lf 1130511268676403222) (lf 6510223437) (lf 6510223437)) (node (lf 892989) (lf 693635711844433940) (lf 892989) (lf 892989))) (node (node (lf 7822230220957885309060) (lf 954875280517398604) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16174686353) (lf 963869284357554228) (lf 16174686353) (lf 16174686353)) (node (lf 8120901719) (lf 1130512369932877872) (lf 8120901719) (lf 8120901719)) (node (lf 3260715) (lf 891795194960723990) (lf 3260715) (lf 3260715))) (node (node (lf 10478020867438799962124) (lf 131949449314315) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12886466734) (lf 105561170067520) (lf 12886466734) (lf 12886466734)) (node (lf 123709823844512) (lf 5903633718300100444168) (lf 123709823844512) (lf 123709823844512)) (node (lf 3277151) (lf 8781505954281794551846) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221666949) (lf 774704907143184412) (lf 13221666949) (lf 13221666949)) (node (lf 1351813) (lf 85767947239452) (lf 1351813) (lf 1351813)) (node (lf 99739700883462732043010058) (lf 1130493675550572552) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110620845065368920025317422) (lf 7453160222693544607756) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9731940489) (lf 1080962875944468532) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693907596) (lf 8855355984270085161004) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12544308436063486623812) (lf 1130512368456482842) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3285391) (lf 7969885233938512265236) (lf 3285391) (lf 3285391))) (node (node (lf 48929945346057) (lf 1080980467862077524) (lf 48929945346057) (lf 48929945346057)) (node (lf 99517749035156) (lf 918839882200645690) (lf 99517749035156) (lf 99517749035156)) (node (lf 123709622493337) (lf 1130534361105285182) (lf 123709622493337) (lf 123709622493337)) (node (lf 3359031) (lf 8560036932408750424090) (lf 3359031) (lf 3359031))) (node (node (lf 6375612447) (lf 810731499703140376) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 112157300310092) (lf 1597507) (lf 1597507)) (node (lf 129757942939812) (lf 720650712538939400) (lf 129757942939812) (lf 129757942939812)) (node (lf 3244399) (lf 8560145027595900534826) (lf 3244399) (lf 3244399)))) (node (node (node (lf 221195) (lf 85771235967004) (lf 221195) (lf 221195)) (node (lf 15637815463) (lf 8265096193911231774748) (lf 15637815463) (lf 15637815463)) (node (lf 12249124497688531386436) (lf 1130493675819008012) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13577312605488510992464) (lf 7010501415318493364236) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403111059) (lf 126453166161978) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 1080958476622889004) (lf 12819243183) (lf 12819243183)) (node (lf 48934106488855) (lf 1130494776941264932) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293455) (lf 7010483406417541988374) (lf 3293455) (lf 3293455))) (node (node (lf 88520954912905) (lf 123154631229530) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120705049) (lf 117655797940282) (lf 8120705049) (lf 8120705049)) (node (lf 15101304989) (lf 1130534361910591562) (lf 15101304989) (lf 15101304989)) (node (lf 3342661) (lf 8191327230915257237530) (lf 3342661) (lf 3342661))) (node (node (lf 87046201075363972785569808) (lf 7896071238244798824472) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 117111747289283) (lf 8855473099850629562452) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526567) (lf 7231979435594699227144) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424633) (lf 7969903271426765963326) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597573) (lf 702645113813434392) (lf 1071965570347958342) (lf 1597573)) (node (lf 3422904355) (lf 1080947480969691160) (lf 3422904355) (lf 3422904355)) (node (lf 5436399685) (lf 131948912394330) (lf 5436399685) (lf 5436399685)) (node (lf 59930564976683) (lf 1071931485487497224) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 6346382602072256233604) (lf 1035922481624170540) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 96218878664867) (lf 7822230229749414133804) (lf 96218878664867) (lf 96218878664867)) (node (lf 6375989323) (lf 1130507970007253012) (lf 6375989323) (lf 6375989323)) (node (lf 2056403) (lf 1071933684510752780) (lf 2056403) (lf 2056403))) (node (node (lf 117108525703317) (lf 1008911878976176192) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030849709) (lf 918833287144243252) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076798002144061571222) (lf 1130534359494672422) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195173) (lf 7231979443291280621590) (lf 3195173) (lf 3195173))) (node (node (lf 85232590957989897410068490) (lf 126450951569415) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 95507501207548606221221916) (lf 8486457142587358347328) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 53332287299617) (lf 5534689829625983565832) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490133) (lf 8191327236412815376420) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1409392645) (lf 1008889885857349639) (lf 1409392645) (lf 1409392645)) (node (lf 1315079680977813508) (lf 7084360458003596869660) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 7047159889) (lf 138000521404464) (lf 7047159889) (lf 7047159889)) (node (lf 16175177933) (lf 7453151215494289850380) (lf 16175177933) (lf 16175177933))) (node (node (lf 927837190414745734) (lf 963869285364187188) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 90673421238059478307651620) (lf 94566053527596) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6510223377) (lf 1130522263792844822) (lf 6510223377) (lf 6510223377)) (node (lf 1941725) (lf 7453205263087864905748) (lf 1941725) (lf 1941725))) (node (node (lf 118207768879251) (lf 112159515033676) (lf 118207768879251) (lf 118207768879251)) (node (lf 434227) (lf 1080962874132348980) (lf 434227) (lf 434227)) (node (lf 66526963769429) (lf 1130525564072607792) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522861) (lf 909809593470238742) (lf 3522861) (lf 3522861))) (node (node (lf 88521223397517) (lf 702645108646051864) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356260913) (lf 8855473088855513284672) (lf 35738356260913) (lf 35738356260913)) (node (lf 1859779) (lf 7305586267904576503816) (lf 1859779) (lf 1859779)) (node (lf 3440993) (lf 8191246172719034187814) (lf 3440993) (lf 3440993)))) (node (node (node (lf 319495) (lf 864776899422322716) (lf 319495) (lf 319495)) (node (lf 12148056197) (lf 1080949679992553500) (lf 12148056197) (lf 12148056197)) (node (lf 113813212455107) (lf 1130507969201946632) (lf 113813212455107) (lf 113813212455107)) (node (lf 131957436235950) (lf 6272586616372495335436) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 11879456905) (lf 105557411708935) (lf 11879456905) (lf 11879456905)) (node (lf 3288719403) (lf 8855392013067104190508) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530389) (lf 1130525562596212762) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178761) (lf 972858889278717972) (lf 3178761) (lf 3178761))) (node (node (lf 1677893641) (lf 116557561659476) (lf 1677893641) (lf 1677893641)) (node (lf 319511) (lf 1008911876090232890) (lf 319511) (lf 319511)) (node (lf 123159866687640) (lf 1130525565414785092) (lf 123159866687640) (lf 123159866687640)) (node (lf 3277113) (lf 8781415875692177211418) (lf 3277113) (lf 3277113))) (node (node (lf 4228112407) (lf 7896017195049270280216) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 8855473095452583051340) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616103) (lf 7305649318299359805448) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408241) (lf 8191264189316566958122) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1269899) (lf 85771236081692) (lf 1269899) (lf 1269899)) (node (lf 15637717129) (lf 963856090218020892) (lf 15637717129) (lf 15637717129)) (node (lf 121509793849541) (lf 855760902866583564) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192074417) (lf 747674509326467084) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7748434236364146507923) (lf 9329000506) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452267) (lf 98962086772788) (lf 16040452267) (lf 16040452267)) (node (lf 12617996333166656897094) (lf 1130512369127571492) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3162391) (lf 8191075027137100775446) (lf 3162391) (lf 3162391))) (node (node (lf 720660063086346376) (lf 7114276871) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 32439015923739) (lf 131948912263226) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 138004279394384) (lf 1826911) (lf 1826911)) (node (lf 3457353) (lf 7453250305681208459296) (lf 3457353) (lf 3457353))) (node (node (lf 106113677893777) (lf 8855355973274968883224) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111747289221) (lf 117654858448982) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805189808295) (lf 7969849198544423469064) (lf 135805189808295) (lf 135805189808295)) (node (lf 3187075) (lf 972881979022901310) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286727) (lf 3441021) (lf 8781650082664010203198) (lf 286727)) (node (lf 123708011454617) (lf 8855392002071987912728) (lf 123708011454617) (lf 123708011454617)) (node (lf 6912925767) (lf 1008923972329013334) (lf 6912925767) (lf 6912925767)) (node (lf 9076870068535266164902) (lf 7969876220142187741192) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42333143932933) (lf 864785690750451719) (lf 42333143932933) (lf 42333143932933)) (node (lf 127555161342088) (lf 1008892085552283676) (lf 127555161342088) (lf 127555161342088)) (node (lf 990904631520952460) (lf 137998105182220) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507124957360) (lf 8560081960708442816524) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 46732801187861) (lf 8053538827) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 7527136372163099492404) (lf 1450033) (lf 1450033)) (node (lf 135804653084887) (lf 1130534359360454692) (lf 135804653084887) (lf 135804653084887)) (node (lf 3277083) (lf 7305658333195195957270) (lf 3277083) (lf 3277083))) (node (node (lf 972865490711117960) (lf 9329115226) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 11584834533905444192282) (lf 126451891093562) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6376087583) (lf 1130534363252768862) (lf 6376087583) (lf 6376087583)) (node (lf 3293515) (lf 8781505950983259668512) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1204363) (lf 810731504870522904) (lf 999910174259544138) (lf 1204363)) (node (lf 15235063971) (lf 7084324429206577840156) (lf 15235063971) (lf 15235063971)) (node (lf 7047094343) (lf 123153356243040) (lf 7047094343) (lf 7047094343)) (node (lf 13355938164705535475754) (lf 8781650052977196253192) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 253969) (lf 94567060668460) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 8855247897879028072492) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 1130488178931875862) (lf 13893198023) (lf 13893198023)) (node (lf 1126035161941164210) (lf 675621313334919188) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 117110136348821) (lf 105560230330379) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879686289) (lf 954862084163272756) (lf 11879686289) (lf 11879686289)) (node (lf 53332287348821) (lf 1130514568553513002) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162407) (lf 8191210135125922136086) (lf 3162407) (lf 3162407))) (node (node (lf 18143888236565) (lf 131948912394247) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228341807) (lf 8265105220901695832128) (lf 4228341807) (lf 4228341807)) (node (lf 123710025212065) (lf 7231790284410349322248) (lf 123710025212065) (lf 123710025212065)) (node (lf 3359067) (lf 7969759143044550311974) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10000343173) (lf 83569997447179) (lf 10000343173) (lf 10000343173)) (node (lf 11611185315) (lf 8486313007608072929308) (lf 11611185315) (lf 11611185315)) (node (lf 12101532535097922191368) (lf 16845283408) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 1957999) (lf 8781316788803793485836) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 1035926879402246196) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292621) (lf 8265006130714777223212) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 1130494776270176282) (lf 6107619411) (lf 6107619411)) (node (lf 25636356158) (lf 8191120062033862934548) (lf 25636356158) (lf 25636356158))) (node (node (lf 1253401) (lf 963886877550231636) (lf 1253401) (lf 1253401)) (node (lf 98968060313746) (lf 1008905280631341108) (lf 98968060313746) (lf 98968060313746)) (node (lf 8120967257) (lf 1130514569895690302) (lf 8120967257) (lf 8120967257)) (node (lf 3326257) (lf 8560262110191096102934) (lf 3326257) (lf 3326257))) (node (node (lf 990879889489084564) (lf 6641602569237720039448) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11806208975238779502624) (lf 8855392030659290234956) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15235326117) (lf 7010456377123196321800) (lf 15235326117) (lf 15235326117)) (node (lf 3457383) (lf 7453277332776530870314) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1630343) (lf 963856091224653852) (lf 1630343) (lf 1630343)) (node (lf 15503515811) (lf 8486367050803601473564) (lf 15503515811) (lf 15503515811)) (node (lf 113263322349706) (lf 1130525561388253192) (lf 113263322349706) (lf 113263322349706)) (node (lf 1974385) (lf 6272613637970259607564) (lf 1974385) (lf 1974385))) (node (node (lf 1812127763) (lf 116557561364538) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 94566053789740) (lf 4228243499) (lf 4228243499)) (node (lf 121510330671253) (lf 1130507970812559392) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178765) (lf 6125012669280108625942) (lf 3178765) (lf 3178765))) (node (node (lf 5972893705) (lf 117654858416139) (lf 5972893705) (lf 5972893705)) (node (lf 434201) (lf 1008918473160097850) (lf 434201) (lf 434201)) (node (lf 50033349713947) (lf 1130525565549002822) (lf 50033349713947) (lf 50033349713947)) (node (lf 3506491) (lf 8781505947684724785178) (lf 3506491) (lf 3506491))) (node (node (lf 53328528777241) (lf 8855247886883911794712) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161600707) (lf 8265105231896812109908) (lf 14161600707) (lf 14161600707)) (node (lf 13208364209916567371814) (lf 7305658325498614562824) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3391859) (lf 7969849220534656024624) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548883) (lf 3359103) (lf 8560181070686570725444) (lf 548883)) (node (lf 1008911880453062808) (lf 963853891194765336) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 127008023044291) (lf 1080981566367072342) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584161895) (lf 7969885227341442498568) (lf 7584161895) (lf 7584161895))) (node (node (lf 81000834017446539126980612) (lf 954857688062918700) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827831877675) (lf 8855473069064303984668) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062970472097415308) (lf 1130485979774369812) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 679987) (lf 891789697402585100) (lf 679987) (lf 679987))) (node (node (lf 99516071190675) (lf 954868683179196480) (lf 99516071190675) (lf 99516071190675)) (node (lf 11215908654132681342992) (lf 8265006135112823734324) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 135804250415255) (lf 1130511269750145062) (lf 135804250415255) (lf 135804250415255)) (node (lf 3522845) (lf 8191102048734865047574) (lf 3522845) (lf 3522845))) (node (node (lf 50031738724379) (lf 123152416636939) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124061) (lf 7822338327135587500096) (lf 4094124061) (lf 4094124061)) (node (lf 15034212566) (lf 6124949611188743929864) (lf 15034212566) (lf 15034212566)) (node (lf 3440973) (lf 7010555471708161441828) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1597587) (lf 864774700399067160) (lf 999917870841004112) (lf 1597587)) (node (lf 12013887651) (lf 774704903854850076) (lf 12013887651) (lf 12013887651)) (node (lf 7047012361) (lf 1080990362460094566) (lf 7047012361) (lf 7047012361)) (node (lf 7584194667) (lf 6051198665889813790732) (lf 7584194667) (lf 7584194667))) (node (node (lf 1433745) (lf 864790088797028363) (lf 1433745) (lf 1433745)) (node (lf 59926672416811) (lf 954857684640153644) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040714439) (lf 1130496975025029142) (lf 16040714439) (lf 16040714439)) (node (lf 16577781975) (lf 7010456383720266088468) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822230220957885309074) (lf 105562176946240) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 132503030833297) (lf 8265105214304626065460) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510288983) (lf 1130531061228175402) (lf 6510288983) (lf 6510288983)) (node (lf 3162411) (lf 7453367393773962166294) (lf 3162411) (lf 3162411))) (node (node (lf 33537319477269) (lf 8053932043) (lf 33537319477269) (lf 33537319477269)) (node (lf 516127) (lf 1035933474257322048) (lf 516127) (lf 516127)) (node (lf 1013431976714764448) (lf 7969660047360073564168) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3490139) (lf 7969849215037097885734) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074117765) (lf 83571944390680) (lf 11074117765) (lf 11074117765)) (node (lf 1417381) (lf 864776894657544220) (lf 1417381) (lf 1417381)) (node (lf 58829979623499) (lf 1130485978969063432) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960551) (lf 6272568601973985820684) (lf 7449960551) (lf 7449960551))) (node (node (lf 3288604689) (lf 98965375500340) (lf 3288604689) (lf 3288604689)) (node (lf 130303739076749) (lf 8265060173910305767468) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134467) (lf 855768599447978010) (lf 14430134467) (lf 14430134467)) (node (lf 3219847) (lf 882786896194338836) (lf 3219847) (lf 3219847))) (node (node (lf 18143619768329) (lf 1035944469373550603) (lf 18143619768329) (lf 18143619768329)) (node (lf 99517816152213) (lf 1080962874132480052) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622509781) (lf 1130525565012131902) (lf 123709622509781) (lf 123709622509781)) (node (lf 3473717) (lf 7453205266386399789082) (lf 3473717) (lf 3473717))) (node (node (lf 2214846491) (lf 7895981166252251250712) (lf 2214846491) (lf 2214846491)) (node (lf 12953567392) (lf 8855401037858544992332) (lf 12953567392) (lf 12953567392)) (node (lf 129757943185572) (lf 7010483398720960593928) (lf 129757943185572) (lf 129757943185572)) (node (lf 3441003) (lf 855777393057972266) (lf 3441003) (lf 3441003)))) (node (node (node (lf 684626317392527492) (lf 1035913683047514123) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11208532105) (lf 8265060165114212745244) (lf 11208532105) (lf 11208532105)) (node (lf 44535388921869) (lf 1130485979237498892) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856913457) (lf 720652911562194956) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10403094675) (lf 9328869434) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 1035922480349102124) (lf 7449600047) (lf 7449600047)) (node (lf 990909030104334484) (lf 1130525562998865952) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3211535) (lf 7969687076654419230742) (lf 3211535) (lf 3211535))) (node (node (lf 88520954929289) (lf 117655797940235) (lf 88520954929289) (lf 88520954929289)) (node (lf 991257) (lf 1008922871206674490) (lf 991257) (lf 991257)) (node (lf 1558295504352788506) (lf 1130522267282505802) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375425) (lf 999883785980477466) (lf 3375425) (lf 3375425))) (node (node (lf 87046200935750735069642768) (lf 83569997725720) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1613893) (lf 1008922871877861460) (lf 1613893) (lf 1613893)) (node (lf 135805324288199) (lf 7010528434717234380808) (lf 135805324288199) (lf 135805324288199)) (node (lf 3252619) (lf 8781532989073698357310) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 972886377069412422) (lf 1138821)) (node (lf 2617548835) (lf 1008889887468552216) (lf 2617548835) (lf 2617548835)) (node (lf 1035945575395639430) (lf 126450951569498) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908967) (lf 972852292208951304) (lf 1908967) (lf 1908967))) (node (node (lf 112710479093893) (lf 94567328858156) (lf 112710479093893) (lf 112710479093893)) (node (lf 90068884478223274941366282) (lf 810742494819418156) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 1130496974890811412) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 8560199054298754662412) (lf 2023635) (lf 2023635))) (node (node (lf 117110136283283) (lf 105562445135936) (lf 117110136283283) (lf 117110136283283)) (node (lf 11216124835161333661712) (lf 864790092555223092) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 135804116066455) (lf 1130522264866586662) (lf 135804116066455) (lf 135804116066455)) (node (lf 3277089) (lf 7453250300183650320406) (lf 3277089) (lf 3277089))) (node (node (lf 85232590831888008332066826) (lf 123154362990688) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094074925) (lf 918839885153534016) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 7453115184498247565320) (lf 1843297) (lf 1843297)) (node (lf 3375445) (lf 7969885242734605287460) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1409359877) (lf 954846693215076376) (lf 1071978764487606352) (lf 1409359877)) (node (lf 10773132750418740527108) (lf 8855211860285916020764) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7047159877) (lf 137999045009434) (lf 7047159877) (lf 7047159877)) (node (lf 7584194605) (lf 7010429357724455305228) (lf 7584194605) (lf 7584194605))) (node (node (lf 1433735) (lf 954862086109429812) (lf 1433735) (lf 1433735)) (node (lf 26941055082509) (lf 1035922479140782124) (lf 26941055082509) (lf 26941055082509)) (node (lf 7583965261) (lf 1130512368188047382) (lf 7583965261) (lf 7583965261)) (node (lf 208914994790460) (lf 7969687075554907602964) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 1237015) (lf 112159514902604) (lf 1237015) (lf 1237015)) (node (lf 132504104607889) (lf 1008905279020679220) (lf 132504104607889) (lf 132504104607889)) (node (lf 5973401625) (lf 1130514568956166192) (lf 5973401625) (lf 5973401625)) (node (lf 3391789) (lf 7969885235038023893014) (lf 3391789) (lf 3391789))) (node (node (lf 10478020865789331144716) (lf 131950724448368) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12886466734) (lf 1008911876761583680) (lf 12886466734) (lf 12886466734)) (node (lf 1859683) (lf 6124994647185017716744) (lf 1859683) (lf 1859683)) (node (lf 3318163) (lf 7305793449980110340134) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 810733703893778460) (lf 13221798021) (lf 13221798021)) (node (lf 99517413499013) (lf 1008892084880883740) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291179273090748661770) (lf 1130494775062216712) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192058063) (lf 675616915288408076) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10805715085) (lf 98965107179572) (lf 10805715085) (lf 10805715085)) (node (lf 1062944631225090188) (lf 918828890037256236) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308436063486623764) (lf 1130514567479771162) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3318163) (lf 8560181044298291658772) (lf 3318163) (lf 3318163))) (node (node (lf 5972893719) (lf 1080980468130512980) (lf 5972893719) (lf 5972893719)) (node (lf 12148048020) (lf 954868679756480570) (lf 12148048020) (lf 12148048020)) (node (lf 123159866687700) (lf 1130512371275055172) (lf 123159866687700) (lf 123159866687700)) (node (lf 3424567) (lf 7010528444612839030810) (lf 3424567) (lf 3424567))) (node (node (lf 2080595991) (lf 7084360455804573614104) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 1080976068271882316) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 7969714090555602108424) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 8781505956480817807402) (lf 3285391) (lf 3285391)))) (node (node (node (lf 352267) (lf 1080949681536499740) (lf 352267) (lf 352267)) (node (lf 15637733513) (lf 8855392004271011168284) (lf 15637733513) (lf 15637733513)) (node (lf 12249124497688531386380) (lf 1130494775330652172) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13577312605488510992432) (lf 738667310071709708) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013723795) (lf 7114014727) (lf 12013723795) (lf 12013723795)) (node (lf 16040468655) (lf 864790088797077556) (lf 16040468655) (lf 16040468655)) (node (lf 52232641470535) (lf 1130496975964553252) (lf 52232641470535) (lf 52232641470535)) (node (lf 3326223) (lf 7231844335302459260950) (lf 3326223) (lf 3326223))) (node (node (lf 119307817394325) (lf 126452897726554) (lf 119307817394325) (lf 119307817394325)) (node (lf 1405189058732654616) (lf 123151745499194) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 14832804045) (lf 138003205521488) (lf 14832804045) (lf 14832804045)) (node (lf 3227975) (lf 8560262112390119358490) (lf 3227975) (lf 3227975))) (node (node (lf 88521223381137) (lf 864774698452910104) (lf 88521223381137) (lf 88521223381137)) (node (lf 13758931139) (lf 1035944470581657684) (lf 13758931139) (lf 13758931139)) (node (lf 127008828350631) (lf 7305766411889671651336) (lf 127008828350631) (lf 127008828350631)) (node (lf 3449251) (lf 8191264200311683235902) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138823) (lf 702645114081869848) (lf 8191327255104513048646) (lf 1138823)) (node (lf 6644129827) (lf 83570937643032) (lf 6644129827) (lf 6644129827)) (node (lf 5973270597) (lf 8053932122) (lf 5973270597) (lf 5973270597)) (node (lf 61030076801099) (lf 8191327221019652587528) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 7526974222789667537028) (lf 94565113888779) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 783720904639398026) (lf 810742496966901804) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731147) (lf 1130512368053829652) (lf 7449731147) (lf 7449731147)) (node (lf 2056371) (lf 8560262104693537964044) (lf 2056371) (lf 2056371))) (node (node (lf 99516071190661) (lf 1035933476472012864) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953460911) (lf 8855355988668131672116) (lf 12953460911) (lf 12953460911)) (node (lf 9076770979996205891734) (lf 1130500274902138922) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227941) (lf 7305766419586253045782) (lf 3227941) (lf 3227941))) (node (node (lf 10470252682) (lf 1080990363735162982) (lf 10470252682) (lf 10470252682)) (node (lf 1564735) (lf 954868681233039424) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 5682263782215928414216) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3539285) (lf 8560262117887677497380) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483134469) (lf 1008889888475185176) (lf 2483134469) (lf 2483134469)) (node (lf 1315079681447600132) (lf 7527082315773431414812) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 5973352457) (lf 138001460928574) (lf 5973352457) (lf 5973352457)) (node (lf 16175177901) (lf 666609716033650700) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187857) (lf 98965106933812) (lf 1187857) (lf 1187857)) (node (lf 90673421238059478307651596) (lf 7527136367765052981292) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 101553901350691461298487312) (lf 1130525562327777302) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16779149532) (lf 7969714097152671875092) (lf 16779149532) (lf 16779149532))) (node (node (lf 83573018345606) (lf 1080976068271767563) (lf 83573018345606) (lf 83573018345606)) (node (lf 3959857203) (lf 98964100300852) (lf 3959857203) (lf 3959857203)) (node (lf 53332287332377) (lf 1130531061630828592) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178801) (lf 972859988790345750) (lf 3178801) (lf 3178801))) (node (node (lf 86322065875085) (lf 7084252369413516525592) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592305) (lf 1035933475465379904) (lf 4362592305) (lf 4362592305)) (node (lf 1859747) (lf 675614716265152520) (lf 1859747) (lf 1859747)) (node (lf 3490145) (lf 1071947978161913894) (lf 3490145) (lf 3490145)))) (node (node (node (lf 581639) (lf 864776899690758172) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 85769960505372) (lf 1368103) (lf 1368103)) (node (lf 927853687049044106) (lf 1130512367248523272) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1080995317645164718) (lf 7010456379322219577356) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 11879587985) (lf 105562176487482) (lf 11879587985) (lf 11879587985)) (node (lf 3288719399) (lf 954857687056285740) (lf 3288719399) (lf 3288719399)) (node (lf 117112149942421) (lf 1130534358689366042) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211529) (lf 999880487445594132) (lf 3211529) (lf 3211529))) (node (node (lf 48929945329673) (lf 117656804606038) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228276263) (lf 105560230330426) (lf 4228276263) (lf 4228276263)) (node (lf 123159866671256) (lf 1130534361507938372) (lf 123159866671256) (lf 123159866671256)) (node (lf 3359035) (lf 7305766421785276301338) (lf 3359035) (lf 3359035))) (node (node (lf 6375596055) (lf 810731501850624024) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 1035940072535146572) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 738665111048454152) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457393) (lf 999892582073499690) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1400971) (lf 810742494416699399) (lf 1400971) (lf 1400971)) (node (lf 15637815433) (lf 1008892084881145884) (lf 15637815433) (lf 15637815433)) (node (lf 112713566560397) (lf 1130507969470382092) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057856689) (lf 7453250294686092181516) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1220629) (lf 131950455947322) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 1008905279020417076) (lf 12819226791) (lf 12819226791)) (node (lf 12617996333166656897046) (lf 1130514568150859812) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3227927) (lf 8560009908611962896406) (lf 3227927) (lf 3227927))) (node (node (lf 7969714099905612644488) (lf 9329000538) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11584834534455804051498) (lf 8053801018) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 53332690034775) (lf 138004682096720) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490121) (lf 7969786161343779700768) (lf 3490121) (lf 3490121))) (node (node (lf 123705863938193) (lf 918817894920978456) (lf 123705863938193) (lf 123705863938193)) (node (lf 13758931077) (lf 1080981565830021206) (lf 13758931077) (lf 13758931077)) (node (lf 9076870068535266394310) (lf 8781505937789120135176) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3219847) (lf 1071961172301447230) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p34346 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33e405483b9016602ec8718ce5224e32c488881df21f634f4898c2010b21449e10d82ed00ba436c8978ccd1a6a076c2f18d3d04c6449c69c50e3839e074466690e3196144be86d8ccd03b634f469dc5130b2933e6867821b00e60bb402e86ed0dde1bc436586cf0da61b74398872b04c617742f18d3f1a6a426469b8621052e0acc67c827d18b60d7401a806b1962051c0b381430a1a34ea896cc7b018e34e2895c04b00dd44a624f84a31a6e426469a512780e6126439486cf0f06449425484ad1a6e34d4310846f07ae115a892c5910b2a16a42898d3b084a34d2891caed0c9e2bc2890c05b006a03040a990dca11b011c846400780ee0ab40628006a23f42646b3511d99aa426466b511b81160c3c37491198ffe1d0288bc0cf078a43823a2c6ff0fde1bc236bc6d70e89001e171830f21c21cfc003805b00be1b2c6578cb70e5e426414b86211971445603a80771995444e06980cb18c5444666681d71961435603d81c121a9443e3fe86fca1bb01ac05490dd0db9194e32980a8a21b1f5c383418b81ae4332004c0090316350417a83250769062e0c580090d720c1c169910b85f60ee2884c2df00ba441e870910587760eca87fc2ff07711e160de90fa83171e1400482cb1a82062c63580cb00b243fc67982c91a620b7415383b3219e0ee41dd82ff1a3a0c3c3a186d30dc20d746609105027e03b4652803702ba01aa882c059028e05a403580371949062e87f8cf30f0a013c0c5826f1a3a44040b7835d19814406030806ea1ff078c87c47278ffa1c9a872c7ff0e051e1600486d505ea0ed400483250dab1ae416a82d900fe0bec36a418b80121ae405580af076a0cac0c582d505b21b5611182a48317002405783b50656035c1e94009a1ce34c40c590f9220635041568c8d01ae439c69890f9220635040c582ad191a01ec1548d07009e433c04e81c1194a06f466f86d5034a002236ac04f028e05740378c6a8013002487f8cc0801344040c590e71a6243e48818d41055a323403d82a91a0e013c04e80a1001216346ba85651b0e35fc36a85091b0610942898d6a8dab16542c780bb04020ed2004cd41055a32340048d750b1b426423f8d6b1abe10746bf419b8ffe1bba004cd41055a32340e08ca501ca11a416e807b00ee1ae46bf8685092600248728d870b1a1e1436a870703360a3c5088c1d03f20c2c5d8458d80ee116422a828f07ae27b46b581fb0b1900260cb87030e0e1b3c36a86ef0f0a02a40048454a2070bd41e483b4a20343e41d983c91a82034c6bf50ff86ba0ee417f8d1ca1fb437438850fb80fa067a86bd0d7035201ec64650f987660ee417a83d2a1ef1b2c36e806aa1eb03b409f50f38e261ffc37c50e780fe439a878c04521df05bc03750878102421a876c6d70e5943ae40987cd900a1f32874c72d01521b5c37a50e785f60a8286dc07d21c5062e1d983bb077202cc05d82db05fe0bd417d8d1d1a8234c402e821b00ee436c053830f0e7e1b2c397829521ca361c2c890e719be06440e7818b19e6080451750e7833e068c10080f519e6074466050e583be076c6608cdf21c703d40d150db8776436c6bf50e1861e437e054873f21bb1ff437650db81a60c3c39f86cb0dda02a4249849521a1436613d83d2a1af06940d381a9194a323486ac04d0139434e250849d21a335ac84c8d74a19f02dc1dc47df815e0ee236cc6d90fbd43361e983b4a1971b14828d0510d6543261298350a18f01f40d150c58d3a1a4c20a8417095a1472861c3030769428e2a384bb0c26428a860c57709d142fe115822d0d4d024e2bd80928db71b6c3fd50bd8c221aca85dc18f036542e631686be8e971fcc402874aa167078c1e945a38d6e168c8598802a16f049c275475590221d5285ac59f0f3242ce40287baa16313242a8874d8af2047427542278d6e089c3a650af82460d4a3f4c7e90d211c2e385879b8fee1e6a856c7af0f821d9a855c7970f4f20443d350a9840216d219bc7f70e990c8e19b83230179024e0fe80930391429e2bb864107f61212852c6c30cea203c40887daa1471acc2cf90a18fea1fdc3de509f8d5614a426184d4a13b00640178402a1370bec14f445f87ca117a84cc081094e0f94233509782d203b40955095a12a385c2138e0ea12b424470d842b1c19424e18987270ffa1cfa2c6c4ad0a261632848c43d084a384a847c067082a1abc209508d80c2036c0ba806e8bdf17a42f786a6a11702d405c8032844f1fdc4034225844a089c353508980ce129c20950878952119a842c0db02de082a841c6810d120bdc25880bca10315cc245507f8d2a1a8428e507d892612fa83dc0db02de083283cc0db00c205ee0bd806ea0ef05dc2af50758ae6123a839c0ad0421148606f833888bf0204253845e8a37148434b851aa0e331842b28c66a0df094c2ea506d80ce0f7420a506b899e1344352906986a2419e12e8249006541962bd86bea0c7113c31890618ad2417e35b87a720bb2044400505b85fa0a8282cc631089e18a215ec2bd20af1adc39c87e1101141562b986bea0a7113c2b750518fe2413e408880ea09b132c2668032a097412c3198253169d412e1278253154d41261a083a107120dfa823c22905f209aa822c57f2087131c2b450418c6a11d281fc5350a8e2e9a81ecbab0a5e2eea359c6a90d6540ee25b84bb17b5) (ReplayFast.packedGroup 6 0x2741008591197e15942c346d58c4201e417191230e51161e34f81f9038228441a983671675029e00482c922520ee417d8781195e188405d83b319f2029c87d878504021b546378591055a32fc2c38ae4814f029c00482c907720bec3c08caf0c420c3424f807919f20b8c35c8ca70d0a32ec33890f08f030d7418645d9855231d2186c009093e01e41648cf905c643fc35c869b0d2630ec656910b1a12188489483b30fbe0ee41dd80bb061a19ac3c0800718ae31dc13e87850d06180468d8cc70cde30ac60e8b89186217642b3837d06f20da4825905c8f03016c06581530152438489086ed054e31dc36590d50dba3254369c03700d519ae0eb81df198e346489890fa861b342435c869f05a633d4140835105522a941b3834b13a205d464a42c9a1fe0b2418643119a26178c6b0430d861a436c00490ff222a1b4c33587810622344c32787d4a19b1ffc374497da1be0c4a3ead0ff19f2454c00490991a22176c68d864d001243fc84c8d11094643e467c82e30d721f54189873f0d96454486647d5a13234441548cf504fa315c397c4291a290c4600490ff21b60c3433587810da6445467c82e300ba1774188909922561f546b98d71055212940ed8cff04fa3184065897c862300242f1821b19f20b8c8829107052e1cbc365873f07660eec18891098ce2358a883c64f0011441600485e30bba35a467c82e30d720aa467e827d0d0a358c88984990ce2193c878c21b00ba30748a786cb0e7e441418a4781998e335c2f1909919a919ae36990db061a43fc00486bb0d7218843358cc70bc633548958cdd0c9a1a1460e85850b02302c612850d0b5919ae00486d30c42127c86d9115061a33e417190ff073e44248838d19225643e468885db07ae346c87882af0cd6454c189873f0d961e048a8845aa2a7034c68a50f1a1b6445431091071a3244ac68885db21f2346c61d8621093e0b8c35c90f122960aac1bc915115721b2c169824b0c9a1cfc5808391062141ee89e907aa2a31bb43978297053208640c88cf5015209f40658c56a213002436990db222a0c3467c839f0bc6442489182af0556452c621912b1891417634886b720ba1f928a7c6ed0e5e02a40c8829aa29b1aa48a5c6c722731adc82e880ea1e31ae4878512f9ac644ac6bc51238436188417182970e5e1b2c39f83b3077619341885109861a00243698621220f1ae42b290f18c9a43368a58c1c900f201c35b46d3a1b64454186800919f20b8c87f8d09199601742f18d25213244ac3698d271a5a127c0ed897d81521bb4365873f07660eec32683148d9f013c04e430da1b6002467c82e321fe448c84c912b061a0b246848d2d1996349c25280790da601748958d2d03b61b3c88346d380c602fc06780cb018a338c62c90f118f11b3e8958d2d0aca076c03c805d21b60a9c36780a9017e032c0628c5918f244f48a146cf854e01e402e86ef0de21b3c36987030f061cac131800d00221f7c1dc819708aa02cc0d284690112028c63c42c980fe0bec15082a50592090414186d500c61ae402280d504fa01bc169816f05f64332186d1232256436c0048cf905c643fc18687d50c421ca4663897d1a311ca603b805d0436438c14b8729133b1ffc398497d801243fc67c9123061a1f54310828b0d72159457282d30496307c1b48b3a8fab01dc895909921b6018c66b8d131ae2076c2529109017e033c06580c519d631848788c82861b01dc895909921b60b8c3ea8671061a25f466b8d131ae2076c02e90e3094a43a24bec6211af2267402e913912f9267624f8d7900ee2674369872b21c634524d3c20107a5267637880a903b633623ead12b21b60b8c897849f0c4219543ea86d30e56267468c805d21c5267635c89a70d0618644ce914d182d269e4d38c1d229b438c89cc565198d44be03b912b2132436c1718cd71a2635c402e90e3094a076c39586d30de202a40698d6ca25712b469d5123a1b6002467c90ff0d721a6c34986092256448c89c912f2297186c341513985c619c48a0830d051e305c03b90f91a2a358c66c90e3094644e4395512fa25e30aa891c6b922560a2c8a290ff0d261a6c30480090d721a14575864b2245452637687fd0dcd44ae89590ff059231646929147885234a28a2c24f05a50b2603f82fb05420b2436a512b80c644ac03f82fb05420a941da86d500360354037816f07a5450e03d8045013945063258b82a27f30645c2818f151d44f603186bb227a01bc0b7816b038d44f635d8045008e072a895cd2500c634a41dc8425083a02bc6958d2302e644aa89dc49f0946358289cc6d3032244ca89bc6d322671bc405442c980f60bec15082c90501449e69786b11a5543e602e805f1a21438e10d826299f333e487180bf224e44cc02290f8a26b0f5c20450f980c643bc87c513398b6033469c5127a1fe449c685512f851e2e12894c3d3076544961eb84fb0811438e67c807b21fe342c00491332216347c1dc80b70176449c10d912905da017486d8ccd21c6098c2eb85e31a6a42648978d370152188437786cf0f0634ec69e856508b60f5420a50e3a1b6333489482ed00ba1cac36986f10152438c0ed8ce51a7a449469c513380ea01dc6668d1f218e0bec896c02d0549449e1ae8cb0a2231e146724cf9801244a487f8d0b05da017436a8c7b21ce01cc68f83b3225a)) (q (ReplayFast.packedGroup 6 0x46dc1708d20a3bb02a437687fd0e7e0f1418a51dba22a332c8ecc21b21d1447624e84a12239475e1bd8b76a3ab475417682ef1a19475668e82eb1aa9447e88f8d7089ef13dc82e51d3854a085413151d186be41728e7c62116f543a68748262a39b1edc3968262a3971b0469851c98c4234828e3c805238b1f9c34851c384360dec1538294a3830eac5ad51bf80b246f601c806aa377175c33251b99a620b1468349638d761a4c34e807700f2338c6938cf9213213ec29185b11a52166c4b150f780b243da8dbc2e705ba34ca8dac5fb0cc946ce3108d70a2af00d401b8c7722ae32528d8c2ef1a6146be1e18314a35b0d6c6a350d3894a434a8d5ccf10cfa33ca87ec0a921fa07ca87bd0f70dd946a669983611961469e17a83b8a34b0e945af419b802602a40cd86cca34719f432e51a185ee19928ced19d19bd0b1611182c4a33f018c2848140a33b0dec69842c780f60b1c150519ba29202a28ccc7ff232f1bbc054519585ee1a028c9cd1f06f634ca8c8c07f23010b1603f82c50545463e37081eca31b131c2bf856aa3170bd41da518980ee0a528c3d0c701de07320afc15f02aa323a649c8130ec320143b047358fae1cd20cfc07d033e1aec86380ef039a020c86d8c93191e056465451858b02428a367c07b01b20b2c3675183840e16d28c0c22905f20a928bec6b70fe62014401517b873e0f3a36dc6db0f3945c685085a0a2df204c3d4c8050f511fd63fb87f48deb1bd40544cdb99a2436c65947998f4a1f0440c4741900a1e62084c11b06a5029e084818b22d645c486d916f19661d0467381d100b634cc66d86bb0346067c016802f01de07348be8d21014e45ec6aa91810922127c2338d46a3030b7403b9116a2f7339c65986bb0d261a748bd84b1095e35246a785b11a8a148c2cd84fb180545ee35c86610cca1ca630c8688814f34cc69082dd00ee033c66d80bb08ce351c8bd83011a1a1ca410d85d7052e196c3988667014d45ee6998d2105ba01dc8bd8d54a2fb436c65981d100b61be4152809b01760b6c17e84631aaa351c03c917b893e445a3a0ccdb22de45ec69981a3033e1e1401680ef034a31fc64e8073018a00f404586e90ffe1d048be82a505b60bf41898d5522ff19c46a4517d8d3e1ae416a8ac906a60d94552517b9a660eec1e881a3033e1e1401680ef034a31fc64e8073018a00f404586e90ffe1d0418782db05ba0a94690516f874a45ba8b8d16b19a20e948b58cd1031645be1e690e6a2c719c45c4516195720e8c56450e787562d7a66dc6b900fe01ec16a88a0831704248b5818a993345541da418b993233441d5818a9933436c0c5869b0d720eac659835d22c634320c5c69f15720c9418c8b5f076a062c86d83a519660d741b28d0d160209b41a8418b874a3342084d16b0316042464c8cd111fa0a9c1d28b5f063e0a84665916106b233148b88cc6993332645af836d1715326634f88fd079e068c0cf80ef03f20d4c4f783671601062e084818b19320a9c37c83cd16be0e946998d21078a0ab48b78ce6993304240c58cd1199a0f341df8b5e83170a9c8738c991996333415482ad198a31c40279155076a23f40c5809d07a607e466d89ee9933455447e90db21e2448c0cf83b5196232641e9814d03f227ba66dd0d5192205740b08c5120f2336a8b8c69b0d7208d415485cf04ea33328b6c5830d8d458e136916282130eac8b690db22d632cc8bd9171021145ee8b59179a1b645de1ae8cb2a2d3351c24f8d548df301f48b44109a1b645ac659805b00fa0a9c686917719f609bc110826d18ba0a8c699915902a6348406582ad00d631fc36f91570ffe327437c80e302120d941b48bc2a2ef431c34f823506a245ac0778c9d069645d6589917386da2d428b8d16b00fa0a9c1ae83cf079a343418f826d0f0a0a8467d8c7f056634828b7c78518fd45b61d58cd122d745541dc51698546459e01690c6a2cb0854151515d875645728b1c2750b9d45861cf83cd04da457e1ac8cc6a2bb0e348adc3410701042603e9157193a04240d2819ea2af01f48ab515980fa00d401b8c7f193a455e07781bf0341455618182f5000d454e1a083ab0701435606b90d49927053c0a58c930f0a31b2400c8010d6d203e408880f0d8d4546665862119ad41c68388c50a29f1ae425886890cc144c634d86930cca198430c8604a25312c42c85123860e001c890c3030771444e1eb8012a20f128424e817aa20b03548a150f181de431a572cae521e231b40d38c70a1e306b40d48c9095cb324c66181ab18e5176657285d918f133e669390991a4933d63f7872a996b032c0628c4a95cb0adc1568cf68dc31c543f786e08da70174369466b8c42344a164c49f094605ee68990991a21001e87f800919f20b24003817b0cd6344a365c4f309f6165468c466ba13234442518cad00b6454c171912907660ee41dd80bb05f619ac684807701521bb468a86cb0ce21cfc18a417b8592433c89487df077202cc05d8ae52132119c00e83df06ba32dc65a8423083e313c0bd8cbc9877034c0544ae58592001c1ae8cb88fab192c18a475f90221d7a3c0c5dd0bc635a236ad0991ac5161e06780cb18a50c3639880a7a2320c4a003c30d0012127c1648cf922520ecc3ef83b9077602cc05d82fb0f0232bc31080a7000e31bc3c28ca70daa0a9c1548cab009e) (q (ReplayFast.packedGroup 6 0xae60c982af1b0e127c03a805903b20bbc05486ef0ffe1c0c398878305724644696862106f647bc14d800d03290ae60c982af1b0e127c03a81d900b20bbc05486ef0ffe1cc468c82b91a5a18841bd821b05350ae61578d190326361c24f807503b2016417780a90ace1ca469e82b90ce235e21afc61f20b90ae603f82ef01521bb43fe873f18920c544be83bd054e0a8c10a822321d2340c2f0835f05724172394c07f0dde1ffc36686ed0ffa1b9c157807500b20bc416382a1054a32241538215006a1136394808b089a06360c68012897f43fc6a442af83260abc25f8d0721fe489a2c6c2751af912fe1578193227e474425f80cb019a352417a8d38897f064c15784bf227e47446aa80810176119c1ef82db2132076c03a858d05ea48ac89b8d0f8bc6108c687458d8b1a47d28e8c0810176119c1ef909923a148663608d7ea27f44fc90c92318192032c0668d491a7248be8818ceca433064c89f82af2132486491591f3885247ca915c0071a8948660c990d300ea076c25f913f1aaa0ba402c80a90dda1ff438882af23e642642c084291a8a0ed488183bb19d2058c0f951f38772352289fc193055e341e3608d069a870f7c06c848e9a0f42646b58563885235fa25fc563097e464487f8d20897f158c157808123e612fc05d82fb08ce47d41ef858d8846350a25fd1f30326158c6aa82af0102341c15084bf23aa0b8c17683b5064a342a25fc081054a00c4232846905420a9c34990990d36182486981db00ea016435c80a90dda1ff437387950e521634163809b0d0a160490c913f097e34542f18d62a433192c3269141031e2a326aac0091aa947ce2b18d2107720abc04080bb08ce0f7c8f945638ac602ec0c982af2132020423383df23a31b048e5cd6b0846357a2b1c1931a0e158c8c891ca9a0f032c06080cd1a5234e41638c868ac7064c1cf91d5055e434c0ed807500b202a437687fd0dce1b042b14729806a023a2c6cc87085232022b1c08100ea34c415082a5054e00c411184651a0e11a42c68039011e3232157c5650e52158c2b28193055d357613a85fe8e53064c2b282af2431158e8aa8d46855f1b046ba42ab86b2344a0c9c5630326020484c84ab08ce359c1ef84231ab9064e2b18d710ace31240c9807500b235e406684930e5202ec16d82f706020c0c17e8d3d1a32353c696821b03b243a405485d70dde196c3ff86670e6225f414d82af0556188c8e847298ac635e491787291a5a48c40ec922aa46319942eb85631ae2124c066807500b210a46b391b51a320b948ec47298cc2199435c807f05420a9401180bd065e1ca2917c5631af212bc2148d66a26f01642509137245d31ee06580c118f548be02c872b0846438c68751f38aca33e42118d22a2270aac82e4563a2260c0c2b19226988b10a46a44563a2260c0417b82db017602cc2b1856503b6064c03a91f3188a489684c846707be48942149229886a355a912cd63242b108c6ac4c4580b231146b68d371a26033424b821b015243a437686ef0bae1ff43ff865b0e7e1cc43338313053618cc15585b923a147ce88982fd0aca47ca889c6bb0d724894330866522260204231921508cd444e8899228a45b166c4785225a22615942559218a44710bc69751138d761ae48898081095648942315215804a0f7c91180bca227444c2b292011ada48542148d61236a487e1b08d12a3c3320c16a82ad23c1444e03186bb0d72444c173921f010212ac2318467017a198433283df2447488c247521f8aca076c03a80591ada033424b80a90de21fbc395921f0cca175c2148d61236a438c689521f8aca48566b684af08523582889c56503b601d4889922123e7485467c51139a4e01fc8c082a52426085490f41938322064c8f9922d0606444c6a7522da22648ae1dc8d4ea453159490cc3b91a8d47ce8f992190606489e6a4842923e9486635c9219010212ac23186bb244b119c1ef848f004a198433280bd244703643945219a3e6159490c511380ea0dec696807f23020bf491082a51a3235c410a822305d6340c01c8d7900b2033424990e90152175c37786650ffe12bc36691131acd48668908d46a3e715940c8807506f648648f9807f23020bf41528215243e488603f82fd054a00c42558466a43f01646b08d6d1a2612bc066849705d64876332921b8bae43a290cc37b2429485e17e8d28a42b159490980810956119c01884291a520bf41525213885235b2908d1b51ac5483e6c384fb198148368e58d2ca41735d4904c6c11ae1481e6608d5501ce0dec0ce5205996632e4229845aa3671b048d9520399e6355486b837b054e067400682948def1bdc05451ef86f618842b2856708a60a6414d845718920e6c8f75201997e159465c51ff9b0e159486851fd9982127c65c51fba32234948da91f6a3f347e417382e91a8a46d46aa51f9a322348469291b523611b463f786d0a3ef33e424f8d30a3e346c48f851f59a8a353c84c85651a8d47ce67c85651a5947c669082e91aa946f667181a7192d34160a5813a99e310bc02c826d04ea34148de8cf0a3df087c10e91ed8c7241728f5c0a722a2337a22dc62108b546c617391b0a3d30e6c82e445385ce0dec0078011033a114c14d51e78d8234f28f2d0991ae146f60b191bca27744ec6b5849b1ae9478e37680a8a3c30f0c1bd8aaaa3bf) (ReplayFast.packedGroup 6 0x2da2001c193000602fc06580c1019a34e4643807b0b1a472c8ec857d1a1e0d8468a51cb895a358a2c6c1930006032406080cd190e01ec0658d3923760dec05f858d0b2247648e5846319da11fc2d48d5aa3b3019417980bc8b1b064c254858ca397101467e85e19ada35fc31085e0a377321c15c8d28a36b34c415c8c8c99fb1a6c3498cfc8b1b000c06680c10196064c25882af1ada34e464382b91a520dec31085e10196033469c842f0b19087638187310f0608722f0c4050d361a4c2f08d149adf1ae424c8d0721a1359604084a908ce0f7c90a4d5b885a108c6ad40038326000c2548081244927be040846707be009423186b905e602f406c9074843f10fc6b240038326087c2488d6f00063584895856711f235d424c8d6c91f30c048da4567a43e32e2001c1930006087c6b7849106f6127c24984510ace35fc18092108acf23f447c84910b2216544f78cf90ace451e1b08d1c93df0e7c2be8d630a0a0e945af83d1040e27bc68781551aed43161e18b5e99f31a6c34982f70cc2199463a8cf89adf126c909421f80060b9c0ec819300ea016405486ef0de21ffc3f787030e621e0c37f821f218a08746b0912b095a32e42ca80e709e6141409d81551add431610f800305ce01d40ec805901521bc43f786ff03260a64884912f062643141b08d61225632e2897c3010cca35a42f6914ea2130a642ca84f300b235ac2b3850501ce04ec0aa8d829ad30bcc90891b50cc219f42208d68a18b064c14c85910b2e000c173807503b2016405486f10fde1bfc37787ff0e621bb43fe879506f615f4189821b0536113c1b085670e5e196c333907d1a1f44bc65d472f80b2486a2b3cd6b22563302182c05924390a6625684b11ad5087e00182e700ea076402c80a90dde1ffc38187310f060c14909821d86f60b9c0ec80750ace114c3108457053623f414c84690c72003410c821f043a0a9c0ca81a50736022482e8c351872013c052456386224762182c1930d721cbc18285631aea12c4683c3010cc219942f686888ac7341c1808562860b1cbc155800305ce01d40ec805901521bc43f787770dde1ffc39887030dda1ff439f828b073e064c2298429055e0b242ca8591060a13cc204842d0bae196c3338d391aee16a48d78cec8e5f1cbc17992131a0f000c173807503b2016405486f10fde1ddc37787ff0e621c0c0c9845308520b22397c40503261a6c349872f1aea12c467ec2f70cc2199467cc67d0c091cbe00182e700ea076402c80a90de21fbc3bb86ef0ffe1cc4381819308a610a416482f71afd0b2602c82af0b2a13cc20485d70cca35fa157c4b11afd000e0ec819300ea000c22580810952119c1ef82af0592488439790d109321b52397d0990946472a157c4a90b2a13cc040846707be0f54012803121320e7c02c82c92302488415291d505e202a437887ef0eee472c39782af1a211cbe02c8d0f08110b26225914719f1000e0c991bb2466000c251913b23ee44ac03f918123fa08ee1b082c8800748cc17781d9032601d402c80a90de21fbc37f800323220634692912b095a32bc2ca80e709e6141409d81551a5506368c89146800748cc17781d9032648d40c6800303260764177807500b202a437887ef0dfe08ec189c0591a2244ac2568cad0b2a039c27985050276055468b423b80fe0bbc02c80a90dda1ff439f839f047602dc05d8595055e44ac28291a906261c6e15182a7074a0c3a189c6f10fde1cac02c8031042a098c2eb90c4855f01fc37687fd0e7e1b7469a82af054e0a8c016822319fa0d848df8cb7028e04fa157c2ef22120c4a11dc07f0d761ae415082a5054e008c10a822305b208ec25685950b2202f428280d70b6908ee37687fd0e3633f401c823a800701fc177807503b2016405486f10fde1cac3bb86ed0ffa1b74202872f1a260c4413182150022000c1b082a5081201ac65c80b709e60aba397c0750e5e11361eb807f00b202a437887ef0eee178c20484f30b2a02ec152821521d1063603f807500b202a40c982f1058a0ae415082a5054e008c10a818d18ea11346b04c758d7612b42ca8591017a141406f85b4889b1bbc3ff86cd0dda1ff4373807500b233f464080390899063603a805901521bbc3ff86cd0dda1ff43738c750072341c6898c7707ae0632683c0591a0d31d637787ff0d9a1bb43fe86e700ea016467f8c7507ae00d40c6c18d011548d668491471a4a44ac89b5233832646ec698807f230234742b18d6b2256489e1b08cc0a4471bb43fe86dd1a6201fc8c08d1d23720bc48df82a5028e008c0168361027e33028ddc4b12376464418091b50cca34942f69222a37712c48e891ef2376489c915d22b1ac2124c6b1522b893612546b651ef85c20bac68551bba3a212c40ec807500b202a437887ef0eee1cac8f7922b1a4a474c17e91baa45712c4913d12b227e485e35c82fd0cc219942f58688a3a701646888d2500fe0bf48e951ef89621654279805924260f5c20485d70852485c33251d1896216542c886bb0d361a4c17b86610cca19f43028067225614142da80df017a01fc89fcd09226f0d846574d078bc643a2157c1470285064e1578193189342646b384291af1064e1578193019a35e2394cd191b0e1a6c3498d670bc31824163c5e317050ae617882c683270abc6b882b91a9e064c1ded1a7000d)))) (q (q (ReplayFast.packedGroup 6 0x42646a386211b022dec22c83d907b60df41bc846d20b92b8e002919112f647c403a8059015210a400186b923ae1b04571837b16f61884325864f16fa2de434085f11ace12a46b04ae39a5a12b4692497b800a4644001807500b212c425584af047610a46a28c431a4a35844bbc37b05ce2dec054861d0c461bbc3ff87030e6206640ce800d01d603a48f48294847707640ed8d4e800b469c002823b1a911d1e03f91c912fd0c166aa8d0d0d361a4c20285e30c1225dc4bd8c1716f202f432582f11832348418e828f15c508ee0028003060a12445d787472386358c84c912b23fa08ec6bf51c3894635fa5d7cbaf21a6361c251849f23ca470a5d7c49119fa42646bc849d1ad90c160ec8005000601d402c8305175e1d1c8ea80a90de21fbc3bb86ff1afe47cc1898305000a2ebc0ec807500b2000c3a391d501521bc43f787771afe47cc2be8d4d86c2343a5d7c0030d361a4c05a80bb095a12c425482af239634546b686090bc6305c5bc86210746192c91a8baf18320cb4150430583b201d40028d4d23a233f417b866100ce482468a8d2905d6086c1824d4d800a35348e8d2191af1355e30e862301d603a48f44d4d817602e40ec8005000601d402c84ab095e35b46bc8d151ac60f5c17580a90dde1bc43ff87ef0e061ddc0089125081232ec21684f31aee064c3bdc171028500462eb85df0cba19f46be4005802200146a68491092a1264249877b21a13536002801100ea01646ab85950ef613cc8ea84291a99355e256821f88523512002c0110006001424884950932124c3a390d0800b0764008800300ea016435d80050b2a16443a391d501521bbc37887ff0fde1c0c39887830dfe10a410f91090626019c84c912b0a0a0d8490285b5246a037c645c07f05e202f210fc595085234441b08cb70a12087a640c08108c51d1e67e82f700ce31d48e883bd86f623ba002c011095a12c48ea800508523442002c07503b2016405486ef0ffe1e0c39886ed0ffa1b9c25484ad017602d40018429053235846ab845908aa18840028c808023000c03a805908520ef48fb8c8b1a9e34346a281db00ce42646a3874723aa355405486ef0ffe1e0c6c083d50022486c20a474785ee198433e8746a3ef125c249911e99170ef4645835923ed46f606f80bc991733f417b86610cca019c84c867d0bae48248de922303b2000c03a805905d602a437787ff0f0611046b98d2f08aa11bc1bd8c8b11de036405e51bda37a488e2208d1aa41301fc15091ed865e02f28dec01103b201d402c82eb21d10ef6214800300ea016405a80bb09220ef46a78c3f1a8a076c84c84af1a8e47546aa80a90dda1bbc3fe87ff0dce1c0c39887831b020014007801107b20f6c0ce8197071e46f4690837d0c420a5c8f68458a37b0ae41508c7f054e11bc0474d8188b61154690846f057231fa1dec4910852000c03a805903b246f48ea80a90dde1ffc3c191c32132475c1de8d8108b648226c0c6c11ae234b422a82b908de32221dec42900b2000c8de849100ea07648ea80a923ae470c37787ff0e0647dc21f800f033a0dec05d80b9016a0d843608cbf1a5a3604152850d077a064a8ebc6ef0ffe1cc438181d900ea4344911845323ad47de68c86c11a39475e37787ff0f061c0c0ec8491016202d4001807521a2488c22a837b08d211ac23781991abe32340d28051013d470e6b386c11ad546f60ec8491017602d403a84ab095e358468882eb01521bb437787fd0ffe1b9c38187310f06355c22a800508a6320669282b905423204153808e9aaf0bac05880b500ea11a4235846f1aae320415c80511a4a470c0504d599a120ae463b4b858d7616c40018d8719e6488c2cd91d6897f31fc15c8d20877b00b40b88140832702e40a281d9017602d403a802d01c203b4152819d032e0dec8de4003800648c41de90ff03250ef61de84bf170a191c0034b85a34e12fe1de8647097e000c6a28d59213245a21dec0031aaa44840c9c0031a9212fc5c28003077a47dc6aa8499245e43fc69982e3032548be1de82f30772000c5c284bf077a47dc6aa849923f2064a8fbc6b9060223e433086651a8a17b41da8cf186661a221dec00319e2355424c83bd1ab347540c9c4bf03262e142ca84f3000601d402c8d4d9a8a44ac2828cb31a9a039c0eb81550e8b02a43a2813a99e3448425f8193170a16540018d450a0a10fc6a6477b8b22165435d8cfd05ee141433085b50cfa440c3a3c4411aa112fe0018429097e10a467880030e8e001c6a44747885233c45c2877b0e8e126c21192130102119c1ef8d588ef7345416f8d388e8f10a46788193170a1654279800300b2352418183b50cc219941dd86670bae47dc69c84090ef60c543b68746a3ef0f541eb92151ad933c62028193170a1644001807500b247dc4f782f3085248749178d55227648cc174923719e202a291bc1cf0772339a678c6ed0ffa1b746785233a3220ee4690522f85e64896330867d243f10bc6be51f7880a2e14001819300ea016467e8d55094610a48fb91f30eee1fbc37880a9039e48749178ce6a43b440c6a451f3a3e60f541eb9213242b020423351f785da34528f9c4a30b2a13cc02c84090bc634525c2c0bb0006064c2568b85077235125c2c0bb000647ca5b5cb690c9a2e225b4d1411709163635d86b9010611bc2458b6b0c9e) (ReplayFast.packedGroup 6 0x2a437687fd0e7e43a410a871a8f87003c22c800500061a4c34d84050c121ae468a86851afe178c5fe8c1888db016405486ed0ffa1cfc3978d070cb5116e0ec8d4888b31164002800f000635241bd83cd074a2d6a22cc17b001e34546948d4905d601fc17e82a103b231020bdc00f000a34e2007c005001e124424a8499092647dc8688d6f224205ec84c912b0ace351a0bdc495092612446b0808108ce0f7c914415586c232e2007c005001e001c00286b9001e1a14214800300ea016422c87e702f646448f8846d03b202a437887ef0dfe116c33886c116fa31241bd81550b29116e007817b232247c403a8059000610a400286b90d0a116423681d901521bbc3ff87830e621c0c0c487c282f71f9c22c80050d72003c34284290006116c5c281d903ae05ec11d4b85801e475422c80050d721a14214800300ea016461c8d551a1a11b43388b8500fe175c4be90e9054e459261cc00f23aa01d402c80a90dda1ff439f8459000a1ae43428003187219c45be8c4787460c5261cc00f000610a400286b90d0a116422d80670fce347421f84351b06357c1ee84130a1a489a3f3c459000a1ae400786850852000c61c919123e211b40ec87e688db35546a28d210ce2426423647e780ea016405486ef0ffe1e0c39887032322001435c800f0d0a10a40018189188e12b43f34c479ad63494338837b16f930e622c80050d72003c34284290006116c256823b000610a400780050d721a1422c845b2132475405d80b500ea016461c8d551a8e19c460e897d0c420a9c1508d209873000c214800f000a1ae4342845b095a02ec05a8c39054231061538c4098871b0468c4c4180ea016461ec3a521c130e603a805901521bbc3ff87830e621c0c00286b9001e1a14214800303121f9e62486c10f874344698919d08a62df425b845488b71a6c3498d6b0c122e1222cc0050d72003c3428429000634cc69a8d4108b601fc8c08d0b08b2479c2ca85132351116600284ad23cd003e8908429000a000c03a8059187a003c8c889ef23be12c425584af0476310c6b08d451a4a02a41bd86ef16f61ffc30e86230e061cc40ce800d01d603a48898294801f10a461e8c47001e07640eb823b1a8a05ee69d8cb2801f10a461e8c47000a000c03a8059001e35146869099242e0b7c6a38d210152086c377872f0ffe199432d87030f0602cc057866712fa0a9c15682a918fe33ec02780a1013a11a40d28459051e0662007c429187a191c002800300ea016435c82e101521bbc3ff87030e62003c344860b02f60dec5bd819d086a003407580e9052a0aa46918b790b7217943e188050fce1a4461c85cb1881348e2f5872f1a2105ee00286b9001e1a2403a8059085230f417080a90de21fbc3958c4702f6349403385eb086a10541ee8d2282f70bf490b86650bae474a007c07500b210a461e82e101521bbc3ff87830e06311c001865b1a5e0dec0ce8b7d001e003425b872f08aa05ea697c429187a311c32d85d70cc20bf403a805901521bc43f7872b23a617ac695c4411a5d311e03a8059017612c4257823b1a22351417580a90dda1bc43fe87ef0e7e1cac62385d70cba341e33383a50629311e688805921c6474a61ec647000a000c03a80590d7234cc69a8c3d03b2426425792171a6e23e468f91931a1647bc10d8b7b0e5e02a4311865b16f21bbc34487ff0c16179438187c3033a201407580e923892ff63258c16970b19c40c649ef8d72341a236cd470c42307222dd1931a822dec1ecc64b16f9063660e864f18310016002806523220bcc0c6849107b211b48fd921121a627bc6aa849f08b527be869800318920dec6b188ef18e911b61ec84910936128422dcd791ada27bc2c843d98922125424c849323ee43442c888f913de35820c6c00505e60f640c681d9243a48da0c6c00505e60ee40c683d9000a0bcc8c8800300ea0164164921123f202a437887ef0dfe352490c8d2a8593472c164845b1a921b04624445b9afe0b262578d62831b001417983b907b200141799191000601d402c846d244a47c405486ef0de21ffc3f787830eee35245c28bfd0b2227bc0c6921307ae116c1644b85800a0bcc1ec846d244a4862236c3d9000a464403a805908da25dc8f880a90dde1ffc3c183d912ee00148c8800300ea06345fe84a9055e116c6b64977896235e2236c3d9000a4644001805908da35241ec921888db01d42558d6d1a92311c4bb8d2887b30014179846d07b207640eb9237220608ec65985950a26087a1ecc00505e60ee4236800505e60194001807500b210a48fc80a90de21fbc37f83d9170a34ac6aa8d4f1a8a426463a87471a8d34ae179919100ca000c62485950b2244244f7815506f62dec477862118ea35820aac4f300b234942898505195e34ac0738155027531266b38d2d1b0e42641bd91cf1ae12e1647c912f1acd0f6603a805908da0014179842923f202a437787ff0f0646440018c49170a0f62624c46d1ad200125fec00300ea361c6968c4908b635c25c2c46d000a0bcc8c88065000606245c280df017a23bc360919c970b15f43608b84975f11bc49b446d800a0bcc1dc846c88b70f5c22d4ae39822160c5fe497b96ee160c5b9446d885211b40ec823b095a3512236c429000a46444bd91f1000601d402c80a90dde1ffc3c18ae307b330fc6908d451aaa)) (q (ReplayFast.packedGroup 6 0xdc1b08c8e881301f40d180ef21b6325c65784091a111f0e000842919b11e562029130853300440008059016a02ec24884b1095e23ac001829921b6068c01680ef054a30643ca8d61196e327c03c8037029643723cac0bb016a0a640d1802d01721e5413585ed0f8530668db91df1a3d1f0e214921e8f2b02ec05a80110532068c01682a501de436c00084b1000623ac248805923de44fc03b80a90dda1ff436e842908c723ac68a8cbb194610260a586d2853300042578cd908523352008c001014e004414c8d55081218846a39099188a3512204c29909420bc4690429980221aec35c829908124644179879517fa020423184671a864762204c299000210243e180812132119c66a802f03451f0e20480110532000405387c321b61e541788c171832349c623d0db0002029c310913e8f87000466a8bfd00ce01fc17882a1064e02f2204c299000210240408467005e0f7c86387798846334a204c2990f861654279801123aa000405384090f2a0bc461c8429242618846944409880a44ec000805919be331c66b8bfd0bc60f5c1628409198a1de410b91cc8f87004414c8001188e0204233802f218e1f0a623c011053200040538b730f2a0bc490691b31873436c60b47958d761e525fec00123d50a6614c8bfd055f02ec05a8001014e0abc2548cd91ada068c310802d054a34a25fec0110532474238dc2a518710a6605d80b9016a0044000869b0d2610a414c80030e3646448d88bfd034600b41358c4721323572623d1910002029c25985f1241a311c3108c718d82447a623c4411b111c6e00084290532000c00891d5188d0a6605d80b9016a0004053829918ea12a438d86211ac1311e05d80b517fa436c0d1802d054a30e484c8c439a2231061b08cb698730004053913f182e30663108566982f451c6604bfd819a124405d80b50002029c02c8cd519be42648a88cd7058a0ae41508079198a31c415380a9007211bc8a4808e975f07746608cb916fb18846574b7380021f0e66f821f8d823372008c0010d760bdc10f82f700021aec3e18b7d0f8600440008b85175e0bdc5b98660975f0bdc3e18661002233f4033832307b12e1635d86b900fa01ec0408c7109162ebc66b4b73866a47623e1c01100021a4c34e84b1095e1f0c2148cd912ee436c65d852309f60eac5b947c3800212c400184af092202d447582f700b21c6c03b82e701521bb43fe86dd0f851f9e27d8d048dab0bac684401185ee000435d8011043f33446a4807d21f6068c01080ef0daa12bc10f401191d60bdc00086bb0fce00445beccd90f2b01f487d81a3004203bc36ac6d50179004647587e700021aec214801111f2335403e90fb0346476407786d480230bdc47587e70cca175c00882e70516000405380590d761ae467e90990f2a01f403d8cc719ae122c249844f11c60eb48ed479591d61f9c67e909900ce10a417b86610cfa004417380770002016467c80bd000647dc06f80a90dda1ff43ca8b7d088235ca5bec67d0cce23ac3238001014e113c83e84411b0a166c8d548eb8002032406080cd19da321c3c28cd88fcf00042588003095e124405a801105ce01dc02c80a90dda1bc43fe87ef0dba1bfc3e1842919b225dc86d81a31976038407787d589f6341465147c38002016466a90db034632dc0778c9f0cd700dc0a5806a80230bdc00086bb002246446948ccb00fa43ec0d180ef0cd6476436ac0d901be0732335c001199601f425784290e3512860008cd11a4201f4250401185ee004467e86650cc2019c2f592091a5634a2008c7c305ee000405a84ab096212bc36a871b0cd6000c17580108f87030406691ba802301e424882f70002016405486f10fde1ddc2148cd912ee004486d912519751c6e0008cd50942349236ac001198e1284684466b8002335c69384a1a25a068a001c1dd03c232fc86d8cdc8003000406580cd1a72469c001445b9a1a355434d86930c1235142f18c1686270d6468e40038002033406080cb0192000c34f8d391a9233b48dd837b000a09b413a8d0106a235f457e8b7f06960dcc3588ca313da05dc6bb40059a920d6468a4001800a0004003912100030004189445987862d6a007c3cd07b100060008491001e00146a489ef1a2a11646b190991ada12746a644598002003c24d84a11ada35946bc43d9874a4702189c001001e35fc251849f1ac642646b6417b8922488490b922a800300140008007224200060078d4900020c4c007800500060dec5bd86b90d0a0f646bf40018626003c22d807500b205ec00280012322477c05486ed0ffa1cfc0018d311a42477c1e683bf0faa2ec2189c00f08b601d402c817b000a00048c891df01521bbc3ff87310e060c4c6a4800f000a000c03a837b11de06740cc800d01ca069414a82a7055a0aa46518c871a0227bc02980b101390c4e8c88d288003003c22d817b00ea016422c91d501521bb437786f10ffa1ffc3f786dd0e7e1c0c39587c306263524001800f23aa0dec5bd86d5000219ac68e4001801e116c03a800306f6067400080e111d60164871806b0fce051c09f92068627003c6a487c3001e116c03a805908b2475405486f10fde1bfc38d8d1d0626310a38dc00f08b601d402c845923aa05ec00280030e351f9e327864d188e2dea38dc6b91a521a146bf871b0bae19340c6471b80fe) (q (ReplayFast.packedGroup 6 0x17410d849301a243a2236c6bb225616c420282f700c60004236907123ea159406e837b1ada33ac91680bc88db1aec89585b105ee018c000846d06f631746a48ce701ba166c4ba80bc88db0bdc031800111de2ddc4bd80bd0a1a0374632859918c507ae204819f096212bc0a5846d094207ac67780d112ed12866b680d119d507ae1bd84670d7616c4349869d0aca2ddc4bd851902e627b40f584bd19d911b66a480d119cd119e0008c5301a2318a231c59720f5102668483591a410abe06e913d0632450a0cfc19f05ce0b94686419f8daa34820a5c4af21f212c424891150152052c1e7819f0533457c668419f892212bc87c80a90de21fbc39584b10002064c62e8d0d1a8a09fc87185df1aa1064e1ec82ab0aca05561ac8d18801b0a54006821b033a344c2b28d1882971bcc3eb87b50dde1ffc38184911a42349c6658d291a5a338c2b2859b0b1213cc0c9403781760ee2008c4b119f900060009155077200060008059002200dc6688cdb00fa436c0d188eb005a00bc07080ef0296351c84c84671a8a02ec24884ab0952128415291f11a9e01dc0ef82af0151052e000803719b6334403e81a301de32740a5801111d64564053807902aa34348c88d21183218846aa815f033e077c6a7821f896227ba0cfc05921b9057e248849b11f235120aac079000200dc66d8cd100fa068c0778c9d029643ec0d2801111d6456436986df0ffe1ba40aa81d119ce35243c28c7f08de02320aac011006e34cc0008cdb19a201f40d180ef193a052c47586d30dba1ff437e86ed05be01e40708059015204ec248849d09e616546a740378022000401b909902aa464460c8299043e4264040844b0002057c8688cd5034600bc23384a918e1057e040805902be067c0d188eb005e03840778467092212a415780a900ee01cc6578d2d18f21e144b142af80b21bc43f786ff085232ec3ea8d7882bf000486d815e853312ac4f7421f800612a42ca921518f60f7c86d85091ab633520aac037213200040aa8cd51a22436c6204155806e0554040821f034600bc23384290952474210fc155033f00040afc15f242a0f7c3bc415f89522dca0aad099000212ac90a802f07be431c669842319a900de00080a702aa057c8c88bfd21b62ebc0aa815f23222ff403e81a301de004447590db0002029c8d8819f00b2087c8688cb91942349c01b814b00ee43dc329421f82aa057c8c88bfd00fa068c077801111d6436c8d8805900f2087c20480a8843f00040539191089a016437687fd0dba087c310866b192d087e37687fd0dba01643358ca482bf067c0aa801100021aec35c821f00fa436c87d81a301de0a640ee81d3000632c46608cb7197232a425685950b221e1428281fb0d0a32ec2458c6f197a19c4237815f13f90a660aa819f043e436c2b3815523aa00440cf821f05320abc204c49f092635fa157c6f911d6436c157807900b20a9c61e42af99620d846854299a1b6311c60b421f8002337c66a8cc700021f0c000912b043d067e0aa80110002029c14c919117fa436c4758baf17fa46c4202913b0812484c03e81a301c2436c8d884050002029c02c86930d3a01e422680a90de21fbc37f82af0b2a1644279851f0b52067c09d440997fa01f40d180ef01c2436c202913b0002029c02c840900f202a437887ef0dfe11342318621241e3414652446380b2325c3f38d2c889b2df4660440980b2349c65c8ca11ae201dc0a584fb0e890c4669b8d1f0c42350214cc40500020a6486d8311000631ec157c429055d0c46008815523aa0a64475840522760c4421492131afe345403c844d188d0c460aa91d500220a6403e90db11d6068c01680e101de118c202913b00b20c4405486f10fde1bfc36581550022475414c90db062223ac202913b081246a437c82a708d90c4634e8693080a148c34d860900f235d465c8d71062213ec4b2446d880a1a4c34d860900b230e4870897d0bc60e848a04409853201f486d88eb034600b4231840522760164204920d187201dc2b1446381761c6a14cc00122bd0556008829913de1e5414c8011000211b486d815503ba07840018c7b0b2a141465e843f1a1d055600882990f2a11b403e90db11d6068c0778c4305fa03848f78059190e165427981551a1232b464a8d1300ee052c09d86fd0e021ff43eb86dd0de6118c0544155853200443ca846d00fa436c0d18021005e055420a8c4082ab0a64008879508da01f486d88eb034603bc62182fd23de01642eb913721c601dc10d872d0e5e1edc372815508c7124c2314c8780220a643ca846d00fa436c47581a301de310c17e91ef00b2321c6849157195a325468c80770296441c86e4c8780220a643ca846d00fa436c47581a30042310c17e802f23de44dc620841502aa086c03b872f093a0d8465f4c438d72199433086890bd6310a236d1ef0002335c66a8cc708da165428987c386c2329a236c00119aa485c665821b00f23334065800319ba44742364795853200444f78299080a1f0c86d8c7b002223ac3ca82fd0812159a63dc0010d261a740ee81d3000632a42ca8591188b16a428f48eb8192032c8888c7a88130f5c24d807923de01f40d180ef01c2436c02c80a90dda1bbc37887fd0ffe1fbc36e86cd0dfe102447586cb995a32543658d0491d701f40d180ef01c2436c02c821b0026) (ReplayFast.packedGroup 6 0x1a6c35c85ce80271aec35c848b039244fc1bd80c706c23454670801318ed031e6548cbb002631ba047cc8919de35e4009c1a908de2942002c6bb0b6200048388c6718c6314c2cd8b7680070a64001800500fe0bc4152802300021ae40478c5d1aaa004c2028c7504fe05548fa8d490d023544336818c80270014145808f097e0b1467d803f1a1a017400191691a8e01d48ea807f05e20a9410a8d4507ae03ac65980e703ae004c36687ff0dde02a40638d4881d734340018d551a8a178c349869b0c12000462e8005051612fc6a3807f05e20a94016802305721aec35c813f091635240b5816f08de072c5728a70811f01d4001800500fe0bc4152802305420a9c15c82c503b2023c2028c750322064c0aa827f01d631c46ba40eb8d721a04175914701d60d840c68d150cda346a0aac69b0d2605520c8c001032231820c9c00500fe0bc41528023011e31d4016813f02de0f3c0c94191800231ac24f8c5700ba0642047c1d900ea000c002823b0ace0ae403f82f105420a9c15286930d36182487c82150516023c0f58361197631bc1d5858c811f01d46608d7f236a46e46b580e7011d08ee001913b21f2001403f82f1054a00b401182a1054e0ae4162828b0d761ae411d848b058e037405e813f028a05ac0b9816f0b16072c57283591ab2345c68a8ce10b3a29bc23782aa8477000c002807f05e20a9411d800118d600463608c668007001403f82f1054a000400884b1095e000c6688c51198e08ec3e14003800a004425784b10d721aec15c848b00fe0bc4152828b00021a4c34e800318ba351c6a484bf1a9e351411d846f0aca32cc29184fb1795004603f82f1054a008c9048660800701d4001800500fe0bc415082a7054a0ae416290f9002248ac163823b0ace004487c8075057201fc17882a5042a0a8415382c505d6039c1828565064a0f62182cd791ace340c644808f87ae00fc23780c7011e004c36886ea85d71ae435d848b240232ec637846f07562d92163c0010322318211dc02d00461a4c34e813f028a05cc28c41918002315c6318c5518960bac01f846f018e052e8cd808e800b1a6c3498005000647ac0ec81d70476351c6868d211aaa32cc89586210c12351422d85e303222e0a001c2c719a20774001814b194d0b1e0ec81d7047632cc0a5d12b00210016002814b055f0d640f5c35b1959067e0008c5706c2313a0aac27f0c01052e8bb8d0c81d7159490083611a310016204800523d6052c07580dd03d6102400291eb01d60554895840502960374031819f058e351c67391f51aaa1d1c31080bd227a0abc54081a918fd0b266a78ce70d7616c46a4859b18210b1e895840523d644541638c7106f644ac06e8063093e188447b8b7b11fa159410e80bd19de1ffc37780a901860abc64442c786f644ac20280dd00c633cc8ff88ef017a44f41578a55035232320f5c00d02de0374031813f004e0c7c05e41558d261a6c304814b01ba05546a38d0d1a8a355418285e30c420b1a0aac6930d36182406e806306f605546898d611aea178c5b488f503330c8405e415586f61a4c34d860902aa1654284827f033218845c187811a22176c68d41999ad6360c2158d8882ab0dec0aa86210d821ca20aac6930d3618246b58d870aca09fc0aa40eb8162001420486bb0296066407581eb095a14342d6907a83d7052c075816f016212cc2c5821304fe0ccc22986930d3618240f58d0d1a9235546a887810c4219b461541eb86f60c4c3108b6a8333114c34980050d364454204814b03d644ac304857d0162067c0cc8d0d1a8a35542f1862108b60b1e5c1818f227a2a320ccd0f9092202c409b837b05920b1c5bd862119e6034405486ef0ffe1c0c398920303310b262f08d0e858f0dec349869b0c1243e424882c70c4208745c187ff0dde02a40688ce10bc633a2163c4910162018c68e8cf30436034405486ef0ffe1c0c3988295054e435c0ca80e101ca32940b5813e83d712cc20281eb0d7616c4248819f058e353c68c8d8719de35e4624805d01a2466410e42c78aca0b241638ce71aaa166c3108c10858f0dec3608b770b3633ca0f5d20b1a8d05561bd86c116f234742ef8d888297000434d869318ae31746308c6b06f618845bd9071225618241638c5e800b1024031800105ee052c06f800519fa02f4895801703d6055462841eb81be018c8774155800241c41de8c5c800b052c06f82f700021a6c34984af000a3144006827f03d500162588453000a05546a744538556351a006d13d2109001625790f90922052c06f8409033e44542b280050ffe1bbc3d980a9001a03ac27984630b1107ae19981438c0a1972075c16f01d3018c0a1400d8aca12c4248806300021aec62e8c6306f612f45bb85890b5a13cc3bd40058aca12bc2588491016a037c35d878303d605bc0028d491a8a0f5c22a846908de31fc02280a120f20c942d68212800b124425881eb0f061cc4381856501be0dec2298005001a2dec0ce819908aa0a9c319862301d603a40d2839b08de450c61a905c83d71cc438185650002315c62e8c3304360dec14d800d033a355c0cc414b85ee018c0cf80010d761ae40f580a719ae314466c8cc301ba03440a58cfd017a44ac03d8b850b623374245844f0b3624e20f5c2f70812067c88a81eb19fa199489585d708da34646b88cef1af2))))) (q (q (q (ReplayFast.packedGroup 6 0x318a047c001054e0ab437c8c5880df464402f8923196e003c2264023a1b6000462d8587189e314c0ee83c321e2313407181490002436c627805b00f243ec0d281ed0e2a1c5c3f787d70dfe1bcc09d80a909e6124424e859518cd00160018189000a062c1398005232200046308c59004618846354023801e07ac0c6401384f209fc2e7400580060624002801199b60d7468640058006031c86d819e8007000434f86b90006464400280a7186e334466b8c51199647ac30e862306020044666827704de453c1e68cc505a60d4466e83bf0552004c54c856115560cfc1c5905c80230014001800104e63142002c0032322000434f86b9000a31746a38d21002234cc13b826f079a33ec16983510552004c2b28d4f043a023a009ca9f15ce0dc45624011800205ea002c0050006464434f86b90022004c1bd802304ee09bc1e682d306a206440aa8689043a087c11180eb00dd088e0b783bf16c62bdc1b989ea843f34fc1888d411a7219b45c4421d8602453a0c8cd37043a33fa0aac69f06a20dec0c881551a0608761df82a91555064669e81558aca088a037c35b1981008e009837b0022000c8c8800118b6008c1e6806f077e2d6a037c001043e41c2011c00118b6318435c8c6b0d0a0552009c0032322004460c81d9000a4454000869f0d72316468f8d2704ee09bc1e682d319ee0d441df8013008a435464b834b162e41e4893401398f217640629161158a221c22890e08023000c011801304e60dec179806500021a6c34986b918c231ac008862111fa31d413a86810bfe2daa011c0030002008c0018005002609cc1bd80df00021a7c0c8807b04da0d4410e806f04472d6c5bf837115f9087634f826d06a2000462a807b01be0c948ec90d509623134838834b15f907ae17985ed234506460008c6301be1aec35c8c4b091611bc4718b6500df41c425891d88027000c000919104e63162002c0032322445400280131a8e3484037808f9aaa18846aa91911a4234cc0008c5d0d7209dc13786831aa233ec169866f05522bc2037c15f19ce073c69980cf232230640078d4500be02a437987d70f6a348461f86bb1a9227bc25885b11a9e15942cd82c916ee162430e862306f20df427b4013800a0f44001919100021ae40098c611a6e33ac69381eb07860dec02280d516be064410f808f1ae9004e001800507a2004c34d86b904ee09bc2e74013a322000462d806f043e004a002c003000205ec0018001004600140019191222a09cc0ec919123e200046358c59093e18841bd8b7b11ee08743ff86ef08ce02a2002c00305e6001425886610cfa003c139818d8002318c62f842718d100160018001000a05ee1398c5c804709cc6304005800646441398004801f12bc47c4005800231641bd8004801b01fc82d40038532000c00780231a1a0f340008c5d22ee036c0064023801e34340018d3305be01746a3807519ce073c06780231aaa45a405486ed0ffa1cfc1e2917f0629008e6998ce7019e073c1e88d0d05be017403a83c502f6353c6a48d3319ce033c0c686ed0de21ff43f7873f0eee008c18a417b80ea12742b290e1122e2d6c5d882a7051e416c6904023892612c433386730cb635442eb85eb0b2a35142799134801f003c00186b90d0a0f341898023077e05ec1d58b6082f7192c87340eb86f603aa0aac00118b2318c1bd862122c500460008010811f192c3428b6080470d646854013800231ac62c8c530c420dec862400f800647bc0ec80750d72004c03f82fd05420a94153802304460b6404780d702f602f400784af1a6e35b487c82aa801f1ae4001801300fe0bf415082a504460b6404780d700460a9c8f781d900ea05ec05e84b1095e43e40aa800f0aca25dc155c0d31879050e257869b0d261ae43448142811f004c17e807f05420a9c00191ef03b201d40478d131a6e33ac02e83c3019e05ec870408f8006004c35c807f05fa0a84152822305b2008c15391ef03b201d4000817b011e12c405e80d50572316a047c3d10d760aac2d883591a2a33840478d188573000462b8c530b0e01741e190e085571aec6728d3d0aca16c469c859b175a0e8c5bb401380260aaa14ac0db220106465ad800118c2018435d8d710b0a16045ac8b5d032216ba0f5cd271a6e1ae48f041938de602a20aac1eb1a7901be0008c5918b6314c838837b08b1004e00191ef03b201d40aa83591a2a3424685849301a60dec00981930962164414a806f054e0f341df88dd21c10a566858d091a2a1aec35c82d5091631dc23782ad1559064e0f58d1880270d64684837b0006342c0aa80610d760f440098ce101aa01141e18b5b0aca064c68c423b892630ea037c04501b601848a181fb00dd07ae2b2800e832712c42c885950b6a06462a9806e831b124c05480d301a23392047c3c30aca166c5d6401380060f4435d86b90916072404784b10b2216542da85090025023e35c82d50d7616c40c6837b011e159452a8b6516ee2d6c559808903d231ca0c6c6bb0b62347c63c8ce31a5a34a423783c30b362e420aad1ef03b201d40008c5718c6316462d805d01a6124c1bd821b01521bbc3ff87030e620a5415382ad0552312c62a807b009e055486a80d7189a027407281a5032905561bd80010d76001425885910b2a16d41b08509189d031e13f8279018d03ae31091a4818f) (ReplayFast.packedGroup 6 0x16042d046298c5e18a21c1c3a307051dee03980770ef51f0e12c83548f8309641ab47bf87f613ba3c1c7830f4a0da446447b3899213b23d2c25306ad1e461ce845b0c550f8635085cf0b9a015c1f084028f1b1324275478587f6174a3c1c0ff00ea01e40398791131a25e43c186b50f0a06dc43788f30f7e1d9c24e875b0f491e16384875f0f061ad403a807712f201e43d3878d0add1e0e3d987850f061ece4bc80ff0d5201d403c807310020ef43d384610eb606dc3d9894e8f4b1e944a746298c9618a23dfc07500ee0e0c1cf83a312421ede10083ce8f6b1eec2cf47918a8e1e423d9c7a510dd1e463c889788f5f16fc01947a5824e0474464837310891e4603a80790b0215b424e87a910321eec3c885a081df03bc0d047a38b0215b23cec4c50f2b1eac3c9c79b09ad1e460f186c7073e0f041e789208f1b1a3c1c288f28f130ccc1e9478590de0e3c479478391e60e2c464811b06de21123c0c4b90c6a11da398c5bf0e611dfe20d8800863b0c748f641ff83fe02f23bec63b0d7d1dee18582be8ef3041c0db4777865a0f4a3bac801067e1d7c1c24773a2fa1aca3b6c32d0d091dae19f83848e6f01e403987368ed31fd43e7475d864a0f3239bc4b908ed004639b801106ba3eb21c3c34107560e1a3adc4c50add1c0603c849f0ac5024e2bd8093017a01ec0e4431388b20c4a0f6c1ed0e02022a3abc051013d1d4e640921507be41d20eec1dd0e8f075c3a341dd83ba3bb40ef8f6483bb07740ec81e11de11d1e0ed81d91e4d1b9e88786e68e7b15d40e64739808a027a39bc0111e411cd605880af0cc11cce07d81a08e6316f4019472f827e05142848186837703bc0dd81a08e5b0fa41f386a68e57120c201472982621c8e2bc81c88e3f1324274471d895e0b1238dc57b02f5089e113834c8e2f0eec0af470f818200d4035470d8aee1afa2c3c63d20c908de096813501e20d42021c0dd2201008e10c82e701ca010c0118587046d1c1e07681448e07175c1624701a19a1c4a37fc01922011bf637c837e8df712c437741ef8dc207ba37cc75f10011bce1ee850505551bc616f85dd0cde424c13146ef8606198a376c4af20d90c36076813e852f0b7418682968b0f0a9c0d29104852b012414a448387c60f8435342cf809e0b3c24180a0846f08641a58297046e161c39946eba2721b0a374c3bd0dbf12842cf46d588ca0ef2369c4c507e21352368c04922011b36039911a8d97017487446c1808e4402011c2e700451ade17091ae8d23182c84a467da07e40f20a1c0bb028519ae21f909080d70164035419580ea065214bc077052d065e03a8196833b01d40ce408b80e6022a22bc07908ad098e02e82628277016c09d445580f21152046c0730119024603980908ca712e4820434d8d5a0d3226dc6ab09b5136635584d889af1aac26b44d58d561352311c7f70fd117863fb87c48bbf1fdc3d145db8fee1d5a1d6c80507591766402878c8b1b201439b45898fde1d6a2c3c7ef0e3d159e3f786fa8ac71ff48f145618ee61da227dc7730ea513de3b9873c897f1dcc38744a18f821efa24ec7c10f5d11b63e087a488cf1f043ce44658f821e4a231c7c10efd11863e0870c88b71f843e844598fc21f1a229c7e10f2111363f0877c86232044188441b90221f2a20cc76d0ee9105e3db87d8882b1edc39143058fae0c12209c7d70eb910263ff871c87b3203435b43bd90161ada1d6c8030d6d0e7640486b686fb1fb434843138fd61a42188c7e50d210c163b5839c82bf032402c815e85d701fc84d40a580f60292050c07b01410b260408460858f0204232426b80ca09aa152c07f05490a7e03f829e854301fc15042a380fe0a8a162c067082904fe031813e828b018c0a2409f80f6027a04ec07b0139028e03d80a28283018c0a041a180fa068215cc067082d0abe03384188557019c209400f8896003a14dc3e521110a660259078847701948234001800231aa111c00118c9087e0008c62843b000463041eb8002316a0d1c00118ad067e0008c4c83230004628418d800231720c5c04501aa44020bdc6410d7d057e8c7806a82ab018c0b490f482971f8439c40eb80c605bc09f40c7818e06a40d38e3c818f39b40d58ebc804701dc0ec837b00460652054d1190e61023e2d4820c80df019c20d402385361cd4383401186b20d6c784400fa34e000a002c76d0f11000e00190db000a46b465c400580060624053800500fa000403c80230f0a43ec0d181a5037600b4010806f19b631746998c7f193a016c06d80c5007a00448c88d210c420ab46aa808b0602003c0af86eb017a09ac6a287ef0962175c3bb91251a9d0046001806f03120042037c00321b600141e680230f0a43ec0dd8189014e0f64228844f0152464460c835b0d72464416a80791962323c6378caf077e00f406282ad00de2aac1d6814a804701e40018189014e0014011808f19b6339c699805b03a245e4686919104de30646908cfb0c420aa46aa815f222d023e00180050046062405383cd07b21144054919104de30641ad807921b632a4658808f078601ba054c00321b60aba047d0db195232c465581d3019e0f0c87082a705521be465740238002317462d808f05c2008a047c07921f606ec0d2878521b6000462d8c4f196a312c62682e100b6077401e808f01161ba43ff86ef0476)) (q (ReplayFast.packedGroup 6 0x310a5c8c08100f6122a5b9c28f15cb01fc5728b73035206ac75c4b7395ca01ec03f8e33034e399a5b2c0b301022a361dc800291d72ebc43a48bb8aea08040e4483786de20da394c36f10651c9e319893c8e030e3435488c5116a22ec460863916e51b7622785688a7f14fc2edc4c509ad0b9e147844f1f9a3c5c1b08fa4856b01ec013801700fa1ca40e240c1856a02cc54688eb05ce2e441dc887d071e0d0462583810ec6176c5b2807d004e04fc0a381370e023abc0b880eb1ec6371c1b1807b00fa397c060803d00fe3d5c05a802b05ca086c03586dd0e4e098c2eb842d058a3d7a15acb9105ce23ac5468027027e02cc1d8887d189221f41c78341056a15841c08c4b831e261a15ac933071e01ec03f83d90c5a261c0c782b506ca22a448e88da989301ec03e86ab0d5a31f4667895d11b606ac0918c9a856b01ec03e8e5f00fe3d5c66782b507b1311e1ce86d90ce9310e03f807d070a332437c4c3f8c7e0b523b2c45b0ec930f62a3889a95cb01ec03f807d1cba3d2c0d68eac85cf2a341d582e6874f1dfc31342e7874e23ac54682e715ca1af4354807b00fe30f442a832505a930f61a0887518770e341184ae585ce2a3405983b915c92ebe0c7897e96d32da44d5863711412da6317863311492b965b48ae5079a0c94199836911aa18dc4414b6582aa0f3a572cb69071e1aa41a083d90ac20e040c783691181247612582d685cf23ac5d780b307620e9c4758a8d05ce2ff2380c07b00fa0ea61d48ae485cf0e3c1a08027027e0514040807b00fa063c72f8f6107021d8c3cd836d170a1c042a985710ae60b9c489890b01fe131423884d88e0301ec03e8e5f0156084448e8f4d035a3abc0b681231876244a1d3c8eb151a009c09f80b300f601f41d3816d02e21c045b283b117222ebc0c78ae497230eac5464b65804e04fc1d3817101662b161dc83ce8e03009c09f83a702da1c021d3cb91074e1c061b487a511810ea65628ebb035639a21d3c027028a2e443c688eb151a02cc1d383b105cf0b9c1b6854112250b9e5d78027027e051c03f807d031e30e47ac8f63210a0b9c1d48700874f009c5c888eb151a04fc05983a7040e0ee45b28c3f030d2d9603d807d031e0eac572cb651e991ac62b09152874f2e444758a8d15ca31041d387a518790e9e1a0818f071e009c07581450f1a01f41d383810ec61fd43cd83690d62131429e8dcb0d6610ec26a46b18f4a22ea1d3c02701d605143c6813f028e0e9c1d487010a7a0e7c03e836906b21ac445d8357079a09ec1368f548e0302cc040807b00e200a403e8eb71ed6398c6e58359007a0164060806b1ea61b7413587010ac63de424d85fb1ed131061b487a510b12b965c888eb151a009c572813e987301ec03e8c391d6d2b968bd8ae4987b0da44624ae5830e01ec03e8c3f15ca30f261fc36910b20d5c13c83d2987b0d04354838f031e0e042b090b907b130ee03d807d098a14f426b8c399ea206b47314b9181660ee45c84c378df20e0261ac60b1867094c1424b918102000c0aa8027027e1afc1e7862d1722048c5c24b9197fa055407f88eb151a2ebc354838f06da244c2628c3317221e4a619c5af0afa0eac8a64bfd86da245a5d7c36d10bd2de62c0856a91d72a34013813f028a2de44758bfd175e23ac013813f16f205148588a8d016a02cc00f807b00fa0ec40fc80931712071407f811b0d520da445d88b5118a2304262853d09ae119c467808100fe01f4318844f1fb63dac1bc83bc9833252c29e8974975f2ebc60bc1f9079d2ff603d807d0d7a07240aa81ca975f020400190b100fe01f435f8b890af60db45c8890b122e24a42278fdb1fea0dec7b54b91922614f448e4b8980f601f42ba81fb03912e161b6836911612e0e1b288da91d7009c09f814521622a3447581f902aa257449986ab07420e241a0836511b60d5c1258b8291d7009c09f8145216201ec03e81c50392046c35e86bb12ba236c1a086ab07160d9449988eb07a60e7c1928b83915208c44d84b7d8db6135a5bcc07b00fa05b40b881c4951b02cc1dc8a8c96e714f426287938f26201a5b5c7c709a92a36546890906d222ac5b4c3cf02aa1e925b2ceaf035a397a562c1a7035238da559c1ab1ce12a365468908955b16044774a8d86da2382540c05101411bf61d688130d8908c6319828f0df908be11782310d4d29c608f835694ab203c3f8497980c625e24f7c5750a9e132485b49ed88de11ac71c49a38cee263636c87f892f745bc2b5497980ce146a4bbc43f086a3cca3a2c5fb04d50c3e25083bc81f703ec863405b80b61d12054c2dd061e02a48c449658ba6190432180a492c719c418a494f81ea0512491c505124312b415747ed894e1fb247cc49d103223de32586c2859b0b3447ac0d9014123ce147864b1fad23ae1e788dd83861afa464c207110f15c42da47ff840e1ffa437c5750fd52116529839516ad20461ad8f0c901b130c29384d6900b130c402480b8b4220262508818900b149c8b684d70f362052401c1f90fff0c941e947fd8ae21afa09ac57109d104be09a8019025d1fde32586c48fdf09641a8438387120e0a3f6c3e505891fae32186be8fd31aac1ce47e781fe1f9635587e18f8e136a3ecc63b0d111f5e1ce86d90cf11f56028847f0fa30f7c20147cb8d46174a3e3c46707791e0e3c189a28f8b) (q (ReplayFast.packedGroup 6 0x36a420e8da69977018c0308cba999f10a42138e24999b20fc25d884a9993130c26a4cc7830a060c08d9072998b02e42c84cc380ce018c264851e9983019c03180611c3e370c27a8e10997f055c6da4cbb996e32ec0ad8cbd82a2367265dc063196e018465ccdb5029a368265bc16302ba054c7504cb580ce01940318f3906ba3ef2659c6c7193b1b7c40c4835993a20d2658c64304b232be3e58350995b018c0308cad1b7e05446ea4cad82c6054c77c4cab80ce0194654c5bb0c09329e16f86ca994b14340b981409947085c650c2ed04c51e1e84582c48cab02c4057866488af03940d58196882f115c32a84170f0d31466288654993f1d9c24e856a8f5b116c3d64835903a20d40838826993b327442b810510c532760818101116d1c2e044839b0e15326e2ba85b0992f18bc2c08c970d1a189487586c280130024181865c992f160447c86d4992b0e6c6464c8f8d7a07240e3804d01411f462e785cd00ae1f42646c639011232261ce845308f5321e1a2811706a91b562c085688ca71b543294c7f8c9216e43124c7d8c8a026c16a470b83721c2c26c4c7b80a2029263bc0ff06ad31d60498c7380f601fc639832505a131ce127809298ab024c455c07b00fe190c48e409381262214484836906de22ac62a882c98df01ec03e81f9038931563548c5504a61e941a880ff0236048c351885b11ce0e6c1d688070fe61e6c637860b18e315043594c6f8ba20fbc26c84c511dd31ae0ba83d298d3081c1e74c679e560d647894c659e56316e1ae8fb4989b0a3c4bf4b659f460d7478a409381262d94626817b130e22a403d807d18b621f42bc81cb023a049c4298c6186ce236a62dc945018202cc03d807d0112063c724835b0772397a0bdc57702f53136049895d115226c4621c6ab186f0d0441b4baf896e19d24bac9751cae11ac728497588de11c479848eb8af61f1a446cf2706ba3ec2432c5830b0a25d23e3c08100f619042454727896a167a37cc30f0b410c463e3853e857f15cc62d409381822d9418880930df20afc44688650e4e1ca63fe89748e4f0d041c686a900f601f40c7872707b2310c2b0872907020ab4159835906b63b9c772826d1dd51c9e040807b0c721c9c2bb83fb09192196188809301821be415f888d0d520da41b788eb12ea2304432883a91d718b41a0838d00f601f40c783d918861584394838105660e7c1ac835b079a3b9c1368ee4911b0304436836906de216440f88658aaa081c09181808d630ccc27bc20707a50afe18884f712a60c4404980c10df20afc432838d0d5201ec03e86b1127a18e404483d90ac223ac39446b18d52316c5b483ad0fe6150435983690c1619043584729868239241ad83808e03413c36244f786821aa441b42bf8682030418880930df21aa4040807f0e5215cc446828f057e21a4430844f0e023c5a15fc3410d520a3c319838d18760f64621839f09ee0afc626488d8622024c06086f90e5215cc1a0838d0d5201ec03e8875127a23ac0448e4906b618e461b472990da25d40c7899106820e343198bae8e030d6c61d46f991761ca438088bb0df10df61be846709a91ca645d807b00fa15e40e481f90df30dbc4214093862201ec03e86f901261ca4446857903f20722446c3110df22196354834110ea20de1d58c3a8e531ca41b7881e8e5301ec03e85790396049c1b783691055024e43285970e02024c41b853d111a119c3944c418af6122a394c07b00fa0dbc1b4882b0e52072c07f8c408e53070c3d240938b2e1c041c686a9016a02cc00f807b00fa071404980ff0e5218e41de883708ce14f41b78c4189ae131441d486590ca14f444684670a7a21a426284d701fe3102380c0b50166007c03d807d03f2071404980ff02360da43804c398c721c9a37ccc390622030437c42bf879a022418382be8df3165c35480ab00f601fc63086f912a531861b7836918c2233c4248c6382461e92630c5970d5202ac03d807f0df3151c37c4c3d8c8e1b1261cc311018230e237cc38d0c661be46304c3986d214f41c686a91872182c35987f3075a186c5b44c398a7a0e343548c3907b2158403f81a50b2e0e3435480ab00f60dbc63088cf109223ac61e4c61868206941c6828f18760e141ad8e4f1e3206a40d58ef31d4605dc10646b1919e1ac41298c5d8d460d4261cc62d19e22da2446c38d0d521fec1de862d0c660d0435983690c161ac42db837d098a25fa358cc61119d0c4635483410d6222444468855071e0da44418c39113614f462e87a501fe135c3cb846706221fec1de85b70d6618b43058c6184a6173a61ec34100fa0e041cf8c6106b20d6c1e683cf02ee3b9c136835698730dbc41180b3158b081c562488d80f601f41b783691046220c0fc811b03891ac606086b106de208a358c88d00f601f43588855023a072a358c897031e223435887b1187230f4292820718ca060261ccc63113615541038c3918cb0da4091888298c7225c8c6889506d213242a88883024613aa358c897031e0e3c3584c6180fa0d6c777488d912e1aa42bc857710aa22341c7818f18b2317e35883d898bb131444b4c5b8c7a2e4262cc6311141315e12782d0987f01ec03f832d187d22ee03d807d1175315631988fc98a715c42a7878c98a3105c37a4c4f85660aa47424c4d90c2063c49b4c499cea0ab47c74baf851e) (ReplayFast.packedGroup 6 0x2eea7acc04d01b202727abc5850b02301a7aac36517693d4e08e8d049ea314947a6c6a90ee53ce62aa88c89e6716fc12285ce9e4f18ec2dd86150b993c8635786a69e3312ac34345e186b21f3c2f085e687d718ec1f5476d8c7e1db2734c6331cd13bc631d8ef09e270ca416c4e699cd243ac7894f178986300272fce5f14460e4c51e4f1587220e641cb8a269b5f36bc3594f138c9e1b0a784c4c516d53be629e87929de715cc2d64ef187d60b1a777c36d15813bb66868e309dd7160c3614ee78ff211642f247af8baa173c1ff87ae9dcb46543444ee38c361a22765d1a10d112dae3558b6a9abb35741a64ebd86661a1275dc32307a53ae63278b4c83330cd40cc4eaf8c8e1a02756c04f01493a8e10385ae9d43130c26b4e85873a116c7344e7584da1a1a738c61b0d0139a62dc864f0c49398e3198631153530f63058c3d0d01397e1cd83951531395e1c883971581393e04483bd08f3119423c43eb87d60f7c724c61b0b9938966b98b2b06ca2e8a6b9c3691ae5387e30586809c2b16ec30a85ce9bab1abc2ff4dd38a6a1aca6e5c1550a3536be3f987a92089369e05892149b471abc3044da19a9e432a6c4c60b0d65361e2c2914a99bf168485086b2998b337c6624d8586da2c4a4b3c96706ca360e1b4892e9b031aa435688d69aff42b41c247b58f521ed25adc38b16b535f61c8838b16c535e619282d89aef093c2e94d7586da2c426b9c36d1611341e1b68b0e924f341c4934d718d261afa6b7c47d0d7d35b65238395162135ae2a985189ad318343594d678d421a5428c4d658c261aca6b1c5bb0c2e17fa6b0c64d0c1a432a6afd1851685357634784d69ab70e641c88a6c9ab329341ca8b169a9b12ac33047959a9a131429e8794861f12ec1874d578f9a1f7433a4d518c9a1b0a6a7c64b0c9e2d2a6a6c4c50da9352626886a68d23148c28c813d0abd19ae348866a89ab131426a875a9a8f1b5426ad0ab09a935166138581183d350e38381849a830db44564d3f880e179269ec64b219534ee1ff825b84b6174a69cca95020e2fea69bc6a90d562caa69ac64d0d8934ce1ff848e9a630e641c88a649a0f0e2c1cc8a5a99bf0e641c88a6892c7258c669caf7071e28f2531ccd307320e445314cd394820e545844cc594920e545894c978a5e2fa263fcb1506da2d4a62cc107189f0da44ac4c4999261b12546cebf1dba166c77149a993d20db44eb477587161dd24c7c38b07320e445274967915a0db446b4963872a0e2451d493f879a0842493cb01071e292220bc49f082d1b3606286cc8c0f1dac30348fb989e3122459c0d312c5228e1c790ba913f0394683488b885e337a439c64b192d1ade06786b6908f314c662408d807a02323c7c57b19a51dee3178c7e8e8b0c043a2476b816e009405c9215151918ae1c5862a8e6f18e462c462b80ea01dc3b542c18e6e0b0431d89a8858322cc39b863b0d5a222c3bd86430c5a228c1ce807900e601dc0a5845308b60b0423c862b046a0fbc2db85b90ba2185c3c146f3895a1bca3bdc3970c8618ec4514737916624fc47d893f00ea1dec44586ad0d7a18b40398737131e1e3c2da81e30402211c43983d9097e06d23bdc643124e24fc4b386ad0c5a227c82b877a924f24fc49349678722249a47dc4530c5a23ec4a8c6ad07160e72423c39910e51e3e49f888b0c5a34c44a8852500f201cc25b83f108ee1e3c3cd84db213e04144b38553108d34c649f8555135e0dcc423493f911618b403c807300ee18a43e98465096e11da49dc2011935222e356862d00f201dc321863b0c8224ec49f888b072e1dfc31448cd860e0f4a459c8cd0c8222ca466c07900e618b431d88d3096e11dc3c5841b119a18ec69688d29a5f11943f14d2d80f201dc3144d2b8d461812383c0e90e0e061a694c053026521164228389071e298a685c39907362aa2559cd0b15663d42676c57109d505860b08d9c99c710a421d469199c61a42335cce31c3619ac7104ce399da338a39cc0d50e71349602380ed02d604b2691c6a7090634862e180329a3f41443614d1d8bd61c7268dc163019201aa32ec4a90b2108762ba821c84430884135465b8cb602ec32e4d1980a2027268bcdaf02a63aa268ac04b2201251e68a894d0a62251a68ac53d0a562582650c5e31941344e2bd81cc99ff018c67f842308523cc2688c57709dd343e26284d4898313042914d0d842e329a187c30f0b4907b606181ec9a1706b40d38e62998b018c0338cc50a3510ee68584350876406a685d00b0882403a046c1ad01860232684c5790f19341e01e81ab02151c162b3870499d3009400a857119d134162e68d038d4213ba680cdd11baa10746e94cff80c601846dd8cfd883a36fa66fc42719bd33ee0108015026615540954cf980ce018c35086950a4533de1d286c48db71b6c359446388c61112679c6a519df1a642914ced885a10a4217903099d7086c3654ce98ae6100a10ec63f0d7d003e007821c99cf38542388d9899cb009400a8641080507be0f791be99c7338c21f84412041338e80b8443203533862e58da299bf10847024cdd8b76173a66dc6a10d2a147a303c021002a4194096446388c61fea0f4c87b03d224ba301c6070d2a180a66ac4810d7d1efe26485770f7d32ae3578caa99a7191404d848e99a3019c6688429086a3b2a668c06700c2)))) (q (q (ReplayFast.packedGroup 6 0x47e68008f4506c23f028f3cd4713fd345e68b815d029a37028c7c0f5027d3006600918f1819461e8c381c8a3730f7c0194b6f8a8e15045b7513b858e16f41ef85d2956b0e5c1c58ab49e8734dc89d8f4323f22cfc5bf91e7183d3d0e7a18581075646e27a1c3ab16fd3c067a1859b1e0104ee071813aa3f718ec35f869f06a147e6838913b0b0246e41c6914aa36b46d45b851d785f60a9289dcad715ce2b7c8eb913aa3ef479455451f5a42a000a8f9c6a506a5426e574839317b62fcc60a8639213534de3568d36a3e31fb416485188ccb0c0c33251ef895a0b1267cc5250a362f9a348c6950d421a4467c51b7a3d22b3232ac0d90ca939a656691b7178639a45df4cf9a11633e4019516f8e3a1a1a78bd16f1e2e2fb281ad06723c240d28e7c3a5239d47a68f48ba2a3db18e416151eb87ba47828f4cb6318862f0a397c72f02f9479e19f8c3a9417151c50551e5960a0a3c5a8503582260d4a811d023199e40d262ecc5d0b9d478e0898032a3c30d0c1a28032a3a30fe48e846558caa1a128efcae90a762b7a8edc50f0a061a9a1becaf315de2af45548adf0b720cfc356837ca3b3273487151d795d2160457351d5a3321a0c861d0c30005474e180826aa3a3049c84051cf87562d8a8e6c4b50b4943e62c18c00a1c743e4871854917e5462e8c58002a103321c1aa8343006527d64fa9080a39715e48268033022a13aa8e4d0e706e246fa8d7d1af1775471604d8c40a387046c1ab47758d5a1dd28e0d0e706ca46fe8788ba30a762eea878c54121e146ee0fd85b2a35f46dc8d749df93be16144ee4f7f877e0f047bf51b996e22dfc5b6913b170146de5da8581177546d66878b7e81e303c407986a6a36702c410951b183ee02f28d7cb97176a44ec5d151ad874634d28d4cb0f161a2c1c5848581227542068d68ba293eb420429590810a8a27d2852c64b2149468e29a8b32a1032e6429c89f2940b46a45024f31a346150c798445d88ba42028d6cbab0a5a27e222ec75308ba421a56cc54d13b527362a0854d139928062a0854d1401273e56c852b0a8a273a56ccad90a7227325f4c5410a6a2fa28d5c535173146a62a18529141946963578600940b2fa429b8a04a3472fac29b8a089e6314a45074f2d9e6236ec2148f2ca34304fc28f519d929e071a8cdc375162526a61b789a8a33315d435f43b7815e0eda8cac3dd0571464e14386d10505463e2278bd0a30b0da454d4c3d8fe6204c61e86b296470da4591518186da0da4589517f86d22a7a4d1c64b13461aca8bec36d174134fe3248d3ea27b44f4400517989fe1b0a466c8cd0ced45de0588594a2df13142638beaa2d315e42755085a2864212690c6af0d4e170469051658b86099c3024b2f8a6a2cba3ccc3f509dd13fe3cc84fe9a471abc691468f8d1e15aa869c36f13cd0b8617080d321c141f683e90d2a2c70d945664d139a262e5a8b0c63d091d457e2c08b7922de1b1a7afcf5f168d45661b6915786d22c32689c36516411f6e7aa8b3e8e031c043ed497b898e16144bd86c6812f025c6894623867a188a8aac189038d202e40586c697ff16042c18bfe974b16045d247ad8f5a189223ac44f08e9454e07f84daa2a3147428f84ad0b21453e25b8474a293071c0e4804d0261281e1b78a06a28f263433c5143895232028a0c2530ba144fe2cf84bb17c9445e3d381892229417e82f9116a27b1e9c2b5513b87e212d429d90b5a16a343a3f1c4a10fc544de1858676a26b0fbc5b55131873e34d2164c4a9059144be1f8909ea25b15f447b512ba0a226346b45127820a14fa892c3651755447e2dd85d0a23b07e43c4511b8c76385288cc63b0ba9351e262844f0a760fc46a3509b87e23c22731ce6321362a9288bc4c50ad544562629052a227192c33a5111803600c420150ab9a1e42ac5bc510f8a823c225bcc4c516f1442630d82550ba9441e1fb85d29ec73d8c58b8393155143e62a190e2a1ef18dc7a650f58b7e09142e94d338af6190404b8d32a1e3151c5cd50e7a1ce2d1c29d8b2aa1cf151c2a08b24a1c7285c29d8a08935341f44d44be797ce14ec2a390e297cf2f9c2a090e6a1df071c4a7818097cf2f9c29a8bf2a1d70aac30150e980c601840c150e78a52301a871c52f17d5437635483aca1af16e43248626a1a727a41b58b169ecb13a47b284eea1a3184c3078b4ca18b113c82e50bb8b0616045964cf98b2233e2810c44f204142de3098b4ea15b253c0be50a18c96347a84dc6391639425605582130569282e2a685351415424e7c18ffd0b364002848c07d00f6072a844c213039141f61b2907ca10b42647c7507d86d20d9c4fc507b85e20a7a83cc8010f4e414a83ac367109d392631d8e4890e7113c43947b58afe1ed48224ad395a618c4319862f15a91b7e1de85830a5e1b7a5f0cbe10c6618bc57a5071a0e218c43198ad6a0e32bcc31c8be2a0bb12d48134ba58b062e9282dc5bf0b761e1a828c64d0c1a19d2823c3691ebd41063028601207b12bc1555021898e161447c8568a01f16143614fdb8a8e184c3b94fbd898a351a7d8c4b9011211da5f0cc310c6e2bca578c4b519292b4e5698be10c722bc27d6c177079d3e961ef82c695a718d431b8ad28f5713f42ef87aa9f1f04fc2914f798b02452a7b5c39714693da61cb8a389ecb04742ae4f6387220e5c5664f5f86ca) (ReplayFast.packedGroup 6 0xdb44618919066621ae1298280907f185c26b8cab12c1135e26b806500c234ec1b4899689af253426b8139107e182c4cb84f300ca0184140836906da230c48c91c306ae0ccc192886b0246264c44c839b128e43da4a6c99706d2094c46144d7932e135c1b7883e89af265c6ad84d7129a05dc3d2494d89ae13cc031806102fa048c2ab4539932e01940308c350d65135e27989970172018c26b883f0a72164c7a2858512e5135e6ac899709e601940318061030a060c07f8dd5129a251c2618e5f023641cc26b84670ff60d6479283c91b120a1a72fc99700420054461813306e207e448c4dd580c601840c189970246356e1b488c29ab3018c03380651e0e01846db84291e1534ee61988c296fb2df43594bab860e0f32293c4f3128e25642938996975308bc1524ba59ab63562459c2e3116504ee0a4813a951b18ec88447859e2a397a244c6451a75121e320878483df190c90540c9819207ba195c4890d7a121a09dc1d102750c6e195831b017929561278cdc92d3096416c4949a1723d32474c055080521960a287d5868a0d4a383c63b0c36173a34bc55519d91a461c783ac8b1b0bdc8de448d8aaa3a8a210cecb0d010ffe2a0854717dd0fae1f58c310c6a2f8a1f5c62f0c622f921e3ca550d650f0616c82d706360a921c1c5810d8d003e31d861b001e03f61298c5c804701f403d9088801f18ec5d5800f0136093c789400f9efe259c31d861b175615ec01182bf0d120cd477286811efe0ffc7998383017a195c00780fc870718ec30d8689066a07ec84185b0801f1a2419a8ee50d020afc05e84ab001d0df603d8081091903f607e80af064206f6880828881fb09ac90883350505008e7bf907d175615ec30d863b00460fec7a940239efe259c31d861b004617342de86a30d423c9c7998bab1efe0ffc2bd848f00f600cc08683c7037a03f409e82b90b1e155c1d9858d1a0e2e9480a90390842407a0dec10d0c76186c2e6857b091e03d40de837d0aae06021bec5bd0d2a1a8431d87d50909008e1c185bb17560fdc31d861b1e663dfc1ff8023004e02cc05a905b076a1644348855717ce02d42c880b3018209ac8fc8865112a23a44b48c431291008e1c185c70b761a8c3508bab07ee0fbc31d861b1e660a8c7bf83ff0f5e04341e3837d01fa04dc09e83b30aae163c34b81e30e0e16340e28d731a0e45646ea8ba521262a347de83c11f3a3f8431080228783078c2c785571a0e2e9484983c117510df60c485bb076637548db837d074a0fac7348eb921f244a42ab90009d7316ec38e91290d210fae90183eb184e457c60f4e699fae3b247ca834b23c937566b98d07215645623ead099210e148a1e3c6950d4214945f3813d22a10e0e5d583ef1efe15ec1e383828ee30da426ac36512650f1e03e807b0392078c8e084d5136224244ae8c4311510e0e5d583ff0c76186c79983f7006604342e7823507de3dfc2bd83830396071c04181e3078e155c5f386978b1e0ecc26a858da1f246dc1d29000878f078c019810d07de134409e869722a2149414c83c70b1a46c43b7c4110cae37522c6c3210cb21a1a1e3c4d51ec60df48f483a5078e0c1c34391d3050d0f1e1e387710ede163482782c30d8e18cc6a244d59a0e0db426a85a10f761d041b4920087072eac1ff863b0c363ccc1fb80330b9e3dfc2bd83830aae3e0c3ea438397560ffc31d861b1e660fdc01980f5031204347bf83830fab15ec1d980030d7d13562c0915687d70d9475c43838c362eac1fb83ef1efe15ec22587d507d6485484c9087039a0c1c2558dd519f2078c26a8f6306fa39a41d283c70ee21dbc3b08741209e46d43638383051e351226acd7309aa456234bc6970d3203f27c1c10d0c361f541f581cb04f203d40c143ff8c760ffc8844f7f8c3633c631d8cf0975718ec30d8bab06521a227a1c689066a420a70ac37506e220aa5d2d0bb1749035606a80a0975718ec30d8bab0af233c477886bf23161a22691c5bd07f217325d5c63b0c363ccc1f08f431e4e38542dd82550fa22eac69183b300064662691c2010f112eae20183dd0056009484e8cf107660d1c0018d230aae470483e83b31f061a1c32b865923623dfc8d48baa9f07155c13c866a9eff3dfc7f383c51f052ea668f8611173a45e45d44f438c76186c90c909b1e8633c4778800fa3aa466413c800e9a0f411c6834f438c76186c67891c11e85426e2ea85cf0b7a100a83ec9a920f93d0e8d491af1e86426a8d4c36d06d246a290cc63b2212012c30d825505120a141798f3304d5485e31d84012211484e2a3854d108542b685681c4a207440c0015211a2020a125d5cbab177517e62fc86a6a41f080439e44d9898a1362012c015004a100a906c1fd07a5474620091d0a12b15e4848811d2129482e2df82470b9d42ee1b890baa2f3130c8bc520980aa04c287ccf5721f23052901cbf70c9e2fe281ac4cf07d92eae7b18b17159a2e5c5d5867d0d5a18e425a85830dd1097612e9034822707340e48113240546ae1c48a96a24715048d550f3a1e6042a0f5d12303d5481e1fc84cb09dd481631c8633172535263578d48a40701f401951b9876e084a1becadf15ce13141be50898156422278cc08123711a4635086950b7e148c060869087d70fac78c9214a4032c246878b0ca1d7469487551ff851e0dfa8fec0570b99)) (q (ReplayFast.packedGroup 6 0x22e2cb83bb018601cc01e81b102b21b840fa407383c62eac6ab8c53036215c403981e30b6216d437980350116058c38b408b839e07446ac8a851ab63a9a039c571175606c462981e31aae16d42d8859700e627046ce40739b5a1bcc6d484271b62125402f80c300e60eec542919f1ab200b407081cf03e21c4c38890e5219a158c0ca828d011600fc670428d85b60a9c1468cc0938315c45d581b103c6355c041920f196a270c1fd89c09387020c907881f103a36b42d8846f096e36ac4e184a91d7532d609b8cb48dc31b840354d578aaa061a6a0c0f9028906c62b88bab03c616d42728d570c862eac0f185710b6a13942a78555036235041fd8d9e9a8306a40d68d409aaf06b46ab4d9f93fe362604489d29ab710a47524d599d623ad42148d9e9aaf067c35f4d4182c632d45428d9e8363078c2b885b509ca16c42be81ad03622eac6a0917b229935060cf90b899830a7c6d24cbd82b632d60f18cb7197932ae1fc803291670b8c86f88b28153086415480a88293038c0a44bab83c62eac06e83d2829307440a481ad007a43cc0f94bbf80ee0b7415490e0975715c40f18d1515ab15542da4ad185ba0c52544cfa30c423ed2543c35d1ab12a1607a814085930f7c1644a7b8c763af23dcc5bb0f7129d60c5828094df03b40a04a5786da0da4583499d860e19e24c9c12306ad262e56b918512332b5c305891915a2183456a897384a6258631d8c5c929b4784019810f06a52466129911b0c262b52302c5c1081e18121f1c63b04a63ccc83785cf06aa0f8c02a810f0065245635286990a390b8613483b880132a2c354800905c2190c5188a8706d229141a8833b106e295a466c69906a122f640287f6907f11ac33a400980120b86170825314890c4e18985e485c30da45454009801229920f0c49703c20b82004ca8b001220fc2e74009919a1bdc5458009107f1a8c45e4805873e2eaa004c617150a182c54488050ba624545378635096e44ac29285350a8220fc53d8a750d3a002400183f923e124561f7848714ea150435987f30e82343c53f483f90da135c29a854114f629d4264840107f21a9c8f0883e88c7118c35948cd95161a6445ed0c9107f0da452248058c962a1a3dcc6170b9d1bde1998ee28cc7034c24b90e08ca7192c1e7839f0fee205c36c88cc88ab355c3124091977e0d945a6400587ae126c02f807903ae1bdc8cb8005133a433422a9189031e02422c9c5f120d9039607281cf032d13fe31e870c89eb194c27f84f50a4a02e42c984d70cc60da4032806300c2160c48c83c70c1635041b7888d104e264c0be46638ca613fc27a80b90b26135c1b48583123235042928583078e0dbc41381770f12184c468465389fe0da445e44ff89fe25b2299c4bb195913fe27a84ff028e157227fc4f50172164c26b84ff1ab603fc2928061196a14cc4ac84e5123232cc214841d1c1114ce48c880489ff213c27a85250172164c26b806300c205f40f1898b0b421ee4827891922d913d605c859309ae018c03084f5030613fc4b6884f0a66345a27fc06300c2060c27f88390a96345a27fc06300c2060c03285311a2e32ac7e0835d1e8913e631a865289eb02e42c984d709ea13e42c1852700c63d14032835d1f8113e6010801509ea04c409988bd00c601844b68371107e245227ac4f5117a0da44b644f5929a02e42c984d700c6008466084f9130613fc427811d10f606844b0866309ea3dd40c789048cc7018c2978f4489ff14cc0a98f4489f3135c033806500c614c480f8fc11e8a13e427f45e78bce198c497836511ad179e331836d06d222b2130c2610bcd198e331836912e5358619f838b0701356e2c184d68cc7135c33188bd0172164c2c18cb509ae198c45e85830172164c4b9853100ca01846b08d5b1bd53586031806109fe13e46e18d5b885e24641e344ff92321b1c1ae84fe9ab30d6c7d54d3b8846404a4a6c94d09ad32ae2c18838932f019c03280631e563c142f18f1e93270f2414349738cc625ca4c5c58312d925ce05c859309ae25b42c180b700ca018c48c83b9111925862c18cb492bf1dac35f494d8b0616044af491980ca018c44cc35b06b23c3a331c0b90cc6226446b8367109e15442c889789133198c357836909ae018c03088c7113215444bc857d030a078c2a39171217922661b788268cc7135c031806100420054331889911ae22dc29e8919104e04c468b491980c6018429cc021002a14e244cc3690cc6226487490749133018c0308021002a04cc098883f83f20612331c6af09ae02e405b80650a4a141c41f88d7134225641b3884f113224640bb87891366198c32684bb1f7d24661b3884f09ae0194031806102fa07e443d81071d8616044c1489991ae0d9c42780b700ce018c1ae835911320ee478f489992b2235c05b806300c2178c362881310321d04250889902fa03fc26d8423077236e244cc1e303f2169443d841d020e136a41fc6af06d2135c463852500c60184010801506de209c85e87fb094220fc099817d03c616842c088be907f135c46390bd0fe2413c1b78827017202dc03181f90f122344331864d1ac235441ad8f0089af265c26b8d5a8a7306140c181f90265135e44c8993107e262c26b896100ce018c46190c90d4a147c29185250afa14e43f8904f1aa1230e34c90c89133265c032806106d2) (q (ReplayFast.packedGroup 6 0x254c49e88fd1142040c044818f1c550316062844f12310df64608859116a233c22780c682930dcc034800500f6009c00b807d057e18f41be882b10b204ac462854b02920a4c2af437d800a0afc90980690c2218f415f807b004e005c03e8293025a157c0a4837d10e10526559814886fb094c88d437386fa0d240348027002e13541b981a50256031c2b3853f0c7a0a4a29fc83b1066113c42440c7810201ec03e80c70a7e3d3c0d68e6086e713540348373000917ce03d807d0e450dce03d807d06e61c8c40f44d5869201a400b802702620df4002807b00fa071426a83730eee207c424882316e620b229fc08100f601f40638eb286fb14fc00242938aee0fec1be4069800a01a414985450a7f14fc2b4c6130009159e1b980048a8b001430988d48a7f0dcc42644d586e20dcc418437581a602a2149c293187e024a149c069000a385441883731161035661c8737131501a605a80b3015600ac62a8213041601a431d83b523ea4662034c0ab18aa082c10985752122049c4558b6901fe01a400286a901aa20c448b891311121514262838d0f25035600283750c262132034c00511c20dd44164005930e0a4c43e800500d2242406a8c551336214c055807b00fa24cc1098023071207142bc857b01fe25744a286ab0a7e119c1de88ab0e6d0356002829310fa0ad403480050526242446d838b0d5a21f44cd88530156020403f82131362035419288a90c660a3c1de8467224e25742bc83330f8e26dc4a2844f09723f6206ac29310fa02ac00280690426242446d838b067e1ab403d807f09aa31f461f80d505a20fac848823501fe089a26ac9b103c6236c0348005121222a4319838b0d5a266c42985810a921be2149c9b1000a214c034899b03ce02ac0d2820d052601ec03f807d089e25142b38f4b09aa242414788a90c8a247226ac1a510a6009c00b807d11b604ac0808eaa8527020403e85671e9d001603480b50b220a4c00280b50056423c15584c90aa2030428e449b889e18c43d68568852701a44d8899b12ba1aac05a80b3010201f44c385910b0213141498661093625142278f6d09aa242224dc95d0b021aac040807d0c7a126c43e85f31212063c1c78f6d0c3a417a2f9c87d00fe01f47ad8567831e2422149c95d130e13144cd8581016a164435589090526063c43e84d511d6251226ac08100fe418c22783791fb9126e2bd8b908527020403f807d1eb63dec3108f6c8337092c19c4069833601a44548293057e25144d88909051e261c2278909126602cc040807f076a10ee1d18fcc852722a415f894500fe26c403d807d117621f40448909051e312c72e406980d200143058293033618fc30583290d05066e21d88a918e6066a21dc19b121226c445d887d136e02d4059807f00fa0a3c325866118963d720cdc0b3076a066a149c5f314a9066e499819b1211075e322906483370e244d889b703ae02d4059808100fa198432583a31aa63fec7b391390c961b242b2898680d3001401580170052009c3c340058166066c149802904d600140348c348527066c002860b12120a4c1eb87ef012622a47658933074226c4147807f085e3f2a1ebc6990d4617fa149c19b1156242404988a912660e3432389b1051e159c6498cf685230c945d541d78c5e26c20cdc8db18ea13520cbc08908f5064e305842f0875039e62688ee818b0a3c477844f11c5021e1478908800b182c00280870b76031452a8092818b16ec52a80b301560ce45c1911a810f01ec03f80870c86093c16b4087816600a4135807f136222a448480c11d96024c147893307422d92002c0051e023b2a002c08100f601c403f807d18ae3b0c40d89b1126603044848dc90742371c6f78d911bf237cc6dc8291051e0a4c062849b07ae075c07380050326066c227910d010e065a6e4c07f00fa37c475e8dc898af01ec03f8c5701253b0e4d880b300fe00a476189331e0222a4782826b04de446c4db830b12120e841478fc49e0b3b0c3058283170724cc1298b829e0301ec03f8c569d9702cc04983b09a571a646954ec98992153c28f4ec38eba024a75fc8a513560a3c4814ebd86f637da3d7c6410f5d3aee018802f068d3ae632085cc9d6f092c8e14eb5822204f42a881829a0715dc1fd8d03090d3ac631883ac84b7190c200825a9cd30b5c72fc0d9013d38262df8247090d37ae12582d29bab0e6c1d64db1813627fa6d5c2010b5d29e61cc8a789b5309fc1e94da584d60a024a3c94712d9367e53c8105149936760fc81868b1b16343404d5b8822146a459c0d31165356614783849a7f0eac1c786fc907f192441f877a99c3141414d4cc181e200ca65ac04d01492eae127864305b1295612786430b9d270e2bb83fb09d11636258858c9383183c69f471783ae073c6da47138d7a0722370c5810d85035635e82d4808b011406a46dda3ea0f7c001468b98a615c42a7805509d1159e1d5834106fd0bf626386dc851b190c52a41f58c8217520f8c57909dd06c635791650c0a00ca0d4c2fd05490656317819508b618943fb868b2271065640b86c482b31aac1d641499c823adc0d48ebe821705440b181651b8101ce0f180730ae213942da408b845e0a7a039c07302b6030c5d581b10106483c039803d09a6165c1dd81490116078c6ab8c5303ea1c542b3810b113e03840a081a11b65) (ReplayFast.packedGroup 6 0xd7471480eb02de1bfa10ac4a3093e085471d40bf80ee17ec71d805f0bda391405f80b1015e02ac3bb8d8b01b61cfc71f8e2d1c6a125433982dd055225f40ea8e430df6109472047778bf61dda3bfc4291c7d1dde71d85ed085e39123a1c35d1c611cfe03080dd01791ca621a8e3881a7017c249807901a210943778e411c8609fc71a87370df6158c06946fb83a2073c7148e2b02e6142454246d59c8205cc8cf40d3892601e413e8e2f0df638ec36a80d31c591bee49185d70be23bb2069c27d1c5e124c03c873f0e6e09dc0698e311c8e0f141ac8d0d062a38dc2eb86670df51bbe03c84271c8a107471c827f1c6a1cdc36a8e2d01a2125402f81d50b36158c38886ef0e5202c468a473785be1bc2377c6d51c5a075403c84271c8a09fc71a80d1092a1cfc13e827701a638bc7188e47042e0f141ac82df194e0c5471b85d70cce1bba394c147078a07ca391ce2906ba1bc237cc27f1c691bc613b8e308dab10a4212841d1b16390414c8e3881a7034c14b46cb80ee33aa341c4271c8a10a413e8d8a842b426471e400b8cde177410a8077001638cc37882fb054e0a8210ac2df00ba1b2c4be821504360a9c1758e328c3b0d7471442978852362a069c2e30ce2034c13b827d1c6238bc2f18ca3083a109467a8e391c821d0c14c8315078a38b2131c21b04c6328471d426384360bb413e8e2f0552098c2eb87ed1c7a188471f8671052d183662285228be717cc7038429202117ce20e84231c2d15a687185678a8215342a38a0284630e341a082308a9718fc1948dea8a1711f41c6839315ed140628585010d4d15161d283ab15550a5e06982968a7f14fc6eb81531df514fe0b38cbe89ab2e8c5368107162d11f61c8839707162aaa238c16302a63bda21dc9ed1d9d0df61be8ed908e238fa1bec47308d638f21b9c05502650dc644c888c85930eac65942b58d5a3252149ccb7197a32e2146c429083a382a113c47d0591066e70c842f2031007e3189078800b007c31d860b01fa00140cd8b8483cb1324790419b803e039e3058cf0818b049c1be4069816602ac142819b050d007e034801f000a1aa405980ab010201ec03f80c5051a2da415a84690ad2255c4d588a5098a113c0738ebf120621e473f838d044e23540f282b71f8e0ce463788bb01fe3be44ca42278d52046c637829283cb0a342b488a5003e0ad40348903071a11a4073887916d2001419f822701fe31bc0f24227800a1aa411342b5851a15a44a088a5056a24b41c980c512ae0a345b48069000a182c3088541133e3c242dd83ef1d710ad61468092818b031406a8069003e0014309828d125a039c43c81f90be50a36002860b0c22184c146899e818b0014062861306e22352062c0d500d2007c05980ab010201f4455812318aa0ce41d88373018a0df40ad82b51232215422783a1031e3d820adc15b11110df62bc909086e7001430989aa856b020403f828f056a2504227843a8623046c848406980d22ff4002430b82f20a22034cc5500d10ad6147807f06160e847e24293925a240c4d588a507120d041d0823083cb0dc4496414989721692034c8c106d2001200fc069003e0014309898080d301a400f80c5800a184c481406980d2007c1b9854480d31e9400f837300d201ec03e860b018a15a446a887904a61c4c62e40c581fe007c00286a9004e005c0d2838f031e04ac09688ab16d20354073860d077a118445181b7018a20cc0448822818b0354002860b018a079c0f28c5502910796455889d113622242dd80732281039e4528ebf01ce250206ac6410525031635481e5077a11840d9401f86fa25fc00280c5002e01a403d8029003e00ac15a81130aea0df44c8857b00fa071409380ff0d5222ac47e895310920354450838d06210df6062801700d201ec014801f00560ad4089857b0aea01f40e2812701fe00141be88e711de23c426a88e286fb031400b806900f600a400f802b056a044c2bd88ab0aea01f40e2812701fe00141be88971316226c44884d5889e1e521bec0c5002e01a403d8029003e00ac15a81130af622ac06a857500fa071409380ff0e260014354860b071a13541be8833126a0c4449c44d58d52252c60c87e107de41ba1bec28f071a031400b806900f600a400f802b056a044c2bd88ab01aa0014354877f00d201ec062807d0e26182c7579058856b01a415a80c482b7217c0a4c929122e242c470828f01cd031e03d807f123903160a4837300d2009c00b80c502560df2062c0c50c76052403480050d5222ac06a80c702b6216c430887510aa0a3c227838d09aa21b440087910f4e1a3436a44d580fe0204455885510ea216c1478d270c761ff20adc069010201f40ad89191142208c442844f031e335c7a781e70ffa226a0adc069010201ec0ad84d5011214fc41688fd089e39b464181e70ffa23c229fc06900f601f40c7828f014e396c42481e70ffa264226ac8e3051e24f20adc07f00fa039c4718833031e332c7a581e70ffa24e2073c08100f601fc03e80891cfe3974227818f11f9031e03d807f107621a449b88970112039c7338c7903ce1ca2062c14906e601a40138017025a0df445580c510d2225c0738ae4818b01a41b98149002e009c096837d010201fc062881f10b6218443a8855089e0a3c762815b1ef90316034807b00fa2b94063853f018a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11bc701456392ea3cba020c035007e01046ed401b803600b4096453f815e082a289c02d00621ebc888450f851e0ada284c58b0b65141629a84071dce42f2281c571024613ac35284cb099a419c1aa437f8c4e1d941bf44a58e62096414b44a38e5a0ae224bc6bd0ded0b7612c86bd05ba1f2c1aa44959a0e3d7a249c4bb096a2f5a23fc53d1e9910f625c8674882b18f482a43e38c7e0cb434443dfa3c20d521e2c5d10d460d521dfc3fd1a210d862e0840f0bfd0c5e32282d8862b0f7c90a4303805e007409542f995ea2ba425c8ad68553020425480bc8197032c7438e7905523a0a17bca9502022d4a0a6c14d1d4e05746df414d829a054c6d642f397fe304a176c2ed1dfa054c6ec42ed82c605446e142eb8be610d4707410b821614fa172c61b07c50b8626489c285bf15443c642dd87f21004273908085b70e6c31c8e4e856f18bc86b42998c92183c33a42978c86174a131c28f06820eac1c6837e84af15e47b24229871a2bfa10dd19d02f9085612b812906a9074e32291c482c3190c12787b881f3345c0ab816702c103d618180bc81d711fc7d240d3874a0eac4f540cb81963f241598f9081970adc1568f8c8017032c00580f4815314c429e8b98801738fc0698e3b0016362c28680a881971bfc0058d8b1c7e1eb471f80cb0176002c6c580eb0b261ca2075ce3f001614146c540cb9c7e002c6c5850501d6032c71d40eb8be2216c13540d39c7e032e005829680bb1054372400b85ca002c71a82731c62034c722805d05da032a02ec0d31c8a002c71a805d0197391c426821b1c7d01760698e45000a002c71a80cb0e7e12441398e3100ba09e471780eb1c5a17746518cf501f244cc0ea8e430df612b471f88551c8103e67228e310bba191c03c87831c7a129c30140cb801638d41398e3101a639140758e2d05b60bdc17a82f11c8e38dc71985dd03a60854365400b9c7e034c72280eb1c5a03e471883c5001638a40e881510436034c7228673019603ac716826303e61c6436b8ad10d6e0c5c7198e37054e08a4175426381d638b42cd82991c85002e005813f01a639140b9826281f3034c722800b01f238a42138e3b194a098e21e8e4081f3034c72280f90437109c71d40f981d638b40e882df00ba034c7228673019603e410d8e4123ba124c24b866e8437034c21e8e4481f301dc7198361221638da069c7231c7e03ac716800b01a6073c42440f580160512069c6f901ea1cdc0758e2d1056034c71d83c501f205cc14c8e430b66125c0758e2d078a051c0f987110e6e0c1c10d856300ba1bc210dc077123638cc0b2d10b079503e6716882b0016050428685131c82390c2d98165092e210441e90fc81a703ac71680d31c7a002c20e8e3900c2012c78c849500be20ac63683c5084a39040b9827d028238bc2878503177e08bc71940f581d638b4005859b0b3a1b5472140cf8bd6197a037c5cb0501002e0058e2900de1d0a05fc2f304d501be71f806f0bea38ea037c0bf00de38da05fc0bf019e0b8471840cf8016187205fc02f058a002c714802d017609ac3a140a9887e3902037c7770017033c0058e47060238c418185ec8017033c0058e3505e638c417a85ec801701bc71d800b1c62033c05d802f04d20b12037c00b1c6201bc6c5805901ea38ac06782ff1c6e0be4719837b0196142403a80bf09461bd436b83bf019602a418a82dc80df03d471580cf001638c417f8e3705f238cc1bd8e3701d638b41e180cb015209bc717400b8a12033c05d80f51c5601d405f802f0016390c252806f1c761c0c06586cb1c660bec2f6406f8196178c6868e2f0d0638fa005c21500ba032c28480cf01ea38ac03a80f901ee02fc01786f521da17b406580bb05f6002c7198e450436098c6508d8b00de38ea284c0cf017603d471580f901ee00bc0ed81cf1c8638b40758d8b00de38ec2168e410a121652037cc6d0fc2144c72285ef00dd033e06783b91c6d127e3228d6e819f033c24f45f58f2a0a5a067c0f901ee00b4636826b019e38ec174c5f70bfa1a9a067cc6d01f203dc016826b0bea03d471580bf019e1dfc6c542e5905638fa067ce470946017c202807501d619c413b8e2d1c6a39140e783c5019e1bd436b831485bb39141388e2e817f0b9405f8e4705d2464471940bf817e12bc25884ab1c7e38ec7218e3d08521bbc6c540bf85ca0b6c0108027005a02f41528e3305ba38d42fc80bf10b117e619a865e8beb17d42fc42e59c620b9471982db005a0a9242dc85b18da08ac11685011c8210fc13b8d8a90b700c415c485984da38ba426c4af05ee1cfc002884c90ab109471d484d84fe3912338c27f04e6180a282c4411c890a6628282991c8a09fc71a83e51c7a01e41ee8e391c7e124c33884311c8121268638e2a8ce31cdc0758e2d019e248c37d85eb0be2391c718867100ba477214cc50507ba0a62282c4ad23de0aac2828e41109238c42f88e45087a38fa424c4ad0556144c30e482b819a03444154833803a4402065c0cf019620ae71680eb1b150c561718314903715c4277466f9c86338471e43158cde0c523f0c4411c7d1eb62148e3a8f2b09dc2138e44853338e42198e3e81d70a64075477786b638a237fc7431c5117b61ac8e36893f0d64718429984ee391471f843d1c820a642198e3882df0c0c68e84af005602f2075c0db1c62) (ReplayFast.packedGroup 6 0x77470f83c70d660bbc3fc844d088a111c25e80591eb63db431083ab16f5016602c8075232e43940ce80e506f63b1a0b8c74d054a1e0c2aa855101f61e5435284d3028e0ee40b884570f321eb43b6854b22b103960728cde82e307640e7874702e23e123d6ca8104ae028a3c1cedf1d8e1e0c76d47999d2a3a643c18e808f2b3d6c7b68f6f0f07188425a8bd48eff1dfc60f80bb006e0a945bf83ab1fee18847e9477f806e2dfc1d5900689270aac256903d0926307c61084bb0c9640da249c29b055612b405d903d214e124c81390370efe18841528fde8eff428c60e46e58d461a6488d86151cea1802179c55105360ae481e85550d461a6420290a721f21b9430586130c020bcc3b9c68704da446a372d0f915c614943b982f30dca2b8c87c86a90d661fcc3bf8bd30c62003c53f869116ed1dfe2c184b517951b96571877305e6149435987f9089a1b9422247738ee61de631785250eef35943fc86d92225118e30984628ee712ec25b8bd28e9b044409080328e8718dc89b473f8c763b8a146c42705191cde1038d568e5b031484a43618d5e0d82285c2a70a1518162bb8798834f1abc30240e5834e0392345c4c90d15188e35686228e530e643bc466f8cde3cc21f3c3dd07ce13ba009c6bd0306036c10880130799035e06b87568e0b1aa43568b3e8be745643ed445788ae1c1444f4439a1620682218c5730b690bae17585f3085a109420f8e0485d70bac394843908623832394d00b087e3802175c2eb2019128e34a86a30d36128a391c12305bd029e5a880a71b091c662c18cb2887b0fbc64a40a796a210f45a78b3b014e357a370c331241910f65a88b3b014e2d0c53d86470dc2151c21e8cf08db7063c5bc46d38b0232ca2f5c64d0ce116a63238a7a887b182c40a87f50d662d4218ec63508790c6e2dd8ca90bfe0c0437f40a7814e2d420ffc6ab0f25029e36985eb0afa07fc05385250b5242dc39183c7074a2c4a053cd850bd60c74598858b0d5215f410387191492029c36d88cb119e0f3c1e9839f0636452c1cd8aa48e3315d42da431d8e322c9c295831d1b0a1c8e2f5857d03fe42dc8bd83c6863b1c64593852b03fe07ec1038cc5216e07fc5a786a90bd615f468f87730c9a18dc18e47198aaa0db44648b128e2315543a64703831e44f2380c57521511bfe25886608ad713142ed856b0df703fc8aa46f98b76121a37bc3ef22a517ae2f58b508de30e8c6c346db83fe2d3c31a90b90ae62c722f5c5eb0da70dbc4f246698aea36aa2f5c6690bd62cc42a985af040e45d22f5cb511b0a19a42f581ff169e081c24685af164e14945a886131aca1fcc3fc87f10db2413c0ff8b4f0da61b6c3db839f0de21b1a36dc0a721720562369c6b5133a0f4a18ec31d154919a62f581ff169e1af42b885750ae62c9c5248b1d22e62c4c10386350d560f4c1838325154a0e6c1618c8d0fae08d41f7860b0ba919662a086d28bd707fc5a786db0bd6196437b8207198a2c4c0ff8b4f0b5a14942aa8b511a6e184c3b9866921960e8c58046f783fe2d3c36d85b08cb307ec64d45eb93ca196459385710b622d442f58659164e15c40ff8b4f0b5a12dc58e86f7014e14945a8861312911bde0538a4907361afc3228aa48cb307fc5a786590b5a1b6e2b984b7163919664f281ff169e149436d8b1d0ae616c45a88d650fe61d0432c81030bb62cea37ac39b0c6e201a378c58516751b6e0ff84b7169d196652485eb8402466a196c6db225d0c8e2a18ed083ff2d440ff8525064507fe5a885eb03fe16b2191c00f064629242f5832d162607fc58083a30cb22c9c59d818f12f62cc4332c54f0b59196659d83f1065a2c4c58083a30c76343c3a08c3c8bd70cb42b885750ae62c9c6628b1d167615041f88f091a1e398c23387fb217a0c72196c6590ae215d42b98b27163a2cec2a083f1098a249c5b58ef11cc60cb42f54659801e029c3be432386462c72246c571091917ae31f85eb0d661fcc3a08665163a15cc24283ef0cb119961f886599a1e2cea2f5c60b0d110c8e20a80a79492029c580818f16750c862b985b0863b05845a441ff8c7639c45a8863b0afa232c4678647063a07fc2928d1f0c163d0a18ec4b10c8e15c42ba8573164e2d44354863b0afa232c46786c310260c84305868906460c746628e6307590c865a8857d0bd507fe3238b510c7615f446588cf0b6a16343058321166207fc59385eb8a82347a190c5b5119e232c31d858d0c16191c5a8857d0de2347a0ffc8cf119618ec2b885b50b1a162c2648c530d1613a419086850cca1abc2f586590c1a07fc84b46658cca1b7435f4321864246f2378c53516a11bbe1fd8f268dcb0fbc79346d78a6a3d32175c2eb202d1b56321832522891b2e31789a28d6f31fc347c36506d22f12341c67b0d06192c326836916911a0e34183691a9d1a0e1b48b4e8cf719ec617864f186119ee325864d185919ce357851e85870e6c0449057058519c638086748cdf14d4500458d8b1a1a2232fc5bb1e41189e28f80ed2341187619f838b069917e631d85ce8beb0a042f7c2ff04d517b6022817c8bc70eac55e45998b3235420afca1f181a15445fc414f829e07440af45dd8cf61afa1c0c8130ec21ea434783808b3b16745138389144916761c9838d149d12a61cd838f15790c5625483148b37019c8f545939c0a)) (q (ReplayFast.packedGroup 6 0x15541d8c1e900c60184103818487431a946764277824e09da18bc09b062d076609181d886d7046c0be4213824e47cc0f841e98bda0db42f6836b0426259c05b80ad076224141d087830efe10bc21184290bf6111c3cc840712da154c2e584d7238607a41088f808f33185c4d0444780ca018c3cc8f1c842717b4031806106d6084c0c2436b86da0dac427421383c6084c4b385ed00c601840c181fb01fe048c3d589790afa0db443d8983088e24123d5c5ed016e019403183b106da25b44ac89050a520e847d7835d1e49084e4b3806300c2331c2f680ad00c60184109810b06da213a3d0c06f050d1e0e033806500c61e0a3cac0650f291e661ae8fa88f2b193462d89968f072a1c78f477f80ca018c0308de306ba36e2300c06700ca018c030860106b60d646db842f1e0d17b62f68d83115917b612985ec88e3018c03084711b761de60a88dd0861f0c3c26b468380ca018c760861f86ba3a9a2f6c92f11be187c30585ed12560dbc41791c313262174487838f0a823d3431789248c3f019403082848c030194031835b06b23c422fec5710b5917ee03280630c3e3eca2f6c0b700ce018c03088df07620eac2f68db91e3e10a479145ed925e17b448f88df075602dc1d8861100ca0d7430d8fb28bdb17b403380650c3232a22f6c6991b06432445645138aba042a288c62f0c9219d2284ca3707322a9a276c55109e913461c6838f1471080e1988202851b0a3470d8d3b2035126609187c08407080c1e942e9824643a462a812306ae42bc35284ed00ae0d141748caa85f70bec072428d99c60a347094491929e17b2174c343215d0aae32083fb0aee341213bc57909e108b631a8bae82e740247fc86211fa903de24c88b281b7036c1e94037985215045f8401384de09dc02583dd002600dc3b9822d01d205ac0b9814501ee350427586bb05d108b61398013006e0f74025827704de0184208850d05560c343bf403780960f7413b826f00c2465416285170a2202d405d80b1220205ac1358513217e1aec16f401387ba09dc137806104e6124401b919523de0b14376916f016a02ec135822d0a2615441dc801302ea048c28483fb079617cc0ee8683092a1adc2c084b9206d004e858855105be314c0098180806f1244139804b07ba09dc13780610ee60aac05a80bb0162129c133904d006e0ba48b58002806f41343a68037239633b40c083b9127d0aae1ee87730bfa0aac26485510efe048c08884d1217e00cc03f807b000a0b44065888306d222a2268d0ff0db91246139804b07ba09dc1378061220202ac05880db211e0b1415585fb0bee099c01984d10ef20ba4300877f0b361bcc248477f8ee61e3435e8cdc8ef3001c36e449187ba0b142488773880613863208cdc89230f74155803309a2423c28e84d309ca13841ee82ab07a61242213d01f205e109c81c476d831e25ea0cac64b03291da62b884f089df413427743c39dfe3ca41e18f1a8ac725d42b18e5508e63cf224dc5b90c92126a1b9cd2906e6174a3a3c74707220e645304747960e0e5451f4717871e0e2c52646e584760a02361c7171b8a07446d942cf859e0732336cd690ed20ada202c40520fd187e1ae8f288c0301840238cc08bbf0e2c51245d787362aba2bfcaa906ce274a0e2d0db0389152e2b986890916036425e44fd8d321a8c30044bd89163464242449393861a842434491a0fa0b7c712446d86521cfa22bc62f014d111e1d188a3101e1c22222c64b0c5e311a20bc54115f510168f78cda849b063c2628c9f22b50906120824d00650f6e10c82171f4d0ed605983b485ef132409a410385ee367c081810116550bde50489c5020e27a2179c2f7144106b60ac87bb0d560fc425a853b0fca16940d68c8885df09d48c882d083bb295c68941d98bce330a0cec6990a3d05c62a08b2882bf146c28e83e5094e423a07dc3a31ac1039634c869f0d4a2ea2070c369014d034607b814480b30eac36340378aa21a8c01b8699057208ac30b9040806f00dc2aa8551028e0164070852501a20cec20284c70d52161427e87a108da1ea48e388190d86187c82140e18a4a034415c903d0536038485386e5179a301430984b70ef1038615584ad057240f414d85812146431437290a7179d034615c903d01a2039460140d18572175c81e833b080a131c068858509fa11b43fd8d650dca3092068c4c70d5215fc27e87a108da177c3d491c70ff620643de904507b61acc2cf86c71dd60bbc33684b5082d016615c85d70556124429284d3080a01644d7815f135a309c263857f09fa1e8423685df0f5220643de918d22da3bac3e2859f05de076406884bb18a1016614d82ab095a149420280e101f643e402c90a717b503ee14d82ab095a038426382b9207a1494202857f00b213f42ef87bd214e1b9489f40e1980e429c07040e58b02428c3728c0a81c330045e890f920b9016626387ab05f900de179855105560a6c25680bb057240f42aa8525006e305460880591826184c85040599822016430a8d1f205a18841528fe480b31a8c34c860b0ee6180201bc551053640f415c82ab095a0bcc29286a30d32124c3bf8037206e347c220860b1c4e18041398686806f154414d82ab095a019c292903d016a1d3417984930efe124405880bb0d4a10140b88d11077e18f41f78033006e0a9407d80e101ee) (q (ReplayFast.packedGroup 6 0x18e8a38d648043005405b81e900c6018442780210172023c09380650ab60804085408f804202dc427801503d2018c03080f9197608042ae4021816e111c05b884f002a07a43b5802112b201942ba82010d7e339423883f10bf6250a032c0b7109e019c03180610abe0bac07c8ce50c0e0092010c015016e27bc093814c802b01bc0f48333016e018c0308021002a019409981d9109e26cc047815d025a042c2a7853309ad07660998253016e07a4099806506de01bc199884b00ce018c010801506ae0d4409686990f5a3b242be90a309ad057603280b700420054099808f025a1324056806700c60834461860c811f02b4031806106a603e465d808f0f5904ce05c80b70fb50196099836f026602dc03287c48267019405cc8d7016e41d2032c7a5016e02e4099881d00ca076435987f502b9076605b84fe82bb02dc03781e90666212c19288210d521bd2032c06500c230d2099c36f017302dc0108015025a07a4037806700ca018c427896d027214dc05c83c9026607641ac8f0d02ba3c1a0ecc13300c61e0c0ae8f248267019403180610efe36da05cc0b7109e04e40318061021613942d240b7826602e418780b70c1601bc0f48333064a09ec0ec836b05d213b41d842e983d204cc05c85250a4e0ba427a44ed8d661fcc35484ed024613d2276c955111e218c31b869111c90dae09980b906d5076603780b704f607a41928333026602e4187860b03b20dae1b584f483b3135c29e86b30fe61d043fa81d901fe0ec61ab84f483b31aa4406896b11261bd4433413380de07a48d38c6881731ef40ec830f016e182c03781e901720ccc192827b12aa223c31b881503b2019c031836b06a2218c352869907363d4428f40b9861e02dc30584d70a7a02e41b586b30fe61d040f486a900de04cc25d833304f621dc1ab80ff11fe136c34883ef0c5a32ba099c30f016e182c29e86b30ff61284037859f0afa1eb413d83508173076418780b70c16018c0308021002a02e4099817d03c6135c29e8cdf0b02203a05cc30f03d2018c03081f902fa03fc05c430f816e182c037830703d20ccc19289b3114e18dc18783b11b02235c1cb84ed0aa6135c25d87d689db0184031806f03d213b428981f902fa03fc4ac8325114e0ec446b83971b020c3c2928333136618dc4b684c30f2513b61d8830f0aaa13b2289c87b0762235c010801512b204cc083880b09ae01bc0f48333136612ec34143b1861e149403781e9066626cc19288a70c6e02dc13d860b060e0dac1ab8351132621ec07f86a312b212a40ac86ab0fba1e4c33b84c30bda25b2187c06f03d20ccc4d98325114e18dc05b827b00ce018c030818521d20ec40fc80ff10f60e6c29c835113261a9434c89590a3e149c4b684c303fd02de0f4806500c601840108015016e0a14129830f030a43a41d881f902660764289430f8a4a02dc03781e9064a229c0328061050a094c46b83971b020ccc4d98637046a201c19b830f01fe1874482430f816e07a40328061050a094c6c0806302fa07e403781e9064a229c43d839b066626cc31b81e3040e0c3a05bc0b70bce14e2300c2590c86317205bc0b70bcf01940308c32816f07a405b880b19f6130686787b6816f1cdc2ab8815016e02e61b485e709ae01bc0f483330982234205bc06f03d202e405b806700ca018c03080ff02fa0f240fc83330cc2180c3e58c5911a2231c3008794902b313c45b480f86d222fa29cc3b103d2018c03085390e6f076427a45fb8ed610be320905482630ee41e5406f80de04c421785fb0f4a01840f48737088d17ee03081e90e6e203a217c06f026207a40328061004200544d3842f0502094c09545a580ce018c0308cff1e5a17ec79a44ff8a9a14d441c413180de04c427f85a503b2203e3d287da8b4b04c43d284f489ff04c4037806500c20a040a681d904a613d20a6c4d70ed6018c030884f029a12ec25a89b309fe250a098c4d700de07a405681310a2607644278447024e08343c48cad097626ca289c0ad00c6018427a812702460834289884e826301bc2d281d902621f6e1b787c586d2209a098c1d903d202b409381308b4b01bc0f480ad09ea049c0918131841a0f4a037c06f00ca01844358130833b1a940ce44c18a8e019c031861321462df42be84c0826307a4010801502661f84098406f80de0184031817d03c61f140c1852500ca0a0412985a509ad1f2e1b488568b4b019403082870c161f2c1b486b30ff612842d284bb0e7e2342037c7c500ce0194030855f00dd1f16033806500c21f14037c2eb00de19aa3e2c80b03d2269c3ed88350f8a3394674895e901707a40318061040e05f23edc1e900ce018c1a983d30d4a1a64103860d0ab51f2e0f4806500c2256414382810b961f6c4d3887b0f9607a4010801509ee04b23edc06700c2019414082870b960bac0f4855f0fb621ec3f0c1f907a51f6e4ac806700c2019414082870b960bac0f487cb20ee0f4a3e5c7c5020e094c46b47c580ce01846688ed31d9e108c6d6477f86b21dfa3dec553076107662a881d9108d1eee8d383ce807b00f40f645278a4e251a3d6c06700c633ca3d5c3ab10151e661c7824c8bdb019c03286470c9a368c4d0436b83d2018c03081f906d505760318423085205742f684e51d4d17ee21a8dbc8bdb019c03180611e59111e83a88d6885f) (ReplayFast.packedGroup 6 0x10ce1cd838f152d0146219860b0c021e5c02886130c2210cc386880f06de2862386c6130f2e184402884330e1a1d545fa470d8c261e5c308805115da2a3c21987930e1a2f741cd82530a820fc43f3470d84a61c343bf47978866182c4b9470d868a4322219c05106d210ca32bc13d080910ce3f186110c160db46788b10870b0eac1bf42e986820a3c0c7838480a3058402842a18c8a1c32073c0e707260e4455340e795960e5c58a405180a2039c2dd80050c16094c3d6840107f20ba41b584eb001b099c119800d10320a82073c0e70cae014430980e70f2e10cc00284d70d6d1e5e073805108663ce43aa86568ee716ec406443382c2039c21986130ee610cc30580510b7620340738005103a1e5c129830f0f59207630980e708661ada407c25323851e5e30986a906da2b2c5ca8a6b0f5a10f625a843c886701442198755800a1eb43d28713a19217fe1fc834309d510ce21985fe8caf184c29545ff8c26039c295c36921a510ce0288c6301ce182c02885bb101a184c21984918af242c408e81f9039a12440e3443395a6142441040e782c2039a0c9c193111638042198e0c81cf01442ff80e70c1618ec69186810cae0ecc29545ffa236094c073800f1e4e0fbc30580510b7620343548369092a0db452b8a9915e228f212fc36b026f13ac1a9405182c2014440786130b76182c40e914104a63374320909d15ba04dc8e18a06826f184c305825319ba19045e385bb22820fbc3548a77192a12d41b68bf10bfe2e82028c81d04a60144305880f103a0d24309825f0a82447c1f787e7016f02dc1c48393157502de565838d16c1014609b881d016e094c305911f19ba190484e8051003a08044d382cd218e1c4a05bc81d04a604dc40e860b223e001430591c306a20d5c2af81250b3634ac3358273016d04de40e813704a60d441a285ff8c16447c1ab8055025a0d8e634880b09ed097e316904b19b904de40e82530c163374320911f213a0fbc2a085bb000a0d441ab88cd0d4a0cec07f8055025a136c2cd87970bfe34ac3aa825f10720e7c8948363026e148c2ab866b04e631aa41cc3cd1f5a09cc33547e78fce0d5a270c25309c120be2be91ba8ee70db45dc40518ee623a4028920e904f04bc005481d903a203c309882e903b203c309882706d2029c8258aa70d52207241ac369163d209e4078613104e20be1b4882b954e0e3458148278c16337431688218d520da40538aa7103b0f642b0826316051eee3dd83d290170c7c1dc45098a12202c1cd8a4a901f058488d80e7101e094c712480fa236094c4074819817643aa407c0e71e4e0fbc31d860b0a821a0432386a906da0da454c80a715ee18cc407481587360e5c51d480f871a0a3c5b5868d074d0876084811b0d3e08723e5c3f71d711e4e3e587928eff19043bf480d87f63ae23f1c6130fc51eb612987ac90170d241cb85088e23133437942578e22095a0dec33903791f8e3088b4a8fb70c944d347cb8c5e18dc57547c587361f923decb1f014e113c59e4783872e0e2c55d46f384aa0914019423f82661e0a02ec05d047d16d666e86bd223e16d437985b08f5f190c4b447ad800a182c2e883c50f2b16f42df84ea8f2730ac3198aec8de71bcc18d40378a8e00da3c1c4f50d2d14ae8fa87fc815302a45d3852b17351756002860b0baa173c20084708eff001430585d507ee0b3a3b5c55105c110162de84048e9b02c410847318c62113c742459d8b3a1cc41c7839b15551cde05885908d0701440e644eb82521a0a1fac57707fa13ac27483f509e90ff62bb84cb026613d41fe84f08e630e542ce472f8c7a1a02161c63905851a0e08b80328ccb0cc41e5461d899e1302303c20907030cc41e9431d8c960c7217bc38f07560e0c2c0818f070101ce629854f05ee03fc039421d868a0872301c0ff0f81135e2aa84d68bf718f434445ed8ae219920dbc3ef0367153c17b4073836601cc0db406180c2269a10ec57503f61cf410e8415008a1cbc2d845e7813615ec0e445a5864a29d46bc459386da46fa2c6c18f18bd14e62ba81fb038e436c0c04533851e14ca117c22f054514ce22784c7031e35fc2b745278d7a0b62289c319064e02f2235c0b10415018e2b1815300c6339c23584731b2d140e71081531e8d13fe2bc81fb15a9010e14282830096010a277c12723e5006e00d835481b303640514015802a13ba120c015048113d600a874c89db00542c64199802a066226bc0150a050b7600a82dc87bf00541ef44a5802a1292172c01505c90aa600a82a889830054690416f802a05ba07ac01501e911c600a8730836300540d84447802a25321d8c0151e31044e00a811284bb005412e436b802a4782187c01523a10ba600a9080859f00543d741e9802a322a0ecc0152105057600a9066829b005483540bd802a02f2019c015006504ce00a904c81f3191404d82d68173092c1928357051202de84683d2815b0054834408f8fc60c72037c3f52181019e00a812523c501966b28613131a08b2031c5931b2501868d387b6804b108c7dc40218b72270200ac1e9002a1dac05680250af2008410086bf0266049c10982cf06ad008626b802100de07a41928333016e0c1c030884b1042333431b86130a8e018a030c36f0041009605b80650abe00543b5806700c20bac67290650049019600a84c103d1)))) (q (q (ReplayFast.packedGroup 6 0x190c11d43358c76186c15f82618a9617ec3978ee5066a12ac05e41e18c5e192c3658d3d11ee078433a40fd90c60db413080fd075e164c26086038c6618bc565426186da21d44d4805101fa1acc3f8904f0ff21b6422c87f30e8232c415380b700a20fbc130860309b521d632189a9018e21c6129884b842a10041fc8c871095142e3198631157d0ebe1b6805101fa26a405b80c5075e142a411c63308fd198e5608ba1173a143c5ab43af818a094c35987f1209e1fe436c84590fe61d04153864304c2208c6574261974224344888b9d0d9634f447b83af04c2198c2884815897614423e5c62f0c622e5207ec63b0c3603f44d4479596ae0a3c56042e9975a0ba45ae47218c364462328c6331ba909862dc865104c11bde06289a884770b4c16c823b14e918465858b1100422c52282c48701aa14122b3cb6915a6121c282c7951a05085664381d1052e1a8c10a44058b761012167c393059d12be1c68814894b00e468d44558d76461a1c9c5bd0f950de635c80ca860b184428240cf895e033a16ec62f08a90ac63548fda853318bc14c409185fe02420f6c1ed23bd08e631c8fb0843322ac16e41d191561292098c6170ee5003600680b703a2318c098816106c62dbc1c681ed8a82151c56d413183a202dc10c81ed238607e486c81f92386094462a8855034e09a413681308433074405b8c6303da042408d81f906c6155c068818083db074405b8251001a315442a85c118c601440b085d70d661fcc3a0861722821bdc3d241d183a214940b080b7001a21c44e6856707360e34380854114a5074605b839318aa0974017887103a21abc267840f234201842af41d182c202dc1c98c5504ba00c415188710776003402884df0ab6185c7f18f4704a606941a483571f3e0ac410c82390e420c141bc8f77037606fc7c58e9f02a2074401f81ec90e303141c9486b8c2e16ec129914110d31e9402a82368baf21a41c785d690d3294c1c68a2a8a7b139418744df94de1f540a04393801a05841c9421b84360e6c1c68a5a87270e4c1cd838d09bd0e4e1c9838f06de27221c9c36f1371086e55c838f146902de05b800d02c2203c2ce40b7801a086c0b08869016e14942ce84ef23b21e4c1c9838d0a7a2d72277c1271a1107c62dd81e4816f00340b0886910d60144062855f0c2e16ec1298483223645047cf9111016e0a8c8188fe3097612dc1588ace818b049c27781f104a60312434c16104360034434886b13de27341c9886d8a8215344f9486b82c21674006486984a600340b0821b0b3a27bc3c980510d661fcc3a086170b764504411c3ef18ee136a3c9c79315820e345ab479387260e24557430f8c2e447a10dc00d00a205842ce830f0a4a086c2dac12709de45a22c9c36f09c326fc1cd89ca89bf0dbc4de430f8b3a1acc3f987410c2e16ec129914107de031418784df071a2d5c6648b5889bf3bbc6648ac2861f0e4c1c48eef19922ac2062c0c5061d120e30b84e0872b0e54564839b14d10e561c98395146906f60de8b55071e2982152c2a516be0e3c53442a5872a0e2452d41bd872a0e24528409981320154247400d82c20032026c04d008e0bbc14040cb85b20b5c056c3190549010e34f87ee801b014430b85bb04a6450488d8cdd0c5a19040068993119a0d5c47483dd195209a4021831b077231a47d683cf1b962f9c7a640438c2e337435e862d22360144021831b0b5a05dc2da40438b263d32006c61704a6337435c862d223616ec8a0805100861e948648c55119a03c402a800d0b360fe418d82371276159c7a640438c2e094c66e8641223616ec8a088cd06ae015402180ad04d223a41ee8d630e6a06f2056c61704a63374320911b0b7645040288c8707f21004056800d005201fc05580b30672032a006c36b001a00ca056c6170b76450420083f904a6337435c862d0d520794056836b242613021e1c6a70906137c47440cb990e0fe42008141006601ec0558ecb018a032c105815b10460f0c44a469790d23d322e1c793157d04de2e18136898301447a640ad8d5e27bc2a784c918a61a2c09a81170c4e103c20880ad07661b7426080ab0182082c880810b103e20b42c6883a8983166c26040ad98aa166c0564605824647cc34b43bf8d4a18141df486986da40fa433c4eb02ba0d5a1dfc34309d60efc1b5486386da0dbc4fb48618c961f7440988bd0ced1eb635488010ebe0db41b787ac90ab0dac42a485f899602b21e1c1390785217612783250511216e72b8a9d07262c2210dc9cf072627d2101c21b0af6080a3c1c7831055216637f8f8e90af215c52e838d146d215e1c7839b1575086e0fc821a8493092400d420383f242b410180a090ab111c01680ac909f2f045ca8bb30e622ef2165c2cb11e921361038d4290970dac056425184a229c2219c43314460e3451d4849871e1632423c369149521065a2853d16510e466b683990722299a41ec18701da061241cc39914d520864c78962903b2074519838f156d20761cd838d14b10bfe1b48d7484430ccc144828704420bfc1e640ef8e6603bc1a948199502073212ec25d0fc51f9e352834523411f8e1a88357024a0daa285c36d06de27dc4f589cb188627ca23ec47d0a1646ac54c47978f2e2b023d6c9f71396098c4f5479796ae098c5cf479396aa098c5c9401b8686006a386c01d0139) (ReplayFast.packedGroup 6 0x151c7a6404581fa01140ad8042808b0db4022802b01fa2e4c0218bb1016e18d42368bc0816f12645cf8cb107de0a94887404581fa3adc021d18100570db4015403d80fe01ec16b402b8056010c07e803d008a05fc0e881bd0c0602dc2ce805101cd06f60e8817f0b3a03f4015803d0086011402881bd21e23d34319865083a3010c40780fc816f02dc3cb87650cc506f62b985530c7a10c477983b3040a1afc2c5845d0e1a47d20bfc0fd007a010c0adc8ab04b202a408f810f03a20fdc39740a984b219141aa80a90d46441a054c25911560d541ef86a3091101162bb8722808700f401580fd00a2010c022860301521e143b581d481cf15047a640a9808600ac07e8051216202a407e802b2162010c022860300a211f424a847f1c490116021803d005603f402886a90ed60114073855306d21adc7128a3d02c2093c317864b0a820bfc32d8fa11a7e1b2c33683752255039e24a86b72392058435982ff09761fe436c8510808b03f4015803d0ed6010c02880450153154c35b82191c49011607e802b007a1dac02186b72392058412782ff015203e2021c03d005603f4028846d0ed6003c19a878506d212547128823153100f61b6815b00862b4c354803d07b215842e1805101ce056c0218ad3007a1aa41ce86d9016e08b4427403d805600f407380fd008616742a981fb0aea046c39e81c7008a436c0bf415b86da03f401e804301ce08740ad82e481cf0db402180e70f0a06f4028829881cf0db40de8051053203f4015803d008606f4858855300a2216c0738219860a31c20dec36d001e010c02881bd0a161e140eac2e91e9906f607e803d06d222c420a404386da075401580fd007a1aa40de82191156096402187cb075a201c409879b196205341a88357065223a434c83dd225a35aa021c03d01fa08644078042843306f40ea80511c4a295c2a08218837b0754028839104ae21140de85410d6601443f987f90e821b64116832884af095c1c8803d008603f212bc39103aa014453187470a821acc3fc86d908da08b412b439181fa3adc01e81d5005603f4028800f07220ba435943918aa61fcc3a0830506532e845ca865917650c163f8904f105e23da174c5411c490a663e586a906d20eb45838b150fba08b20eac03d005606cc32183f9058e075212bc839162907563fe81af8766000a01ec36d035e142c0ea803d0b3a151c5328ac70d520f642b082e883ab0db401e80fd005642c487841af86da06bc01e91bf093203f20d7c03d0a8e125201ec36d00a200f428581af0b3a3d320d7c0fd101e00f4285805108fa3d3201ec0fd007a12640ea80510d521acc30887f2807b014418280510d661fec25087f90db21fcc3a085d903aa0a9c01580fd028e1d1c0d7825714c60fc401e84da84af1d1c0d784b50c8603f42a88161049e11b41c8913b053240942278bb2835f34c4587403d8d6a1c9c25a91cd08f606bc01e41d581fa3adc02886b30fe6075412b90dc860b3d3412bc63103b9075602886b30fe61d0401580fd04ae075468783f1160e0e2c5aa41d596b62c3201ec1d50079095e8588d72843318c47a6402b86da00aa021c043065102a6145866c805702a410c802b060a0fd407e9123016e014435486b30fe6184430182570b3a05621fac0fd0aaa15c4091821519da481c27886a5099a0fec0ad815d06a90cbe06a8e0907e908b6325822c860b0c141b48b0a860b0144054802b060a180c3c286d6865b190406a83fb138643d41fe4305805605841b486b705fe2c2c32482bf8b720c12015c32d01fa0864197825305ca1c8400b802b057e100a196c32d065d105631d861b1e66485c691823e865f0864054805106d22c2c458846d04c21e1428586d684c318ec30d8260865318fc3e0824b06521fbc20a811f05b20cbc04f432d8432181407e4219815203f4028832d043240fc35486b30fe618442ce86970c66180c328c88905c918463a088ab04b232c41a8835707de0d141a180ff023e00cc26d83f7108a3ac45c74219865a02a407e80510246085410c859d0d2d0b9617282530d461c1a10cc2150c66142c44483be842b08644558259042a1f0c903840106d50cb605480510d5240fc1b48a3d0d661fcc3fc874108b2194454c87ad02c23894308863b0c363ccc3f988b101fa1aa46698d231d6213d415581dc815303f440780a884af1e548be866d173902a61b480fd015201445858535065a095c37b800f0d6e35943f987f90e82116430885bb0c2e3ae41f78d0f22b10cb61b48b0b0a6a295c12b832d0ded1e4e1c9815d059d1386325806484af15d40fd811d0aaa43ba054c0fd00a2095c05483690f261acc3f987f90e82116427086f708fe18cc40787ad8f5a2a6237bc80f1c49138612b80a900a21acc3fc84590fe61d041b480fd09c21bdc75b87ad9616427c127816107de1c84308479381fa203c24a46f7901e11f2270ce2502361f043c94257a07e0da402880fd09c215e408e86b30fe6481c06288b10dee0fec681871104ad1bde35483ad001e1f2a270c0510d661fe422c8369001e031423e81610c2103f6431836d09c221b407e44e186da1bdc1b788751396138431987ac90eb0db407e887510d9212e12c88ab10950efe1df83528e5f0dac1a84593881e152e2af91a083a71e3c1d881d2865f18fc057832f01ca0b4a1d7c161049e)) (q (ReplayFast.packedGroup 6 0xd4435186a5001a03340eac4e90d7a174a066c00d0083318c2ae40259a020754066401b804a006c1fe8395042e010411e872508320d747968dbf08e60fca0eac15119fa36f200dc025060a006a0a2c00d04b20d4434f81450ae21faa0a2c00d04b2190c1a883430d321a7c3528c630782051416982fb175205d610683ca828b0d441ab81290d46121c72f406b896a12ec4fe403b94160a9200dc37708261b8c035870f00760d74728400d801a094c00d8789018742341ab401b8186094c00d800d06660a2430c837481df37847cc84291f2d030e00680c3028a03bc13c83cd22421a1a0a2c0c3001a25840a2834f219105161ef82070aae109a077c35702ea1e22068c35106860dd2061c61b001902e605c8de9084a379a05cc42d087e3eea026ca8906b6319c3108f02809301241ae83591e4901264088fae801b0124006804d140a137c2ad81d505190136006804901720bac27b827906a20d5c139834501a203fc0bc827f0ffe0a7c0a2877f009a030a05cc00d009208742ab80b904a2094c1a8835718aa05ac0ba8855079e0f4c17a8273028a03bc14f8c310c1e30b205cc00d04fa1022026cbf907e22f8a006c049009a003450280b90436156c0ea84cd143e12647a6400d809a012412b8c69040e1ffc1ef80ff05d6094c1a882850686086c2f7800d181a2fe45f081fe85d72fa4606852917f1095e0268049043a094c1a8835705120a141a180ff064a0c7c135800d152630345fc8b8b17c2095a026c0490c16094c1a8869f0912281402682eb085e074656981d0804b00941fa42eb84a60d5c2448237003a21a42ac886b05720baa244c25306ae03fc62a860b0092094442a84d7109a1ffc292821b0792122226bc25318aa094442a835701fe182c024821d0792135c10d848889af0d4434c869f0d4a0c9404fc643013d074626181d083ab01440ea44cd89be140a261c21b1e99126650e863713a112265698f4d181a2fe40ffc4c303fd109e4328182881b28342c28a10849b2a4c5fc8b8b049a307a061ca9317f22f843e28af280ab123c640404981860144024855b0cde015426f828d851a09bc13e829e87b7100c1ee866a866b00bc00e812c849308dc1ab4055818601243378249001a094c3d2823700aa32bc320837500a20c4e35486b30fe61fe436c83da85071fcc3a087f509b6175c403420d815e0832024c0c306260cd4024835106ae0d0c0ba800d028a0f2c2f78282828b01241ab817902d60144139831f053e2b145f3404980a2012413c826f09ee2f9c2ab8c5510aa00bc7e1814506ba3d1a19ac313066a10261ab81751b510cd613e831384a60d5c08f80c300a21aa4189820717ce0cd40068c5510aa1acc3f987f90db20f241e683db860e0c9456983ad103a215c3248676879319041fb8cae866b0c4c12983510686030c1e4800d06e90c4e1b184888187030c129835106ae1a8c189823700aa1742189c25306ae0d4435180c3023e18042e88c5d0126166c35e831302f2460c5f3858f21f2109a189c357062605dc335431386a20d0c1e782850bde44841eb429f9e8e0d747e140ef89fa34ac20686608187182c129835106ae0cec06182370ab619bc26f804710d603bc32d867b1e92054c71140ef9442283c5048a1b0986101c35585b90c920c4a061c25306a20d0c1ab861701860f4c0ba837481870eec1a4814706ee1d64204825106a20d0c1ab831f066209fc13a8325053e02740618177040e2f9c1ed40c387760d240a3837708261b8c2c487150eb210241a884990b2e03bc06880c3066a1c3c01c8e7306ba393224ccbe70aae0f6e33d865b1f42388c1ed8039047912262ab8d42813f0d5c08f815b0f5e0b4c04f80af175110561cd853287fb37746ef841d1bb50fd66f48de5083a379a1efc35301a205f2012c025086a10a47db4025804a3eea1dfce7d086a39ea1cacd931b3210746ca4391855e0baa194c3291bd10a361ab8047046d064e0c9828c866b0ddc20986e31a361c3c725835d1cc90c160a983051e5903363bc8f2c80d70ddc20986e300d61c3c0668e8f08463a32194c3591bf50c1621a84231e6907ce1bb84130dc6346c387832881871b0c1828335018607ca1bac5f5079907ae0f583cc86ab015402b8356866b36341ae8d8e865339bc2148e6a860b36d41ae8dcc85ff1b44880812906ad0ba6325867085cb43541c0809c854b0a942a4852f141d0a9650b8537180d0a6635183ec826f1a8c2e0813684c3271469f89f084af130c12b41ff98c607fc5fc4257871e07fa10ec21d0a7614a4601421d992e2fba10cc4b707e2065a10acbe102b60faa102c5cb0bfe0d420eacc310c1e1d544358c2c83a32a4c5fc86ab01fa2f8410d8b8b0b1a307a0dec92307d905fe65884e5042903f6658825910d1013619287c10496013411b40e79a0603541fd85770c82481c247804f002a382404e80b1242a429a022c3ef05b5010e06a8d03090e0444090847080570db402181bd008a00ac07e805112522b240bf839501ce07445cf82611782150487b40e7808a00ac0bf8395159224a402181bd01fa014490284d701ce2e7a0dec36d0379074606a81d0837b06f4022802b02fe0e5402180fd00a224a45648bb703a22e7c23f863705ca2f020e8c123077d06f61b68045005605fc1ca805115922edc90280b682ff03f44078042816f) (q (ReplayFast.packedGroup 6 0x13941a8869f0d4a1a641178343190e219c3518129001a00ac2438965061e196c2ae867b01b60ecc015820f00360f940d08063041a04d4069804d1ffd04d61ad802481b7143406d4109857247bc48a4025804a058c0a88db8804b3bd40a98dce802301040c580dd015e004200dc3b30036009406940ef86723692068cae10e322ba2049c4b90fad01ae57a8c31171a310c5fd40418da24404023835680232ea4168400d8022003462a90c904a61e940a686990d464234020817902d6147c09a8da90ba10106846804700810046008806b134e1edc17a800d0e02154c45d825d0c0e00bc26780bd219204fc2c5840b19dd01ae006801100d61a7c0848353024e157c077406b802201ac12c864306ae1afc0e187ba80d7024c008825d006200340a680c501a207e4035813704a60dd209bc00d0022031404981f90abe04940fe831f219202f434c8915095a1f9a068c3d30126004412e801d005e00340a680d10f2604dc08d91c302fa0b2c0e2413780220314006806b063e088a068c7a50126004412e85bd005e0034062811b0abe0cc413d90c907921a643f381350ba6431c647406b805e1abc2c94011826e004201bc1550c19004601b800d002201ac27b83cd07a60824092877d0c761f642d585a70d0a05bc28d406b86660042012c305004900461298037001a01ac192801080d731541a886990d4a0d5c1e980d102aa01ac306401190160c7c1ab8f5906a20d0c83d80370c0e31541a286990d4a003463483cf02aa06ec30680bd08221fb420581350e3a47bc135820510ce2454305852500220cac0e840558d761ae400186dd00a900de01b81378d3e4322067c4d10952297a045c21b1a8a093201bc037011605d2035c0cf00a60d3c121806b0bd217dc14340cf851217c41404037819e00dc62a813706ae0d4c3678345026a0cac1f2815c826f00dc0678c5501160c947ac82530fda0d4409a832a819f033c62a8037219200343528699068a152c128885504a60f22067c03704a61412045c483006f051418f8331026e00dc045825318aa00341ab83510d4a1a641a180cf023e111c20580bc819f157c11b801d23de02e6186851c8117094c00684c918c604dc01b87ed028a0c9419880a3063e31541838f7f07760d4410286990d4604d43058275019e1ccc04581d50a4a14342b380b900c619ec106821706ba37b205cc6a90d661fcc3fc86d90172215c7a640b98cf212ec25b80090d222d9a01bc137028a0c7c11181b1026e0514192833101460c7c62a8f7f001a182c13d827506a2053434c83450116152c11e83ef001a0d4434c83450a960d5c0a786ff028e05b407f83bb06920ee456980370cf6087419481f3006a3a7201bc25703da00dc05c8b6f07fe0d6447942578d520a0c359423d86ae05341a88699029e0d0c08f84470d46197481a414f829e148a0d8c137028a0c7c0d8822384a608161a8828503cb0d0c13541b1801a13246318c5504f60d5c1a8820502521a64351836b01b7036c81a413798aa00340d8840f026e094c1ab88e9061d04de09b81e5068a0d0c43341b19efe06c430b8253001a1abc1ab83510d4a0d141eb854b063644847d68518836331540a2800d026e07941a2834310ce0074111826d04f606c2111cc55001a04dc0f286af18c61f9c29e8356843b40ec5f284b5185105160a2817584a603420a2c1450f4a094c00686af06a20a2414086a50be20f4c0b6d07702aa147a0a7c16d0a3105163d28c6321920d0c1a78281028a17bc0ba826a828b43241a78617051104d61aa859a824b05543ea813e81df13bc2b4822281b7421401782c6819b02248f640c387ba423a00dc0c30036108c21a8ff081873fb46fa84291fd501ae6a4861d0065019e1be843b1d9900e614a80c2801b019c01c800d06ae09e41e981f90529019e01c800d0236049484680418702440201cc039001a0184020855680773cfc4bb8dc08073003403380390af60fdc3e3825c8073019c00685b500720d541ed403980ce003401c857b0b960fdc3e387e28073003406687010076019c1aa806b0b6a17242e5909d08060d5c0a083dd01b6088c0d283bb01de013470b8f3f0072053c46e8f8881b7019c00685b5019a42740a083570e0200ec11188dd0215019e06d800d1962024c12985d1078a16fc2de806681b70034066800d1962024c12e803109be09dc3808be704a6185c1c88375017609d41dc8048819b046c6ce406b801e003200dcdf7083a37ea006c00d18c6006c17f833101b501360358a15096e27ea00dc00d028a094c1a88357012617fc066800d0ae2094c1a8869f0d7e087414282810cfe0c7c0268d4d019a05141298093001a0d5c09483510686097c10e8281009a0a6c2b8869f0d7e0a1433f860b05ca1a9409a852507aa18b4351869918c6137c26983490c12141414d83bb00360c4c261404d843a094c140831f019a00342b883510d3e1afc142867f0c1605141ab812905ca1a9409a852501260d0c12f82a30d46318c26f8c8703420fb4067861712420ee4195801100c60dc41b7840c80230cac189832b041a00441ae804c843b094c1a886a3043a43fc1e6421d84ea174210bc20d02a60d744e289ff13a602241df420d8ac629cc5b68ad717b20a3c0c78ee880c7287c0318be283ff283c2c28a12819b0034129835106ae051404985ff04a6) (ReplayFast.packedGroup 6 0xb0401a809f147e0e5c514403580ca12dc23d84630cf2112415d803500be0b8c3668399015b078405340218056014400883bb15a60082047c57d0919008635987f90db211643f987cd1e9a02b404781b7015e02cc1cb8a2d1466008451a40b3814e20fc52340af87360e64053883f154502b604f80ab86d228fa04fc39b07322a6a047c6b30ff21b6422687f30bb2019425b84490cf211ec01a82e305761b341cc80a70a222a8a043c547165d01f653e82f716e901b6509844f13fd01a62a887b2809b0d041c68d588083192422782dc807319240f38038807f15c49034039811e052201bc655013900a65e183891715008e50f864b1441006e30d909a802f09e4344401184a6006c011857523f6006c011801104ba2e24055800d0056005c02080c10cb60ecc8e7867b10a63cac0a98dfe802300c400b865b0036003401583b30046165c8e7867b018a094c407835706a21a9419d869900220ecc01591cf00620a8c01c8d53007e00a42a1855b2009004612983510d321a947ca8357101e35540d286430022032c6ff81bf03823d9c7c381cf02c60322014c02b239e0ecc0188575054600e40148f87006e42341ee806c805305440b18f2b1bfe062c8c781250391005e864801b101e185c00d800d002e097405a80b30056198401440178f4a185c351801707ba450200bc01b024e185c1a18017001a0f5c6958301005606a439a8d4d239e027c24181610cde156c19c8a81010d005e86480230036013400d80230d5e185c1a1800d00fa097400b80ab008201a43a2802b005101f635786a50c2e0d141b0840f034e0c0442c404d8236154c29c401786861a942ba825d002e01ec060860d022500a6002808100fe0ecc4d891cf02e5008e00d800d00520974011802b0af61cb44d88987128a266c6a3895c8053006c007802907d20f7403e9140805301f400683b3003600ac014804d07ae432203ec0290036185c03e409f8d4a0a6203ec00d00560ecc026d1cf0cf60314407855f0ad24012014c00d0766006c03e809f000600a42bd802304ba0f741098587009900a600d807d013e00341d980ad04ba00a403f80c10e8a008c35e80c7005626c44c3894511520b9c48440238622008a056c01b001e006c03e83dd0426013600683b30056196c8e7840f0099027e04083e504b901f600d880f0036003c03e40878766021c7f38e8b055a3f42043c3b30a8a3fd47fe90031d1611bc4c5407d8036021c2da856900fa1cd4020407d801a0ecc03e808b8056473a043c01b018a157a012c19b0882333c708401b80360094128824b02b6190c02e87ef06861a6434f86a5015a027a036cdff1fde10d47ff406b8c962fea02ece6905a501362ab8be70b1e43e480040498e721b92012c02504a6186c4b04025803600341d98251004a00ac1298483079219ec8e783510cb621546a9833b1362242461d88a8804b006c0128605001a16741d9825306ae0d4434c802b042a473c024865b0cf6354c37e4049861e185c3dc88e907ba1af46548d63063609a439a8339061616b2023c289017e0a12012c25306a21a8c383802506a20d0c00d8357023e011c00683b30092473c03582a3009a120c1e4808b0cf6196c2238fd7010e22a2026c0a520763e4c7fe8e891f9e0acc0f6402586a21a8c3838024807f013456f4025808e155c00d835702ee05e41a883430d321a9408f810f001a0ecc1a48049239e01ac151803f09060f240128787029d00fe052903b1f023e4c7448fcf1bf6129401f82b300b90126006802a808f318c00d4039943e27c451088f313a500962c88737017603ba00dc025008201b4024801b004a00e44438025008201b4023804984a60922023d0c9004a010406e873f004a0104055806d06d6006c2b89207004a0104057800d076e0d0c00d854f01d213941a7830f00561cd413591cf0cf63192013c5710b610096012800d0156082c0608027021620c41b68852804f006c0128017004e00341d980ab0416011c0968571016a153c2ca85b0804b1e940248025001a0ecc19a825306a221a439086a50d320c3c18681090056196c31391cf0cf619bc802404d97f230ec5b840498f4a0034024846b004a006c2ad8253029a0d4411b88690d32007418782c5006d01263d28025001a0ecc1298351046e21a43518a8d061e174c32d862d0056473c33d8d531f0e37fc0b18260804b00943f7824b0f8201340bf80258036009402483a106a50126012801b0ae2045c024871309d101f67fe8dfd08523fca024c6a510bd00963d2801b0ae200341d984e5004a11ac29f90d500aa1df4129830f0a420d440f28280804b006c27284dd0252045c2b882530a0a0c3c238835106d616c48a181bc8037003400d80ab076a010406080b5041e1644024802505da0eac55688f08093210c416881f05ee20ea023c0c100f601f414980d30752207a00dc01b01fa006c3f7824b0f8201340bf801b8036036c3d2800d076604d40238d25046e09bc2b48048826b00341d9802b041e0c3408580d30ad2274c4f88a1f1a9608c206dc55f00371e94129801b009a0d4200dc25300360d5c272872080c73c8c0a88f808037094c1ab83510036013635186a50bfe075200dc3510d3e1a9434c822f0d460d5c00683b30056139400d80410316037439a8487061e19ec8e78fff1fae23ec17c401b86ae))))) (q (q (q (ReplayFast.packedGroup 6 0x4292026cb87026e30bc236804c826f199c0ad813715220e3c11f862f1859056e3568011169904de118804d06ce200c50d407387563de2026cb87009a308c11e8a9105ee306a026cc2d00e6302460d800d169a0cf411e8a9115de26945c3818f082a01345ef87630f360d9c50d81bd03922fdc0ad85da80e7306c09b824317be2e1c577823d152202240068b4d031e01cc2b88bf70e521c243af915c80e708f4548818f15de0e6c06d857d075645743cc876717ee11840394243826e154c1038430826f003409b8b4c847f0eac33d86fc847b2bbc0068b4d0d5a0cf46168b8718760d9c1cf8c17143508ee044863907b20b0c25f8237860e42cc0dc4231801a2d3209bc367143504963568124823b192c807401f8ba61ae4353401b802216b400d84970055006e00d85ad0aea17f477985b303c604745268b3f16422cac26283f1003e1c2c1278aa8803f3bcc59085fd16560fc42d68b3f098a15d45268d370b66040c1038ba5014e18c4227801f077a06ac23c411d8bfa34dc2d685751de616cc08e83ef1e4e04dc118810302b6081c5d28237020e0fc4539423797921cc40ae42318b5a17f411b8ef30bfa16b408e813707de3c9c00d85750c8e0fc45398bdf073208c43cf87c90bb6107c21b8be30b72179209bcbed07e22f6208ec01b0b5a15d42fe85b3023a08ec5f68a83020e08c43cf84db0a86284c1038f54823b2e9409b811d0732081c1f189c5025e040c2e58322847717f400d85ad0aea16cc11d8103040e0d9426a423b84621e7c26c8237892e3892118c23509f608be19e834c803716b435e85fd1de6186c88c801b0f721bb4025866a8453160c64e8eea823f047c8928b3482831394904403b83e6465415c802f028200ea0a8cbdf1aa22f920a7c14f155104760a88d0b149901260b086d505220c9412780bb0091025e02180d507f615dc0fc8097023a091400a407f80fe439a111c2630756312210dc9bb138e0b0c4ec4217875627c210ac3ab0e31084e008907c841b1c74340420b8a6236ba07dc6ad071218bc3258195024a2004409875f0d92159407d42058d5a0e641ce41fd93a60a3c4f841f3855e0ae40588832829b053415c41e7864a093c18b402597d62fb42c2802483cb190c2df82470ba50746350825b0265073e14582b6839314a45fb4149829235f458241c58cf6196c81941c38c86093c36a91910b4907062038e90837f15c42aa823f02660fe427441bd8aaa05ba0ddc54f05c106de88280d91d5a0a220d8caa90c6e2d4a08bc6a91e9a0eb408b41ad8c9e029a0bfc17f0b7e20320d4c5b9074d069e083879d0db5066e31c81ac804b0094811417f872613d41554179808600220bac637056105ce0568f4c82e312ec0b2416f80de124c38889c282db16042cf88091aa10596307812882c7190424583730d7603c20aeca93020e2fe20adcbf7020e2a420a8cd0b1ed1053e56f81071471053618183e682930e241c58b16828b28e408089d2827f063c59f413794f22caa09ac717160a0e6452f412d825a2aa41c68b04825b0e5c1c58abc8253193462340c78aee121203fc54d018d01ee03f807b05a9049e11280328233482424740978232025a092c38b075902ae055839901560e5c517411f86d20db4585411790261f742cc9050822702242278e96821f150456c40ad956a02b2037c4cb00dd042e317865282130e3c38140fd8b76195a077c27105dd03764dd838f13a9036e2a98ea281a7046434140c98e961aca062c433095e0e642ef40218d521bf2004c02b0042190c0048161064a1f8411d40bb8daa0c941d781f902c9008600480c5002201441b783690042003c06383690d521acc3f980bb1cc61e0c1d64021802203141b48e63005601447bf802121ce02ee7318f4d0d661fe436c80ba818f021c858854713c103160048061005502ee05380ad063a02ea003c325000d02fe1f7830e81772a6c1c68af8804320ac01040b3a22a1bec2ed40ad84522a8202fc05f154e18e458f40ab953e0e6c521409f81ba0b62032c3990759017e31a86371535002601580090c8635e436a8161008b0c94024400980563dfc0044021965211fc5a2400980420024008804506d205c2022c36900422b4c004802b0022014405380450a822a741cd8a40808b1aa405d402195a60044028802100562b4c1dd801100a21304055804507320e5c2708a28808b1acc0228065147d011627080aa801300ac7bf800900be011400883690a8e2d12022c01100be002441a83690d52468c5258aa70f7a01140d9405f80122b4c015801100a202cc0568011001201440158ad30166017c04f40b381660da435480a701770eb443040b39e721534057c0af07320e5c4dc40af938e0e6c4dd40ad86d2151c58d405f8a8e017c51883971489017e1cd805e8157029c1cc80ae813f004407080110d520e74229845b013e113c3bd80ab061e0fbc8a740ab86d2151c5a0409f86d2151c59b400995a600440288009004314247a6400980422b4c008805100121acc05587f315a6027c86e400980560eec00880510d661fe436c80ad00123d3418e80af9ed6029a056c7f321ba01963f8904f0ff21b641cd8399110221fc056405f87322a82010c05100220084284803595a63d32010cad300560eec008805100421ee418783ef0d661fcc3fc87f10bb2113436c904f21ba) (ReplayFast.packedGroup 6 0x76200fc00f00360c842b9863b006e446c35f8d710d3a1a6c34f8031003e0c5401f403780360c842b9863b0d7e117401886cf006e1a2200dc61b010218ec00d868901be1a0477285ab002a081c05e84ab21861df2040c63b00361a242d5808122061df200dc63b0036169c27686890d02020488185dc803718ec00d40a380560014454887d1362251408989868037006c340402596d6009204ec5bd0ba5013e4ff8d89138900de31e85cb0c2a45840278036807f18f42458655097900ee0a382131efe004458283410146051c04e857f015e00fc02681311a6e00ea057c011013a06c45a981470afe182c30b804d00de029a051c147002202742bf81530c722c141d580a316a612dc057860b0c2e17ac02640af828e00440a98b050756028c5a984b7004215243698b3e8147051c7bf8212813b051c01e406f871a0a3c1a085b90c92143c2f0837e807f00841b3836f00222d4c01f8d35102e1b640378815014d01be1b3836f0022183c5a9403f80220d9c1b783ab1609008600a802106ce0dbc0088b468043285c1b4801113c1006600880a6802b00640378021138a084c0068019004200544ff8213016e27a419e8399005e27c451089d30756287c8ff8c930fed005600a803d8386084a00ac0210032274c0108019002a28846788212802b01bc0088089004211a40db812b0ae2006400a8235096e00fc1f781b3061e00f4026403f856a27a200ac019002200844f4833d00de0224095809d00320084109801113d212dc05180ff10a618e4044839b007e005418380cd0e76119423d83ef10361c4418740158032008425b8571002227a43568853042618e405782092326099c64483ef002a095418740af87a6084a051c08907360d343a787510296118411b80cc813b01bc0088089004200644f4833d04260e6c026809d01fe0d343a787490ea2052c8278461019a06e418381e322620f2a04ec011025615c4629803d941e04ac0a6860f03810086109800d06d20064010802f13aa0d044e386a900770eac0864021803201bc10986a90012276411a824f015e271c31c802104360c1c1e6839f13be4532010c01900de00244dd89d9049e02bc4e386390076276c04482351052209410983bb0d52086c0ac83bd060e204c23083d3079a078c1cf81b500421b1c32381db14f603dc02880a705d2279a01dc5ed0afa45341d589d4803303a41b78c610426181c0519101003200f401d80e906de084c30386c118a601bc0c5812b013a054c04482910afd028e1b7803b042603a4303806f10ba028c21781bb020604bc0cf40a38afe02740518153011204ac09c8c5302ae059c1868d8c82a70d9c59041398256314c2a7830d1b36054c72c412b8206209a074c00d042500ee109800d06de00ec1b380e902c22aa2074c36f06ce2cd409c806f02562cac081812f0a5a03a42ad8ea8825700ec3b9836706de01bc04e8b0506822c8459a8b05014e105459f40c7846a02fa05bc3330bf5025e11a823a80770d9c1b78011166a04e4026806f013a084c29b8407007615c40a680b7012e031c17990d101d23cea063c01107c60ccc110857f0bf6062c0748b210112394a05bc06f0022013459a8407007615c40a68a6f1e763cdc86884e516a61c84110863b002d025e0268011166a101c04b8ed7044243445a9403b8ab6040c097803b1da902761b3836f0022293204bc1f301d23a92037c0610425017e02f8aa716061aa41d583410219017e581805f014e014435b852b02c21ffc1d588411b41017e0378009049e0274037850900be014404b80b71689027635b806f0a5602ec248409780de2354004852b048a09540df406f80de1adc04b852a80df04ac29580e707f619042bb8555024201bc197848f013a369c063412b82562ccc3b5852a82572d1459e80510416112c853411b8c5e1dda08ccf7f20f9043661d80a681f72fcc1b48011164903e6319828f06820e12079cb5307162e32077c7d904f217e2072c12f025603cc274403d87261bcc167402f8c86093c01e81f500621afc240802e8197183c35b403d807a032c07240eb874603ea072c031085e093c109804302c20154026846d0022470407586b6819716fc36a91d70eb90156015875d22161b5201ec24f0062190c14b803d00a9026e69c8b5280ab1afc24082d8807b093c14b8487002200c40168643064a0c6413f832700aa026c01e80a90422335406585570abe0b5c07291db0a0205f4259850702c5032e127846d0152121c1928161019500f61278643007903ae24a85f3097605b2065c01100561adc24a91c109760712054c031085d00f601e8512813711b40b0865a80ab093c14b849f0063190c34e86930d361a7c0b0846d049e295432d801f0062000c07582d901de09fc0d18359031900c60038c98805b026c016845503ad00b6321802d049e15ec04d81cb22ce032a016c00f005a05a40bb81f70136190c0188c410f1e0fdc2bd8b91021a090407c8d3303a60a74154831703d2129c28d844b07f607ec0f38cf90d6e12542f9811f09761ed2018c11b015100be0f780ca805b00b4018802f003a074a016c011049e0464016809b00aa0de443741198136190c62080551a6615ec0ad878f07f6422c08c91670395056e321875280ab079c8d9809b03ae46e402a4091889e0652026c04d0022024209bc62f0b02)) (q (ReplayFast.packedGroup 6 0x7f40a689d30c6603a4012802114121ab4057877508ce1274011857b1426159403781e30ad215aa037c0e9004a007450f804f13a618cc0a681fd142e1dd401086ad1426159405784a10ad21682011c01b00430084011846d1441013e504801d142e287c01691e71425008e50f862f00460a2c01080d913f203a4012804f0fa6116c2328205138a0a4400e8a1701061e046d8404f943e0adc0b0804c804703644fc86d50043287c0fe8a1f13a618cc0748025072e007450486ad00421e4434685b9009a0c3c2b49134804308d450f89d30c6603a401280d913f21ab40a6833f18762014043401d803a008c01e804f003627fc4e28a1f0c6203a40128017144212dc23b84530409007600b8a21004627fc0108a1f01b227e4509801b003a28240378079061e013203cc4c5040215d43bd849b0f9e1f4c2be879b093a19a429280b280df284c00e8a090046006c00b8a2101b227e4100857513fe287c07483ef213a04348a491170f150076011801b002e288406c89f9040215d44ff80e900de0fbc086878b0f4e00740c481c7022a0504380406f802e288401181b300f10076011801b142627fc50f90530ada131c2be801d141d008e50f80e901b227e40108023005a274c3198025072e1c6c320869b1426121c2e98a0907de01bc7844023829a02644e989c5143e18cc07480250d5a005c0118d3e813305a42b980e9013204bc4e28a13031e1fac87d8c90813319140b489c500420a8487d8a13031e32440c88099013d05a607480ff01ce040a037c5250e01008650f8017144218bc2cb824f13a60534010860b0c2e01bc0264015802a172c40d40d981d205b2043c9d3029a07f41c682bc80f3283c50f89ff142607fc0434077964229340448aa880e303641b6807080eb18bc1d6407180e2036400880771efe05a2038c0d906de0da403a8011004a01e412a824501b201c46b285410a8e22e40df809680f3004406c805102f21acc2a088b880eb05a40b7807480ef0da446940758fe61d8403a8077019a240203ac7a90ec201d403c81731202005c03687a311d905ce006862b00ea4574440407780ea01dc1c3416f8fe605bc3e68d2c82df036400880e082d305a41b480d882db0d9401240d982da03641b2893082d3004445740d982de05a403a8079130a05dc24e81730ade15b44ad84c70afa15c4006896f1ae203620bbc169002e26d44d7807900ee1f4c314417380ea01e424e875b130905b600888d882d3241c03c8075130a05a44ad875b0f621584315816c82d3266401d885118c623644c2807500f21e8c3d8856102d105be00682c082db003446c41698c56241a01dc36706de00ea0b3c5710a9e0b840d98fa5035e1faa061c51b0186147205dd0b10176084a09fc13f160902662bb8098813f062c04f910082c7115c02f415b8c660e9a0abc3eb005a2f820a2c145155102e60ab8303025e47bc26480b882af055c09741318a523a82072c1310ae2056410980150b960034072876882b31c0401540af871a02ba0abc4c90c4d054e25d86de81cb014c072414d93e2052e1b480110049039607284f08273413c1c1413189260022018c03102f504ae06a81bc8233183c40a411381aa05ba087c0d502fd017e02f8b52821b18d48a740f78c72065a06fc63108e9024e183863501250376127802d001103662648c530a9e00743458669212e1472066c61b07c501fe04b8b4508da01fa04bc0a7092a01fc5a381610daa093c5a08009051619b40e18525065a439a043c8f905f901fe5a380ad1542029c31980cd00a21aa47a6852500fe439c0438495148a1ecc170800901fe025c58d40cd9542029c0288633019a0fec8738172819b01440538b1b019a003c03f8b45096e046a066cb1b1542029c1f786a9148a0b6c2278b36816f1ab41cb80af8c6e0ef2051c3ab12f5020600886b680db2e04008836915fd015e0808a8a804f0da4012c0270232279c4f48057004a04c40dd89e313ba193415f80a680af27a408c89e70c2627842a38056804f009c08789e8807f18d410c402793d2009c4ec811913ce12dc309804a804f276c08c89e713d2009c6b287f30ff21b64053862f0c9600fc06e815880af12ec025c11b014d009602580250011012e02589d90c6a184c4ee8dd30d5226ec3f9869113a9012e00480570ff21b6402540578c26374c6b289dd021e01fc012c0250365012e4ec8613045a029a023c64b014d00fe01689c70c6e184c3a1867513ae12ec4f08201006f042c05340278a4a14d408782e113b900962e58014803f003405340178c36005a00ec5710a9e16ba00dc06d143d005e00a801b0aa6155400f863b003a1a542e785cd007e100c358802b049e41c40088f631e2e0f741f78525002e00dc012401d8d6218ec00e801f003615543e881af0036007c31d855507c200742e68011007e100c75d86a6803b006c34d801f0d46155400e872b0b76154c25180170325007654685bb00ae16fc00b80468037009c01b801d003616bc2b88017003e012c88c88e9030d012e013801b002e014c0c3403fa3fa173a013c037003616bc2ba801f0ae218ec84d8017107a061c0088d28802f186c01b801f003618ec00b85cf223216f40258027080500de31d803f0c3600dc05a8594807f1cfc30d801f001e11b42c591430666066406c80a28007000c3be4037a2ee) (q (ReplayFast.packedGroup 6 0x240d8412d801204b209ac00902690576004821c81a3002406840cf8012033a081c0090205056e00482f282b3002433d414d80120be20a5c00907d5050e0048be082830024838413b80123d5a099c009128904c600488da825f002443e4127801225c2092c009136d046e004893282330024607411780122dd208ac009180d044e0048b34821f00245b1410d80122eea085c009178904160048ad681f7002459040f580122f42074c009172d039e0048be481cb00245ed40e1801229ca06ec0091515036e0048a9481b3002451c40c980122c5a063c009160902fe0048b2a817700245e140b780122b7a059c00915e902be0048ae8815b002456640ab801222a2054c0091851029e0048b6c813f002455e409980122e3204bc00916e102560048908811f0024536408d8012297a03dc00915c101d60048aa8806f0024526401f80122fea001c003019a00245c5800d014e1ab40228003003e2a4c01b8c27109202a401340378012007c5c5859700e9007e0048c31001a029c3568b8b003e000c3ed8157184e351425d81530dd2303429d80bb17f1009e00480cd07d5000e01b8061006e00240138011014e1ab45798b8b071a00ec001911d17c235148a5403780122e2c579838d1526023c5fc803717c601ec0cd8c2680f700245798a93006e2f8c0478bf90022029c00b8c31016e119401f403780120044053808f02ba2fe40258a9317161ab4579807b002e15cc5f0808d024a1e6c0988813181a00dc02c407b80120044053808f02ba2fe45498b8b15e60e346138f7f00f5023e004804b17163ce403a408d80121bd4618402980121ab437e839f005101ee004833d0d5a2bcc6188be1100e02dc19b8465069a08d401f8be30c821ee404b402998d2023a00fc00900520e2c00f40758012309c02282f71525006e004833300d6006c0088047064a01ec1cb867b17c201d4028407b80122bd43258af280eb0024199806b003619ec3238011008e1ab41928be1100e1e6c03a82eb0262192c60740758b76185c8d2804504da02fc26c401b80120ccc33d86470b76185c0088047064a0cc407f8107020a006c00181f900ea095413c826d234a080a03ac61719ba0c3c35e86411031014635688070f360cdc3f280c71ab9011e023805e809f002435b81b10c6e458a025c009015500f6325844f20a61a343124007864a1f8400386b9064a0b6404a809f0079001e35c803d04f209bc03d83cd0dc2001c13e814301e900f619281ea806f15f406d4035a0c20d7c375402b8aa21c7a013c3ab17150096008811e802b04f428b8126801300247bf802a801301440088009002a00941b481631e99009600480110a4a151c2a0811301f602a40ac8074802b005401285250226013a012c02b00960a9c0b080dd0daa1acc14587f90fe21b6482780e1004a017c1cc8846804b00ac1dd866d023600f425d8988802b00ac05480c506d2080401b805e8013009c0048245049e095411a802b00a2004401d8c750266023401a81bf002a00940a680e501fe0cfc29280c9069900d6008802700a200d42a3836900fd00d60158009049e00d4046c03b018a0da42488024804f00241278ad300a20044013804f1e9a012e3c180ad09760da40254027805600441b1803b004d01d62a086a906d2017c54e8a41082e18dc424804480ab00440ee404580ea0154008803b008a0da4012911d03f22cf40538051021501d6008808d01322f6403a8635015d01d660f808d00ea02be2368c2080eb02340b0804d167e2dfc1c5870500ea2004409841b00de46b45da40ab8076000a04cc0450132003c6104099983e192c022802d01322b9a04bc1710099023e1b38002808b011402ac0110be5011602a8045011b2b9c0088b3f0e0a2dfc19e8837183d01160178161049e1b54022829080ab0da4008808f011a199c02a80970152058403f8b3900a2058c08b4097849e0022047c08d012e18dc04780110e0a01541d687f3002235942a08b22812f00448bf408f811a023c1b4801100aa025c0ba8a9e811f023430980110e0a01541b4808f163212dc22280a6811f06ec5968afd0a6a0dbc1d58025011e0f1a046c08d184203345738a7b0c8e307c04cc22316fd02361b480111efe2cf202ac011011a0e640558055167d023654183691485021e09d86e7011901ae0358bf880f32e343258b8a80e30e241d18f7880df058436a81cf0099013e2a0804e80af015c03f403183be00c2032c5570086157202dc3f90139013e2a380fa807b01c40f0403180e2016a011c113002e186c087855c8043052c001401d802e0faa00dca950c962a4a001c01d142e006c510800313fe287c4398a128037003c01e89c513a6000c4ff801d142e287c07480250d5a006c2dc804d087a3c9a00dc00313fe287c074802513a60e5c3568631073a116c06c89f9003616a431240038006287c07480250d5a00840a6838b0dde01342dc864f0062274c0fe815a8043288450f80e9004a1ab4010802d13a6053419f82171875008650f862f003a285c00180e9004a1ab44e280e7073201941ec80ff0fba13ec1178119046a1be40264003943e00f44e9863301d2009400189c50732040c00e8a090d5a201c3cd85690bb6284a001c021003615ec0118a2101d20094027814d067e287c4e9802108961ab461d839f0005008e0278a1f003a) (ReplayFast.packedGroup 6 0x314c021805f001635e4059400b82ba0224005834b1ced010e1f780010022314c3df802b02ba18d4021807f0d5a0e6406687d7060e149a021c001002201142bc8c530f7e00ac0ae8043000e149c35683990125010e06280770085010600080450af21af43058c530f7e00ac0ae80e101b601041f7806b000500e602285790d7a000462987bf00560574041803901c2036c06e863500820fbc20080d708f6397c1e8878b073e04e2020c5d30f7216dc0018041009900e600087bf0af2004435e805b0056314c02487b300d2149401087b900060b1c026805302b6015c01c80f880a700040228c530f7e00ac0ae81031db1012600085790f7e100406b87571cbe1f7c1e84043813613e201ec0110d7a1ee4026800118a61efc015815d0af22084031402b8c360004015803380d2012a015c02b0aa2012a015c4010c76348c0008c53009600ac2e380330d5e1dbc2c8800118a618ec691878d00561aec264851d0a32030400a40338002314c31d8d230802012c01585c701de060c0008c530c76348c200804b005604f4210863b1a4602d4379402b8c76446c2fc820d0b7e03f46b3908b0b210006025809d0002014c858876b022200ac1fc8033048a093c37983b11d5a02ac099812f024a01140018089096e113c7494033813a00ac1fc8111024600043798f7f02e500060008033009615442028706806700cc021804a806700f4000809d006601241098551024600ac48a819d07de0fe48f7861702c206dc0ee86b7096e05d4410807701223224047808902e1012601980490162048c0ee84b70d6d02c60198212809300cc1098049000200cc2a780b1007a059c2ce8123018501260008033007a057410985510162012441080c3809a018e0a580628163132433980f303e1018e35b80cb025217ac356814e8093048c010820f0766022c0314033800200ec0108551006624540ce84ad013a460c2c84033813a000401d80210aa2460c0ae84c90092061410f865f0162164425884ad02b200ca058c09d005604442a884c91b96057c3768045087205648158f730aca40da024c001007600842a88405013a460c0ae802b07f20fbc0888121001a00f439c80b1211601240628ad300ee02e428d8d5b002608cc05ec28b02ad02e6264857d008a12b433983bd075a000c232881301be0542058c551230600ac02ec4c90b22030a01ed0b1009500ce80e8e1d085a40ca000c0cf01720fec2008351061a42c409a80f10002190c02e800702c20a2c356814b02ad000606780b907f60d4418690b1026a03c41fc815509922b4c00080b10fbe47d432f804d000605642dc803d0d5a199404586fc800303c405c83fb15a610040678351061a42c465a813502d60304076847107f200cc1f7800104661e84142830705e20ce43058f3902ba01dc1de87d708ca039c05980f701b500061fd8401061a05ac06080ed08e20fe4019826704ca02f40ac865b00020f0c28a8517058e12ca078c0b9018203b420084710e0d033e05c80c108020fe4076830d02d600cc115869f013a1afc2e4828481730274015804a813b132435e857909ce138c08480cf03aa027434a85bf0b76030427a84eb0171033e08480ed09ce1af402980cf0b9a030423840cf849e1aec2e280f10af215dc65a860b0022186c067410989c6139c2bb85790d761af420285d30b9a182c0bb8179196a03c400880cf84f615dc2b8815d0af201dc0678ad30cb605640ab81091d3a0ab47f440f189921abc0f880f1044a0d3c1a3417989c6101427386bd1aed05de2738e48807b000c03a80c7035a00f20abc04d02ae000a048c0910191033606680e4820f02340838096811f0d9404741758d6e18d40ee4169814e18d404c405580aa069400886350c7205a435b846d02e105b6355853b0b021ba20abc1590351053e1d280c8829b02bc25d80b2827f16041f890b4826f02cc02f83970df90426059814d188d040e22780fb81ce04dc07240a5801e055a050c0a50dc2028204dc44f0005006e008810100c2040c27b8c69073e1ffc0a7809b018a34dc00d86fc813718dc00b809a80d7037c697806a81f303e407d41019e72012a07cc10101c103ce22f81ae819b325405740bf8a5e08a2048c0c7000e03140b1807187b215840b6904880d718bc889404780d603ca01ec38d01f1001e063802f01f60114003846d00be042403f84b7008e052401e40478ae2190c3ed86bf006e43ec09f8cd8807b00bc07d80c9074602440014007808a031c0b18d37000e033400b80c900e201fa003c0450c86017c084807f007a04d40a48007233100f605f8d37005e03ec02280c702c61fa41de845b093a017c0b18003008e024401e837b20b1058e001817502c505a601b817700be05a431a802d01f505de007803682eb18cc23680748213000c2c0862f10e605d407d8d37017e131401680370212031a0bac87301f612ec09b860b0ee6434203bc6ad00ee3212013c027028105ce3b8813081770d94087406b8292033409640198b021eaa001c00301760d9400c4009801201aa0b8c00922c501e6004807880fb002403e406f801201ba02bc00900ad0076004801c80ef002403b414580120512079c00901e504fe004813e82af00240ab414f8012053a0b7c0090bc5026e004809a809b00240264151801205420a4c009029105b600491f682d3)))) (q (q (ReplayFast.packedGroup 5 0x112024c0210087004c4a8845b005e007c01dc06f0005008601780610d5a010c001803b004230dc05b403b8006010c19f801f0cce1ab441b814c8043010c00186ad004230dc05740218d5a0d2409680470c2e16ec009803b00420ef4233802f0a76014407f804904aa01342e683ef1a1e0112026c1f90d7a190405081cc809307e43dc830f0d7a19041e981cd01a60b32023c01f002605940264043803e004c1a4812d012e01b425d816d0089010603684b9014d00f600180c700ea34dc61b401f805e3dfc00f403981b230dc046401f803e0044023401f8006007c355802f002600e436a8161017900e600f86ab00260f642b080b304c60262019c1590d8900be045802f00660d240a486ad002600e408586fd0c96000a01cc02f007200cc347804501d6000a01cc0bb006700cc00880c68067004400380c9029234dc0098070805f004c0088d37002e00cc003807f08fa00bc063403386ca005c00980111a6e0524087810d005f01cc022402787121bc2009c03900260504013846d0101009e0138013802611b40174013808a00cc009809e806700bc0528033002e004c05b80af03da069c06c402f805e050a01cc62f000500d6333802d002a1f6c02a40338022058a018c09b047100ae3ff804a802b02a431a80e4802718cc001400b800618cc01a400580fe12ec02f40018002314c3df802b02ba002c025855105be01a435e804508020fe400285cf0072000c16380fd205211c42278132800b004c000804b00d20fe416f85512162002c62987bf005605742648005049e31ec74d80150062089c0af403180021efc629802b02ba002c0258069008a0fe400290b10026093c63d8e9b002a3d0400880c51af6051c27990290006038c5698451089e038407380e5020a021c3eb8309010a00c42d14015827a06843798f71035604ba002c01504f20004025806921621efc1278c7b00562b4c00283f90aa2314c0ae80110de6031403b813d030200cc3a683cd073e00f46ad804d02b2183c09b403d8002012c03483ef0aa2314c3df802b02ba02e2019c001009601a42a88c5300b90056000804b00d200141fc8eb50de5004e000804b05be01a41fc84010d7615440058c530f7e00ac0ae84c91dc200cc76e800508563b4c0098ec10072005430f40398002012c16f86bd0aa2002c2e780fd0ba900ce6d68edd08863b82005c00100160b7c025400b8002002c2e58032801701142bc86bd0c16000462987bf0056057402d8011007a00e40208043001601a41488003058e113c0338e9301120512021c00118a61efc022802b02ba03ec001400b8082182c01e80390002004435e802b0f7e) (q (ReplayFast.packedGroup 4 0x240808011001200047bf8045002a00140898115023201f4356838b00e6004c31b802d00f5001600a80090002011409d8f7f00220014356838b0016006405483ab00b21db440980dd006a0eb200cc52f05ee01cc1d580190146004c38c81e3031212ec2f380da800b01fc002852f0591002e008812d002a01147bf86ad001602a405786370756361a005c33d0d5a131c0048001027614bc0058009000205bc0a680d0802b00240008f7f013201b408b84bb00f202fa009c0090002057400a8169003618d400981188037002400080f5002714bc10a400d8002008a004c00d0022002401e400d805e00240068006801300bc0048039013e007c1a48021026a1ab4009803a80130e5c00480390042041c3568013100e0cdc117400980720024036801f004202341cb86ad00260e74229801b014e00c4022401b8072002403686ad003e0e5c11a864109761ee40234009805e00ac01c809f06920084062802f003e199c009801b001200a200dc0130692008406286ad073a114c00f88070f360cdc020802f003600e4022833d098a13641a6862307de08d42db803f0ba6190405340418042023401cc021008601043568039000501063568013003e000c3258d3e80770e7422d803a8043007c01780210fb601240368097005a029c020853b027e) (ReplayFast.packedGroup 3 0x163c7cd834b1dbd003e127800a801b002c00480011c1207444e1824f00c9002e0088005001e002c074800d021602b431b800901921ab423e8015003704ac1094019823a000a00ac00500120004012815302190036002800f00160034074400b800a003c06486ad015a0024000802508fa18e400a801700150056001800f000a042c0048001004a004e8108044801f0114004800f02820004011800f000a013a006c00d0011003e002847d001200040078117018e1614356808b2295003e00280090002047c1d180050eda009c3568037001e004c35b852f09761b4a009c0050012084c27f84948017043425a86de800b))) (q (ReplayFast.packedGroup 2 0x204c00b86430746093c3dc8032801b00140048001001a035408d80110262049c09980950d5a000c0228631004d0036005800910e2012c005846d0016001c002800d001200040ae800f008a04ec2c7902f06ca19f2007c00d0016190c004800f00b6005427281e509e900560ae80450016001c00480010276) (q (ReplayFast.packedGroup 1 0x40128003002603a2003c00d003a002400580070d5a00140a4801700020eb4409800f0132045c00c8044801f00140058149001a007400386ad075a) (ReplayFast.packedGroup 0 0x12002c4258005001a002400d8009001a005c00280070216)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34346 : (runProg 6 (evenMask 217) (s34346,get4 s34346 0) p34346).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h27 h28 h36 h46 h63 h64 h79 h84 h93 h94 h100 h104 h109 h114 h117 h124 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s34346 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,Z7791,(R u1 Z5 1)⟩,⟨Z800,Z4859,Z800,Z800⟩,⟨(R u114 Z1758 114),(R (R Z5794 u109 109) u124 124),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2661,Z6856,Z2661,Z2661⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4191,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5032 u109 109) u117 117),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1968,Z6076,Z1968,Z1968⟩,⟨(R (R Z2925 u104 104) u128 128),Z6979,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨Z452,(R Z4411 u93 93),Z452,Z452⟩,⟨(R u71 Z1174 71),(R (R Z5336 u93 93) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2217,(R Z6384 u104 104),Z2217,Z2217⟩,⟨Z3427,Z7201,Z3427,Z3427⟩⟩,⟨⟨(R Z595 u92 92),(R Z4640 u109 109),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1470 u61 61),(R (R Z5570 u93 93) u124 124),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u63 Z2404 63),Z6692,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3661,(R Z7456 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3982,Z7828,(R u65 Z25 65)⟩,⟨(R u65 Z840 65),(R Z4901 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1821 36),(R (R Z5835 u109 109) u124 124),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2735,Z6879,Z2735,Z2735⟩⟩,⟨⟨Z296,(R Z4240 u117 117),Z296,Z296⟩,⟨(R (R Z1073 u93 93) u117 117),Z5201,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),Z6148,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),Z7038,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z481,Z4451,Z481,Z481⟩,⟨(R u84 Z1215 84),(R Z5371 u124 124),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2240,Z6460,Z2240,Z2240⟩,⟨Z3493,Z7259,Z3493,Z3493⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4702 u124 124),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u27 Z1554 27),Z5614,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6733,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3718,Z7563,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4023,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z891 84),Z4942,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z1837 36),Z5922,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6897,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4284 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1101,Z5237,Z1101,Z1101⟩,⟨Z2083,Z6232,Z2083,Z2083⟩,⟨(R u63 Z3231 63),(R Z7102 u104 104),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z541 u79 79),Z4544,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5398,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u36 Z2256 36),Z6532,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3546,(R Z7285 u104 104),Z3546,Z3546⟩⟩,⟨⟨Z689,Z4740,Z689,Z689⟩,⟨(R u28 Z1612 28),(R Z5647 u117 117),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u121 Z2547 121),Z6760,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3763,Z7627,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4080,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z935 27),Z4980,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R Z1920 u117 117),Z6008,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6926,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z387,(R Z4372 u93 93),Z387,Z387⟩,⟨(R u7 Z1137 7),(R Z5283 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2173,Z6300,Z2173,Z2173⟩,⟨Z3353,(R Z7165 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u28 Z562 28),Z4594,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u27 Z1358 27),(R Z5518 u93 93),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2306,Z6632,Z2306,Z2306⟩,⟨Z3591,Z7364,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z725 7),Z4792,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R Z5747 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2626,Z6802,Z2626,Z2626⟩,⟨Z3830,Z7682,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3877,Z7796,(R u1 Z11 1)⟩,⟨Z804,(R Z4866 u124 124),Z804,Z804⟩,⟨Z1791,(R Z5809 u124 124),Z1791,Z1791⟩,⟨Z2665,Z6860,Z2665,Z2665⟩⟩,⟨⟨Z267,Z4204,Z267,Z267⟩,⟨(R (R u84 Z1022 84) u92 92),Z5039,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R Z1973 u104 104),Z6092,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2930 u104 104) u128 128),(R Z7004 u104 104),(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨Z461,(R (R Z4416 u93 93) u124 124),Z461,Z461⟩,⟨Z1186,Z5342,Z1186,Z1186⟩,⟨Z2222,Z6404,Z2222,Z2222⟩,⟨Z3451,Z7221,Z3451,Z3451⟩⟩,⟨⟨Z599,Z4653,Z599,Z599⟩,⟨(R u62 Z1504 62),(R (R Z5581 u93 93) u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2423,Z6712,Z2423,Z2423⟩,⟨Z3670,(R Z7479 u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3987,(R Z7835 u104 104),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),Z4926,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1825 36),(R Z5850 u124 124),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2743 u61 61),Z6884,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4248 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1077,(R Z5206 u124 124),Z1077,Z1077⟩,⟨(R u71 Z2018 71),Z6176,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7049,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z486,(R Z4456 u117 117),Z486,Z486⟩,⟨(R u84 Z1221 84),Z5379,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u36 Z2244 36),(R Z6476 u104 104),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3500,Z7263,Z3500,Z3500⟩⟩,⟨⟨Z654,(R Z4711 u117 117),Z654,Z654⟩,⟨(R u27 Z1565 27),Z5620,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2487,Z6741,Z2487,Z2487⟩,⟨Z3735,Z7597,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4036 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u114 Z899 114),(R Z4948 u117 117),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u36 Z1844 36),Z5942,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2826,Z6901,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z339 7),Z4295,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1108,(R Z5243 u117 117),Z1108,Z1108⟩,⟨(R u121 Z2112 121),Z6245,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7144,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z547,Z4556,Z547,Z547⟩,⟨Z1288,(R Z5408 u117 117),Z1288,Z1288⟩,⟨(R u36 Z2260 36),(R Z6584 u104 104),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3563,Z7289,Z3563,Z3563⟩⟩,⟨⟨(R Z702 u94 94),(R Z4770 u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1640,(R Z5715 u124 124),Z1640,Z1640⟩,⟨(R u114 Z2598 114),Z6772,(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3792,Z7641,Z3792,Z3792⟩⟩⟩,⟨⟨⟨Z141,(R Z4092 u109 109),Z141,Z141⟩,⟨(R u84 Z950 84),(R Z4987 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1924,Z6024,Z1924,Z1924⟩,⟨Z2881,Z6937,Z2881,Z2881⟩⟩,⟨⟨(R u1 Z404 1),(R Z4388 u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u7 Z1145 7),(R Z5296 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2183 u122 122),Z6324,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3373,Z7176,Z3373,Z3373⟩⟩,⟨⟨Z573,(R Z4608 u117 117),Z573,Z573⟩,⟨(R u28 (R u27 Z1398 27) 28),(R Z5537 u93 93),(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6648,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3596,Z7379,Z3596,Z3596⟩⟩,⟨⟨Z774,(R Z4797 u124 124),Z774,Z774⟩,⟨(R u65 Z1701 65),(R Z5757 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2642,(R Z6813 u104 104),Z2642,Z2642⟩,⟨Z3837,(R Z7726 u104 104),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,(R Z7808 u104 104),(R u1 Z17 1)⟩,⟨(R Z808 u79 79),(R (R Z4879 u109 109) u117 117),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1808,(R (R Z5819 u109 109) u117 117),Z1808,Z1808⟩,⟨(R u36 Z2674 36),Z6866,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨Z271,Z4216,Z271,Z271⟩,⟨Z1038,(R Z5049 u124 124),Z1038,Z1038⟩,⟨Z1977,Z6108,Z1977,Z1977⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),Z7020,(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨Z470,Z4431,Z470,Z470⟩,⟨(R Z1204 u20 20),Z5347,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2230,Z6424,Z2230,Z2230⟩,⟨Z3469,Z7225,Z3469,Z3469⟩⟩,⟨⟨Z615,(R Z4660 u117 117),Z615,Z615⟩,⟨(R u62 Z1513 62),Z5601,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z6722,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3675,Z7520,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4000,(R Z7844 u104 104),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),Z4930,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1829 36),(R (R Z5869 u117 117) u124 124),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u62 Z2780 62),Z6888,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4264,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1081,(R Z5226 u93 93),Z1081,Z1081⟩,⟨(R u71 Z2023 71),Z6192,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u28 Z3091 28),Z7061,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z490,(R Z4463 u124 124),Z490,Z490⟩,⟨(R u84 Z1225 84),(R Z5386 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2248,Z6492,Z2248,Z2248⟩,⟨Z3519,(R Z7267 u104 104),Z3519,Z3519⟩⟩,⟨⟨Z666,(R (R Z4716 u117 117) u124 124),Z666,Z666⟩,⟨(R (R (R Z1600 u79 79) u91 91) u93 93),(R (R Z5628 u109 109) u117 117),(R (R (R Z1600 u79 79) u91 91) u93 93),(R (R (R Z1600 u79 79) u91 91) u93 93)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6746,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3741,Z7602,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4043 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z904 84),(R Z4968 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1885,Z5968,Z1885,Z1885⟩,⟨Z2838,Z6909,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z343 7),Z4302,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1123 u94 94),Z5263,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2125 121),Z6260,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3321,Z7148,Z3321,Z3321⟩⟩,⟨⟨(R u28 Z552 28),(R Z4575 u117 117),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z5413 u117 117) u124 124),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2272,Z6596,Z2272,Z2272⟩,⟨Z3569,Z7303,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z710 7),(R Z4780 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5723 u124 124),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R u114 Z2610 114) u122 122),Z6785,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3806,Z7656,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z194,Z4104,Z194,Z194⟩,⟨(R u84 Z1000 84),Z5007,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1931,Z6040,Z1931,Z1931⟩,⟨Z2888,Z6942,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z421 65),(R Z4396 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1158 71),(R Z5307 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2188 u122 122),Z6344,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3385,Z7185,Z3385,Z3385⟩⟩,⟨⟨Z579,(R Z4616 u124 124),Z579,Z579⟩,⟨(R u28 Z1407 28),(R (R Z5549 u93 93) u124 124),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u126 Z2386 126),Z6664,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3615,(R Z7390 u104 104),Z3615,Z3615⟩⟩,⟨⟨Z782,(R (R Z4824 u93 93) u124 124),Z782,Z782⟩,⟨(R u36 Z1723 36),Z5771,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2649,Z6822,Z2649,Z2649⟩,⟨Z3858,(R Z7777 u104 104),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R Z7824 u104 104),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),Z4895,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1816 u100 100),(R Z5829 u109 109),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u84 Z2699 84),(R Z6875 u104 104),(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨Z292,Z4226,Z292,Z292⟩,⟨Z1047,Z5195,Z1047,Z1047⟩,⟨(R u7 Z1987 7),Z6128,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),(R Z7028 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z477,Z4442,Z477,Z477⟩,⟨(R u84 Z1209 84),(R Z5365 u109 109),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2236,Z6440,Z2236,Z2236⟩,⟨Z3473,Z7234,Z3473,Z3473⟩⟩,⟨⟨Z623,(R Z4667 u124 124),Z623,Z623⟩,⟨(R u62 Z1519 62),Z5608,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2459,(R Z6726 u104 104),Z2459,Z2459⟩,⟨Z3708,(R Z7557 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4014,Z7849,(R u1 Z38 1)⟩,⟨(R (R Z886 u20 20) u50 50),(R Z4935 u124 124),(R (R Z886 u20 20) u50 50),(R (R Z886 u20 20) u50 50)⟩,⟨(R u36 Z1833 36),Z5898,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u62 Z2792 62),Z6893,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4275,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1089,(R (R Z5231 u93 93) u117 117),Z1089,Z1089⟩,⟨Z2044,Z6212,Z2044,Z2044⟩,⟨(R u126 Z3197 126),Z7070,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u27 Z503 27),Z4528,(R u27 Z503 27),(R u27 Z503 27)⟩,⟨Z1232,(R Z5392 u109 109),Z1232,Z1232⟩,⟨Z2252,(R Z6516 u104 104),Z2252,Z2252⟩,⟨Z3531,Z7275,Z3531,Z3531⟩⟩,⟨⟨(R Z678 u46 46),Z4734,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127),Z5635,(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127)⟩,⟨(R u57 Z2518 57),Z6755,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3758,(R Z7607 u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4060,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u114 Z908 114),(R Z4974 u93 93),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1895,Z5984,Z1895,Z1895⟩,⟨Z2858,Z6913,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z363 71),(R Z4307 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1128 u94 94),Z5268,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2161 u46 46),(R Z6276 u104 104),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3335,(R Z7158 u104 104),Z3335,Z3335⟩⟩,⟨⟨Z557,(R Z4582 u124 124),Z557,Z557⟩,⟨(R u28 (R u27 Z1346 27) 28),(R Z5512 u93 93),(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R Z2290 u100 100),(R Z6612 u104 104),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3582,Z7339,Z3582,Z3582⟩⟩,⟨⟨(R u7 Z719 7),Z4788,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1677 1),(R (R Z5730 u109 109) u124 124),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2614,Z6790,Z2614,Z2614⟩,⟨Z3824,(R Z7673 u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4112,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1008 84),(R Z5019 u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1949 u46 46),Z6056,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2904 u64 64),Z6957,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4406 u93 93) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1167 71),(R Z5329 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2204,Z6360,Z2204,Z2204⟩,⟨Z3413,(R Z7197 u104 104),Z3413,Z3413⟩⟩,⟨⟨Z587,(R Z4631 u109 109),Z587,Z587⟩,⟨Z1455,(R (R Z5561 u93 93) u109 109),Z1455,Z1455⟩,⟨(R u126 Z2393 126),(R Z6680 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3649,Z7394,Z3649,Z3649⟩⟩,⟨⟨Z796,(R Z4836 u124 124),Z796,Z796⟩,⟨(R u114 Z1746 114),(R (R Z5784 u117 117) u124 124),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2657,Z6850,Z2657,Z2657⟩,⟨Z3862,Z7785,Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,Z7792,(R u1 Z6 1)⟩,⟨Z801,Z4861,Z801,Z801⟩,⟨(R Z1760 u100 100),(R Z5798 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2662,Z6857,Z2662,Z2662⟩⟩,⟨⟨Z247,Z4192,Z247,Z247⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R Z5034 u109 109) u124 124),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1969,Z6080,Z1969,Z1969⟩,⟨(R Z2926 u128 128),Z6980,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z453,(R Z4412 u93 93),Z453,Z453⟩,⟨(R u71 Z1175 71),(R Z5337 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2219,Z6392,Z2219,Z2219⟩,⟨Z3443,Z7215,Z3443,Z3443⟩⟩,⟨⟨(R Z596 u92 92),(R (R Z4642 u109 109) u124 124),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1471 u61 61),(R (R Z5577 u93 93) u117 117),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u63 Z2407 63),Z6700,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3663,Z7457,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3984,Z7830,(R u65 Z26 65)⟩,⟨(R u65 Z843 65),Z4921,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1822 36),(R Z5845 u124 124),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2738,Z6880,Z2738,Z2738⟩⟩,⟨⟨Z297,Z4243,Z297,Z297⟩,⟨(R (R Z1074 u93 93) u117 117),Z5203,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1996 7),(R Z6152 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),Z7041,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z482,(R Z4453 u117 117),Z482,Z482⟩,⟨Z1217,(R Z5374 u109 109),Z1217,Z1217⟩,⟨Z2241,Z6464,Z2241,Z2241⟩,⟨Z3495,(R Z7260 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z4703 u124 124),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R u63 Z1557 63),(R Z5615 u124 124),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6734,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3719,Z7569,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4024,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z892 84),(R Z4944 u109 109),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u36 Z1838 36),Z5926,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6898,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4286,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1102,Z5238,Z1102,Z1102⟩,⟨(R u57 Z2086 57),Z6236,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z7104,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4546 u124 124),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u121 Z1270 121),(R Z5399 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u36 Z2257 36),Z6572,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3547,(R Z7286 u104 104),Z3547,Z3547⟩⟩,⟨⟨Z691,Z4748,Z691,Z691⟩,⟨Z1614,(R (R Z5648 u117 117) u124 124),Z1614,Z1614⟩,⟨(R u121 Z2548 121),Z6761,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3786,Z7628,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4082,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z940 u20 20),Z4981,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z6012 u104 104),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R Z2876 u127 127),Z6928,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4380 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),(R Z5287 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2175,Z6304,Z2175,Z2175⟩,⟨Z3355,Z7167,Z3355,Z3355⟩⟩,⟨⟨(R u28 Z563 28),Z4595,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R u27 Z1367 27) u59 59),(R (R Z5519 u93 93) u124 124),(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨Z2308,(R Z6636 u104 104),Z2308,Z2308⟩,⟨Z3593,Z7366,Z3593,Z3593⟩⟩,⟨⟨Z758,Z4794,Z758,Z758⟩,⟨(R u65 Z1695 65),(R (R Z5748 u117 117) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,Z6809,Z2632,Z2632⟩,⟨Z3831,Z7683,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3878,(R Z7798 u104 104),(R u1 Z13 1)⟩,⟨(R Z805 u79 79),Z4869,(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1802,(R Z5811 u117 117),Z1802,Z1802⟩,⟨Z2666,Z6861,Z2666,Z2666⟩⟩,⟨⟨Z268,Z4211,Z268,Z268⟩,⟨Z1023,(R Z5040 u124 124),Z1023,Z1023⟩,⟨(R Z1974 u104 104),Z6096,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2935 57),Z7005,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z462,Z4428,Z462,Z462⟩,⟨Z1197,Z5343,Z1197,Z1197⟩,⟨Z2223,Z6408,Z2223,Z2223⟩,⟨Z3454,(R Z7222 u104 104),Z3454,Z3454⟩⟩,⟨⟨Z602,Z4654,Z602,Z602⟩,⟨(R u62 Z1507 62),(R (R (R Z5582 u93 93) u117 117) u124 124),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2432,Z6713,Z2432,Z2432⟩,⟨Z3671,Z7484,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3988,(R Z7836 u104 104),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),Z4927,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1826 36),(R Z5863 u117 117),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R Z2744 u61 61),Z6885,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4260 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1078,(R Z5222 u93 93),Z1078,Z1078⟩,⟨(R u71 Z2019 71),Z6180,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7053,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z487,Z4458,Z487,Z487⟩,⟨Z1222,(R Z5380 u124 124),Z1222,Z1222⟩,⟨Z2245,Z6480,Z2245,Z2245⟩,⟨Z3501,Z7264,Z3501,Z3501⟩⟩,⟨⟨Z657,(R Z4712 u117 117),Z657,Z657⟩,⟨(R u63 (R u27 Z1566 27) 63),(R Z5623 u124 124),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨Z2493,Z6742,Z2493,Z2493⟩,⟨Z3737,Z7598,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4038,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z901 84),Z4949,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1871,Z5956,Z1871,Z1871⟩,⟨(R u63 Z2827 63),Z6902,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4298 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1114,Z5244,Z1114,Z1114⟩,⟨(R u121 Z2117 121),Z6248,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3318,Z7145,Z3318,Z3318⟩⟩,⟨⟨Z548,(R Z4560 u109 109),Z548,Z548⟩,⟨(R u28 Z1302 28),Z5409,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2261,Z6585,Z2261,Z2261⟩,⟨Z3564,Z7295,Z3564,Z3564⟩⟩,⟨⟨(R Z703 u94 94),Z4771,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5717 u109 109),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u114 Z2602 114),Z6775,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3801,Z7653,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4094,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z969 u91 91),Z4988,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1925,Z6028,Z1925,Z1925⟩,⟨Z2882,Z6939,Z2882,Z2882⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4390 u93 93) u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1146 7),(R Z5303 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2185 u122 122),Z6328,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3375,Z7177,Z3375,Z3375⟩⟩,⟨⟨Z574,Z4610,Z574,Z574⟩,⟨(R u28 (R u27 Z1400 27) 28),(R (R Z5538 u93 93) u117 117),(R u28 (R u27 Z1400 27) 28),(R u28 (R u27 Z1400 27) 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6652,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3602,Z7384,Z3602,Z3602⟩⟩,⟨⟨Z776,(R Z4813 u93 93),Z776,Z776⟩,⟨(R u65 Z1704 65),(R Z5759 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2645,Z6815,Z2645,Z2645⟩,⟨Z3839,Z7769,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R Z7810 u104 104),(R u1 Z18 1)⟩,⟨(R Z809 u79 79),(R (R Z4881 u109 109) u124 124),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R Z1813 u100 100),(R Z5820 u109 109),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2683 36),Z6867,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨Z288,Z4218,Z288,Z288⟩,⟨Z1041,(R (R Z5052 u117 117) u124 124),Z1041,Z1041⟩,⟨(R u7 Z1981 7),Z6112,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2954 121),(R Z7022 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z472,Z4432,Z472,Z472⟩,⟨(R Z1205 u20 20),(R Z5348 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2233,Z6428,Z2233,Z2233⟩,⟨Z3470,Z7226,Z3470,Z3470⟩⟩,⟨⟨Z618,Z4662,Z618,Z618⟩,⟨(R u62 Z1515 62),(R Z5604 u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6723,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3677,(R Z7534 u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4008,(R Z7845 u104 104),(R u65 Z34 65)⟩,⟨Z859,Z4932,Z859,Z859⟩,⟨(R u36 Z1830 36),Z5874,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u62 Z2781 62),Z6889,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4271,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1082,(R (R Z5227 u93 93) u109 109),Z1082,Z1082⟩,⟨(R Z2024 u104 104),Z6200,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3092 u59 59) u64 64),Z7062,(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩⟩,⟨⟨Z491,(R Z4464 u124 124),Z491,Z491⟩,⟨(R u84 Z1226 84),Z5387,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2249,Z6500,Z2249,Z2249⟩,⟨Z3521,Z7268,Z3521,Z3521⟩⟩,⟨⟨(R Z675 u46 46),(R Z4722 u124 124),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127),(R Z5629 u109 109),(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127),(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6748,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3752,Z7603,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4044 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u114 (R u84 Z905 84) 114),(R Z4969 u93 93),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1888,Z5972,Z1888,Z1888⟩,⟨(R u63 Z2839 63),Z6910,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z344 7),Z4303,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1124 u94 94),(R Z5264 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2136,Z6264,Z2136,Z2136⟩,⟨Z3322,(R Z7153 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u28 Z554 28),(R Z4576 u117 117),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5415 u124 124),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2275,Z6597,Z2275,Z2275⟩,⟨Z3570,Z7328,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z713 7),(R Z4782 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5725 u109 109),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R (R u114 Z2611 114) u122 122),Z6786,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3808,Z7657,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4107 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1002 84),(R Z5010 u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1937,Z6044,Z1937,Z1937⟩,⟨Z2897,Z6946,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z422 65),(R Z4403 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1161 71),(R (R Z5308 u117 117) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2189,Z6348,Z2189,Z2189⟩,⟨Z3386,Z7190,Z3386,Z3386⟩⟩,⟨⟨Z581,(R Z4622 u109 109),Z581,Z581⟩,⟨(R u28 Z1410 28),(R (R Z5551 u93 93) u109 109),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u126 Z2388 126),Z6668,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3620,(R Z7391 u104 104),Z3620,Z3620⟩⟩,⟨⟨Z783,Z4828,Z783,Z783⟩,⟨(R Z1737 u50 50),(R Z5772 u124 124),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨Z2651,Z6830,Z2651,Z2651⟩,⟨Z3859,Z7778,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3966 u124 124),(R Z7825 u104 104),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R Z4896 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1817,(R (R Z5830 u109 109) u124 124),Z1817,Z1817⟩,⟨(R u114 (R u84 Z2705 84) 114),(R Z6876 u104 104),(R u114 (R u84 Z2705 84) 114),(R u114 (R u84 Z2705 84) 114)⟩⟩,⟨⟨Z293,Z4228,Z293,Z293⟩,⟨Z1049,Z5197,Z1049,Z1049⟩,⟨(R u7 Z1990 7),Z6133,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2958 121),(R Z7029 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z478,Z4443,Z478,Z478⟩,⟨Z1210,Z5366,Z1210,Z1210⟩,⟨Z2237,Z6444,Z2237,Z2237⟩,⟨Z3488,Z7246,Z3488,Z3488⟩⟩,⟨⟨Z624,(R Z4668 u124 124),Z624,Z624⟩,⟨(R u62 Z1520 62),Z5610,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2463,Z6727,Z2463,Z2463⟩,⟨Z3710,(R Z7558 u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4020 u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z887 u20 20) u50 50),(R Z4938 u93 93),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u36 Z1834 36),Z5902,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6894,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4276,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1090,(R Z5232 u93 93),Z1090,Z1090⟩,⟨(R u36 Z2047 36),(R Z6216 u104 104),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u126 Z3198 126),Z7073,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z515,(R Z4539 u117 117),Z515,Z515⟩,⟨Z1235,(R (R Z5393 u109 109) u117 117),Z1235,Z1235⟩,⟨(R u36 Z2253 36),Z6520,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3533,Z7276,Z3533,Z3533⟩⟩,⟨⟨Z679,Z4735,Z679,Z679⟩,⟨Z1606,(R Z5636 u124 124),Z1606,Z1606⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6756,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3759,(R Z7613 u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4068 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u114 Z909 114),(R (R Z4975 u93 93) u117 117),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1897,Z5988,Z1897,Z1897⟩,⟨(R (R Z2872 u117 117) u127 127),Z6917,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4308 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1129,Z5270,Z1129,Z1129⟩,⟨(R Z2162 u46 46),Z6280,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3337,Z7160,Z3337,Z3337⟩⟩,⟨⟨(R u28 Z558 28),(R Z4583 u124 124),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 (R u27 Z1347 27) 28),(R (R Z5513 u93 93) u109 109),(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R (R Z2292 u100 100) u124 124),Z6616,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3583,Z7340,Z3583,Z3583⟩⟩,⟨⟨(R u7 Z720 7),Z4789,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1678 1),(R Z5736 u124 124),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2619,Z6798,Z2619,Z2619⟩,⟨Z3826,Z7674,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4114 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1009 84),Z5022,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1950 u46 46),Z6060,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2908,Z6963,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4407 u93 93) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1169 71),(R Z5330 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2207,Z6368,Z2207,Z2207⟩,⟨Z3415,Z7198,Z3415,Z3415⟩⟩,⟨⟨Z590,(R Z4632 u109 109),Z590,Z590⟩,⟨Z1461,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1461,Z1461⟩,⟨(R u126 Z2394 126),(R Z6681 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3651,Z7396,Z3651,Z3651⟩⟩,⟨⟨Z797,Z4852,Z797,Z797⟩,⟨(R u114 Z1755 114),(R Z5786 u124 124),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2658,(R Z6851 u104 104),Z2658,Z2658⟩,⟨Z3863,Z7786,Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3875,Z7793,(R u1 Z7 1)⟩,⟨Z802,(R Z4864 u117 117),Z802,Z802⟩,⟨Z1765,Z5799,Z1765,Z1765⟩,⟨Z2663,(R Z6858 u104 104),Z2663,Z2663⟩⟩,⟨⟨Z261,(R Z4200 u93 93),Z261,Z261⟩,⟨(R (R u84 Z1020 84) u92 92),Z5037,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R Z1971 u104 104),(R Z6081 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6983,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z456,(R (R Z4414 u93 93) u124 124),Z456,Z456⟩,⟨Z1177,(R (R Z5338 u93 93) u124 124),Z1177,Z1177⟩,⟨Z2220,Z6396,Z2220,Z2220⟩,⟨Z3445,Z7218,Z3445,Z3445⟩⟩,⟨⟨(R Z597 u92 92),(R (R Z4643 u109 109) u124 124),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1472 u61 61),(R Z5578 u93 93),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 Z2413 63),Z6704,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3666,Z7458,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3985,(R Z7833 u104 104),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R Z4923 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1823 36),(R Z5847 u117 117),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2740 u61 61),Z6881,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z298,Z4244,Z298,Z298⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5204 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1997 7),Z6168,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),Z7046,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z483,(R Z4454 u117 117),Z483,Z483⟩,⟨(R u84 Z1219 84),Z5375,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2242,Z6468,Z2242,Z2242⟩,⟨Z3496,Z7261,Z3496,Z3496⟩⟩,⟨⟨Z652,(R Z4704 u124 124),Z652,Z652⟩,⟨(R u63 (R u27 Z1560 27) 63),(R Z5617 u109 109),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6736,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3722,Z7572,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4031,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u114 (R u84 Z894 84) 114),Z4945,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R u36 Z1839 36),Z5930,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u126 Z2818 126),Z6899,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4288,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1103,(R Z5239 u109 109),Z1103,Z1103⟩,⟨(R u57 Z2089 57),Z6240,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z7112,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4548 u124 124),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u121 Z1271 121),Z5400,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2258,Z6576,Z2258,Z2258⟩,⟨Z3550,Z7287,Z3550,Z3550⟩⟩,⟨⟨(R Z699 u94 94),(R Z4749 u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u28 Z1623 28),(R Z5650 u124 124),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u114 Z2590 114),Z6764,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3787,Z7634,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4084,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z944 84),Z4984,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6016,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6933,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4382 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1141 7),(R (R Z5288 u109 109) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2177,Z6308,Z2177,Z2177⟩,⟨Z3357,Z7174,Z3357,Z3357⟩⟩,⟨⟨(R u28 Z565 28),Z4603,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 (R u27 Z1395 27) 28),(R (R Z5534 u93 93) u109 109),(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨Z2310,Z6640,Z2310,Z2310⟩,⟨Z3594,Z7367,Z3594,Z3594⟩⟩,⟨⟨Z770,(R Z4795 u117 117),Z770,Z770⟩,⟨(R u65 Z1698 65),(R Z5750 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2634 u59 59),Z6810,(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3833,Z7685,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,Z7799,(R u1 Z15 1)⟩,⟨(R Z806 u79 79),(R Z4872 u117 117),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1803,(R (R Z5812 u117 117) u124 124),Z1803,Z1803⟩,⟨Z2671,(R Z6864 u104 104),Z2671,Z2671⟩⟩,⟨⟨Z269,Z4212,Z269,Z269⟩,⟨Z1025,(R Z5047 u117 117),Z1025,Z1025⟩,⟨Z1975,Z6100,Z1975,Z1975⟩,⟨(R u57 Z2945 57),(R Z7011 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z467,Z4429,Z467,Z467⟩,⟨Z1198,(R Z5344 u109 109),Z1198,Z1198⟩,⟨Z2224,Z6416,Z2224,Z2224⟩,⟨Z3456,Z7223,Z3456,Z3456⟩⟩,⟨⟨Z606,Z4655,Z606,Z606⟩,⟨(R u62 Z1509 62),(R (R Z5584 u93 93) u124 124),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6714,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3672,Z7510,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3996 u93 93),Z7840,(R u65 Z31 65)⟩,⟨(R u65 Z853 65),Z4928,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1827 36),(R (R Z5864 u117 117) u124 124),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2772,Z6886,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z319 71),Z4262,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1079,(R Z5224 u93 93),Z1079,Z1079⟩,⟨(R u71 Z2021 71),Z6184,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7056,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z488,Z4460,Z488,Z488⟩,⟨Z1223,(R Z5382 u109 109),Z1223,Z1223⟩,⟨Z2246,Z6484,Z2246,Z2246⟩,⟨Z3505,Z7265,Z3505,Z3505⟩⟩,⟨⟨Z663,(R (R Z4713 u117 117) u124 124),Z663,Z663⟩,⟨(R u63 Z1569 63),(R Z5625 u109 109),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6743 u104 104),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3738,Z7599,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4040,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z902 84),(R Z4950 u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1876,Z5960,Z1876,Z1876⟩,⟨(R u63 Z2830 63),Z6903,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4299 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1118,(R Z5245 u124 124),Z1118,Z1118⟩,⟨(R u121 Z2119 121),Z6252,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3319,Z7146,Z3319,Z3319⟩⟩,⟨⟨(R u28 Z549 28),Z4562,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1313,(R Z5410 u124 124),Z1313,Z1313⟩,⟨(R u36 Z2262 36),Z6588,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3566,Z7298,Z3566,Z3566⟩⟩,⟨⟨(R Z704 u94 94),Z4774,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5718,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R u114 Z2607 114) u122 122),Z6780,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3803,Z7654,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4096,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z997 84),(R Z4989 u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1927,Z6032,Z1927,Z1927⟩,⟨Z2884,Z6940,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4391 u93 93) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1148 7),Z5304,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2186 u122 122),(R Z6332 u104 104),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3382,Z7179,Z3382,Z3382⟩⟩,⟨⟨Z576,(R Z4614 u124 124),Z576,Z576⟩,⟨(R u28 (R u27 Z1401 27) 28),(R (R Z5540 u93 93) u124 124),(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6656 u104 104),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3613,Z7385,Z3613,Z3613⟩⟩,⟨⟨Z779,(R (R Z4818 u93 93) u109 109),Z779,Z779⟩,⟨Z1706,(R (R Z5766 u109 109) u124 124),Z1706,Z1706⟩,⟨Z2646,Z6817,Z2646,Z2646⟩,⟨Z3840,(R Z7771 u104 104),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,Z7812,(R u65 Z19 65)⟩,⟨Z811,Z4886,Z811,Z811⟩,⟨(R Z1814 u100 100),(R (R Z5821 u109 109) u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u114 Z2693 114),(R Z6869 u104 104),(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨Z290,Z4220,Z290,Z290⟩,⟨Z1044,(R Z5054 u124 124),Z1044,Z1044⟩,⟨(R u7 Z1984 7),Z6120,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),Z7024,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z473,Z4434,Z473,Z473⟩,⟨(R Z1207 u20 20),Z5349,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2234,(R Z6432 u104 104),Z2234,Z2234⟩,⟨Z3471,Z7229,Z3471,Z3471⟩⟩,⟨⟨Z620,Z4664,Z620,Z620⟩,⟨(R u62 Z1516 62),Z5605,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6724,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3689,Z7538,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4010,(R Z7846 u104 104),(R u1 Z36 1)⟩,⟨Z864,(R Z4933 u117 117),Z864,Z864⟩,⟨(R u36 Z1831 36),Z5878,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u62 Z2786 62),Z6890,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4272,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1086,(R Z5228 u93 93),Z1086,Z1086⟩,⟨(R u36 Z2041 36),Z6204,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u62 Z3192 62),(R Z7063 u104 104),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z492,Z4516,Z492,Z492⟩,⟨(R u84 Z1227 84),(R Z5388 u124 124),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u36 Z2250 36),Z6508,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3522,(R Z7273 u104 104),Z3522,Z3522⟩⟩,⟨⟨(R Z676 u46 46),(R Z4723 u124 124),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R Z5630 u109 109) u124 124),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6749,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3754,Z7604,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4056,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u114 (R u84 Z906 84) 114),(R (R Z4971 u93 93) u109 109),(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1893,Z5976,Z1893,Z1893⟩,⟨Z2848,Z6911,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z361 71),Z4304,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1126 u94 94),Z5265,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2157 u46 46),Z6268,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3324,Z7154,Z3324,Z3324⟩⟩,⟨⟨Z555,Z4578,Z555,Z555⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5510 u93 93),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2281,Z6600,Z2281,Z2281⟩,⟨Z3572,Z7330,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z714 7),(R Z4785 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,(R (R Z5728 u109 109) u117 117),Z1659,Z1659⟩,⟨(R (R u114 Z2612 114) u122 122),(R Z6788 u104 104),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3821,Z7658,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4108 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1003 84),Z5014,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1945 u46 46),Z6048,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2899 u64 64),Z6950,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4404 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1163 71),(R Z5310 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2198,Z6352,Z2198,Z2198⟩,⟨Z3388,Z7193,Z3388,Z3388⟩⟩,⟨⟨Z583,(R Z4624 u109 109),Z583,Z583⟩,⟨(R u28 Z1413 28),(R (R Z5557 u93 93) u124 124),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u126 Z2390 126),Z6672,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3641,Z7392,Z3641,Z3641⟩⟩,⟨⟨Z784,Z4829,Z784,Z784⟩,⟨Z1743,Z5780,Z1743,Z1743⟩,⟨Z2652,Z6848,Z2652,Z2652⟩,⟨Z3860,Z7783,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3974,(R Z7826 u104 104),(R u65 Z23 65)⟩,⟨(R u1 Z828 1),(R Z4898 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u36 Z1819 36),(R (R Z5832 u109 109) u117 117),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2729,(R Z6877 u104 104),Z2729,Z2729⟩⟩,⟨⟨Z294,Z4236,Z294,Z294⟩,⟨Z1050,Z5198,Z1050,Z1050⟩,⟨(R u7 Z1992 7),Z6136,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2959 121),(R Z7030 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z479,Z4444,Z479,Z479⟩,⟨Z1212,(R Z5369 u117 117),Z1212,Z1212⟩,⟨Z2238,Z6448,Z2238,Z2238⟩,⟨Z3489,Z7257,Z3489,Z3489⟩⟩,⟨⟨Z625,(R Z4693 u117 117),Z625,Z625⟩,⟨Z1521,Z5612,Z1521,Z1521⟩,⟨Z2472,Z6731,Z2472,Z2472⟩,⟨Z3713,Z7561,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4021,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z888 u20 20) u50 50),Z4939,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨(R u36 Z1835 36),Z5910,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u126 Z2812 126),Z6895,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4278,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1098,(R (R Z5233 u93 93) u124 124),Z1098,Z1098⟩,⟨(R u36 Z2048 36),Z6220,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u126 Z3207 126),Z7076,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z523,(R Z4540 u117 117),Z523,Z523⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5394 u109 109),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2254,Z6524,Z2254,Z2254⟩,⟨Z3534,(R Z7278 u104 104),Z3534,Z3534⟩⟩,⟨⟨Z680,(R Z4737 u93 93),Z680,Z680⟩,⟨Z1608,Z5644,Z1608,Z1608⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6757,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3760,Z7615,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4070,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u114 Z910 114),(R Z4976 u93 93),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1898,Z5996,Z1898,Z1898⟩,⟨(R (R Z2873 u117 117) u127 127),Z6920,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4369 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1132 7),Z5274,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2166,Z6284,Z2166,Z2166⟩,⟨Z3351,(R Z7163 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u28 Z560 28),(R Z4584 u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 (R u27 Z1349 27) 28),(R Z5514 u93 93),(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R (R Z2293 u100 100) u124 124),Z6620,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3585,Z7342,Z3585,Z3585⟩⟩,⟨⟨(R u7 Z722 7),Z4790,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),Z5744,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2620,Z6799,Z2620,Z2620⟩,⟨Z3827,Z7675,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4116 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1012 84),(R Z5027 u124 124),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1955,Z6065,Z1955,Z1955⟩,⟨Z2911,(R Z6966 u104 104),Z2911,Z2911⟩⟩,⟨⟨Z436,(R (R Z4408 u93 93) u117 117),Z436,Z436⟩,⟨(R u71 Z1171 71),(R (R Z5332 u93 93) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2210 u59 59),Z6376,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3422,Z7199,Z3422,Z3422⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4633 u109 109) u117 117),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1464,(R (R Z5563 u93 93) u109 109),Z1464,Z1464⟩,⟨Z2401,(R Z6684 u104 104),Z2401,Z2401⟩,⟨Z3656,Z7428,Z3656,Z3656⟩⟩,⟨⟨Z798,Z4856,Z798,Z798⟩,⟨Z1756,(R (R Z5792 u109 109) u117 117),Z1756,Z1756⟩,⟨Z2659,Z6852,Z2659,Z2659⟩,⟨Z3866,(R Z7787 u104 104),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3876,Z7795,(R u1 Z10 1)⟩,⟨Z803,Z4865,Z803,Z803⟩,⟨(R u36 Z1773 36),(R Z5800 u124 124),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2664,Z6859,Z2664,Z2664⟩⟩,⟨⟨Z265,Z4201,Z265,Z265⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5038 u117 117),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R Z1972 u104 104),(R Z6084 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2929 u104 104) u128 128),Z6990,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨Z459,(R (R Z4415 u93 93) u124 124),Z459,Z459⟩,⟨Z1182,Z5341,Z1182,Z1182⟩,⟨Z2221,Z6400,Z2221,Z2221⟩,⟨Z3446,Z7220,Z3446,Z3446⟩⟩,⟨⟨(R Z598 u92 92),(R (R Z4644 u109 109) u124 124),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1473 u61 61),(R (R Z5579 u93 93) u124 124),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u63 Z2417 63),Z6708,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3668,Z7460,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3986,(R Z7834 u104 104),(R u65 Z28 65)⟩,⟨(R u65 Z847 65),Z4924,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1824 36),(R (R Z5848 u117 117) u124 124),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2741 u61 61),Z6882,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4246 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,Z5205,Z1076,Z1076⟩,⟨(R u71 Z2016 71),Z6172,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7048 u104 104),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z485,(R Z4455 u117 117),Z485,Z485⟩,⟨(R u84 Z1220 84),(R Z5378 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2243,Z6472,Z2243,Z2243⟩,⟨Z3498,Z7262,Z3498,Z3498⟩⟩,⟨⟨Z653,(R Z4709 u117 117),Z653,Z653⟩,⟨(R u27 Z1564 27),Z5618,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2484,Z6740,Z2484,Z2484⟩,⟨Z3733,Z7574,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4035 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u114 Z897 114),Z4947,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u36 Z1842 36),(R Z5934 u104 104),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2825,Z6900,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z338 7),Z4294,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1105,Z5240,Z1105,Z1105⟩,⟨(R u57 Z2095 57),Z6244,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z7115,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z546,Z4554,Z546,Z546⟩,⟨(R (R Z1282 u91 91) u93 93),(R Z5401 u124 124),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨(R u36 Z2259 36),Z6580,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3551,Z7288,Z3551,Z3551⟩⟩,⟨⟨(R Z701 u94 94),Z4768,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1630 u64 64),Z5714,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u114 Z2596 114),Z6770,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3789,Z7637,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4086,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z947 84),Z4986,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6020,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2878,Z6934,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z398 1),(R Z4384 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1143 7),(R (R Z5290 u109 109) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2180,Z6316,Z2180,Z2180⟩,⟨Z3372,Z7175,Z3372,Z3372⟩⟩,⟨⟨(R u28 Z566 28),(R Z4607 u117 117),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 (R u27 Z1397 27) 28),(R Z5535 u93 93),(R u28 (R u27 Z1397 27) 28),(R u28 (R u27 Z1397 27) 28)⟩,⟨Z2313,Z6644,Z2313,Z2313⟩,⟨Z3595,Z7369,Z3595,Z3595⟩⟩,⟨⟨Z771,Z4796,Z771,Z771⟩,⟨(R u65 Z1700 65),Z5754,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2635 u59 59),Z6811,(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3835,Z7701,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,Z7801,(R u1 Z16 1)⟩,⟨(R Z807 u79 79),(R Z4874 u124 124),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨Z1805,(R Z5814 u124 124),Z1805,Z1805⟩,⟨(R u36 Z2672 36),Z6865,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨Z270,Z4214,Z270,Z270⟩,⟨Z1032,Z5048,Z1032,Z1032⟩,⟨(R Z1976 u104 104),Z6104,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2947 57),(R Z7017 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z469,Z4430,Z469,Z469⟩,⟨(R Z1203 u20 20),Z5345,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2225,Z6420,Z2225,Z2225⟩,⟨Z3458,Z7224,Z3458,Z3458⟩⟩,⟨⟨Z609,(R Z4659 u117 117),Z609,Z609⟩,⟨(R u62 Z1510 62),Z5598,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6718,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3674,Z7513,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3998,(R Z7843 u104 104),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R Z4929 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1828 36),(R Z5866 u124 124),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u62 Z2774 62),Z6887,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4263,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1080,(R Z5225 u93 93),Z1080,Z1080⟩,⟨(R u71 Z2022 71),Z6188,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3058 121),Z7059,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z489,(R Z4462 u124 124),Z489,Z489⟩,⟨Z1224,Z5383,Z1224,Z1224⟩,⟨(R u36 Z2247 36),Z6488,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3517,Z7266,Z3517,Z3517⟩⟩,⟨⟨Z664,(R (R Z4715 u117 117) u124 124),Z664,Z664⟩,⟨(R u63 (R u27 Z1572 27) 63),(R Z5627 u109 109),(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,⟨(R Z2503 u128 128),Z6744,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3739,Z7601,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4042 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u114 (R u84 Z903 84) 114),(R Z4966 u93 93),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1879,Z5964,Z1879,Z1879⟩,⟨(R u63 Z2836 63),Z6905,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4300 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1121,Z5261,Z1121,Z1121⟩,⟨(R u121 Z2123 121),Z6257,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3320,(R Z7147 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z551,Z4571,Z551,Z551⟩,⟨Z1322,(R Z5412 u117 117),Z1322,Z1322⟩,⟨Z2269,Z6592,Z2269,Z2269⟩,⟨Z3568,Z7301,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z707 7),Z4775,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5722,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R (R u114 Z2608 114) u122 122),Z6784,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3805,(R Z7655 u104 104),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4103,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z999 84),Z5005,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1928,Z6036,Z1928,Z1928⟩,⟨Z2885,(R Z6941 u104 104),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4392 u93 93) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1149 7),(R Z5305 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2187 u122 122),Z6340,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3384,Z7184,Z3384,Z3384⟩⟩,⟨⟨Z577,(R Z4615 u124 124),Z577,Z577⟩,⟨(R u28 (R u27 Z1404 27) 28),(R Z5544 u93 93),(R u28 (R u27 Z1404 27) 28),(R u28 (R u27 Z1404 27) 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6660,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3614,(R Z7389 u104 104),Z3614,Z3614⟩⟩,⟨⟨Z780,(R (R Z4822 u93 93) u117 117),Z780,Z780⟩,⟨Z1712,(R Z5770 u117 117),Z1712,Z1712⟩,⟨Z2647,Z6820,Z2647,Z2647⟩,⟨Z3854,Z7775,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,(R Z7823 u104 104),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),(R Z4887 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1815 u100 100),(R (R Z5828 u109 109) u117 117),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u114 (R u84 Z2696 84) 114),(R Z6874 u104 104),(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩⟩,⟨⟨Z291,(R Z4224 u109 109),Z291,Z291⟩,⟨Z1046,(R Z5194 u93 93),Z1046,Z1046⟩,⟨(R u7 Z1986 7),Z6124,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),Z7025,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z476,(R Z4440 u109 109),Z476,Z476⟩,⟨(R Z1208 u20 20),(R Z5350 u124 124),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2235,Z6436,Z2235,Z2235⟩,⟨Z3472,Z7232,Z3472,Z3472⟩⟩,⟨⟨Z621,(R Z4666 u124 124),Z621,Z621⟩,⟨(R u62 Z1518 62),(R Z5606 u124 124),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2454,Z6725,Z2454,Z2454⟩,⟨Z3707,Z7548,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4012,(R Z7847 u104 104),(R u1 Z37 1)⟩,⟨(R Z885 u20 20),Z4934,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1832 36),Z5890,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u62 Z2787 62),Z6892,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4274,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1088,(R Z5230 u93 93),Z1088,Z1088⟩,⟨(R u36 Z2042 36),Z6208,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z7064,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z493,(R Z4524 u109 109),Z493,Z493⟩,⟨Z1228,(R Z5390 u109 109),Z1228,Z1228⟩,⟨(R u36 Z2251 36),Z6512,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3528,Z7274,Z3528,Z3528⟩⟩,⟨⟨(R Z677 u46 46),(R Z4724 u124 124),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u127 127),(R Z5634 u117 117),(R (R (R Z1604 u79 79) u91 91) u127 127),(R (R (R Z1604 u79 79) u91 91) u127 127)⟩,⟨Z2507,Z6751,Z2507,Z2507⟩,⟨Z3756,Z7605,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4058,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z907,(R Z4972 u93 93),Z907,Z907⟩,⟨Z1894,Z5980,Z1894,Z1894⟩,⟨Z2857,(R Z6912 u104 104),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z362 71),(R Z4306 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1127 u94 94),(R Z5266 u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2159 u46 46),Z6272,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3326,Z7156,Z3326,Z3326⟩⟩,⟨⟨(R u28 Z556 28),Z4580,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5511 u93 93),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2289 u100 100) u124 124),Z6604,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3575,Z7334,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z716 7),Z4786,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),(R Z5729 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z6789,Z2613,Z2613⟩,⟨Z3823,Z7659,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4110,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1006 84),Z5018,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1948 u46 46),Z6052,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2900 u64 64),(R Z6954 u104 104),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4405 u93 93) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1165 71),(R Z5327 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2200,Z6356,Z2200,Z2200⟩,⟨Z3390,Z7194,Z3390,Z3390⟩⟩,⟨⟨Z585,(R Z4630 u109 109),Z585,Z585⟩,⟨(R u28 (R Z1420 u20 20) 28),(R (R Z5559 u93 93) u109 109),(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨(R u126 Z2391 126),(R Z6676 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3645,Z7393,Z3645,Z3645⟩⟩,⟨⟨Z795,(R Z4834 u117 117),Z795,Z795⟩,⟨(R u114 Z1744 114),(R Z5781 u124 124),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2655,Z6849,Z2655,Z2655⟩,⟨Z3861,Z7784,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3976,Z7827,(R u65 Z24 65)⟩,⟨(R u1 Z830 1),(R (R Z4899 u117 117) u124 124),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1820 36),(R (R (R Z5833 u109 109) u117 117) u124 124),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2731,Z6878,Z2731,Z2731⟩⟩,⟨⟨Z295,(R Z4239 u117 117),Z295,Z295⟩,⟨(R Z1072 u117 117),(R Z5200 u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1993 7),Z6144,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2960 121),Z7032,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z480,Z4450,Z480,Z480⟩,⟨(R u84 Z1213 84),Z5370,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2239,Z6452,Z2239,Z2239⟩,⟨Z3491,Z7258,Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),Z4700,(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨Z1553,(R Z5613 u117 117),Z1553,Z1553⟩,⟨(R (R Z2475 u46 46) u64 64),Z6732,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3715,Z7562,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4022,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z890 u20 20) u50 50),Z4941,(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨(R u36 Z1836 36),Z5918,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u126 Z2813 126),(R Z6896 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z334,(R Z4282 u109 109),Z334,Z334⟩,⟨Z1100,Z5236,Z1100,Z1100⟩,⟨Z2054,Z6224,Z2054,Z2054⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),Z7078,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4543,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u57 Z1242 57),(R (R Z5395 u109 109) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2255,Z6528,Z2255,Z2255⟩,⟨Z3545,(R Z7283 u104 104),Z3545,Z3545⟩⟩,⟨⟨Z683,Z4738,Z683,Z683⟩,⟨(R u28 Z1611 28),(R Z5645 u124 124),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z6759 u104 104),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3762,(R Z7626 u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4072,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,(R (R Z4977 u93 93) u124 124),Z917,Z917⟩,⟨(R Z1919 u109 109),Z6004,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2874 u117 117),Z6923,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4370 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1135 7),(R Z5275 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2171,Z6292,Z2171,Z2171⟩,⟨Z3352,(R Z7164 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z561,(R Z4590 u109 109),Z561,Z561⟩,⟨(R u27 Z1352 27),(R (R Z5517 u93 93) u117 117),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R (R Z2294 u100 100) u124 124),Z6628,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3589,Z7363,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z723 7),(R Z4791 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R Z5745 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,(R Z6801 u104 104),Z2623,Z2623⟩,⟨Z3829,(R Z7679 u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4189,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1015 84),(R Z5029 u109 109),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1957,Z6068,Z1957,Z1957⟩,⟨Z2917,Z6976,Z2917,Z2917⟩⟩,⟨⟨Z440,(R Z4410 u93 93),Z440,Z440⟩,⟨(R u71 Z1172 71),(R Z5333 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2212 u59 59),Z6380,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3425,Z7200,Z3425,Z3425⟩⟩,⟨⟨Z594,(R (R Z4636 u109 109) u117 117),Z594,Z594⟩,⟨(R Z1469 u61 61),(R (R (R Z5564 u93 93) u109 109) u124 124),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2402,(R Z6688 u104 104),Z2402,Z2402⟩,⟨Z3658,Z7440,Z3658,Z3658⟩⟩,⟨⟨Z799,(R Z4857 u124 124),Z799,Z799⟩,⟨(R u114 Z1757 114),(R Z5793 u109 109),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2660,Z6855,Z2660,Z2660⟩,⟨Z3868,(R Z7790 u104 104),Z3868,Z3868⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34346 ok34346)
