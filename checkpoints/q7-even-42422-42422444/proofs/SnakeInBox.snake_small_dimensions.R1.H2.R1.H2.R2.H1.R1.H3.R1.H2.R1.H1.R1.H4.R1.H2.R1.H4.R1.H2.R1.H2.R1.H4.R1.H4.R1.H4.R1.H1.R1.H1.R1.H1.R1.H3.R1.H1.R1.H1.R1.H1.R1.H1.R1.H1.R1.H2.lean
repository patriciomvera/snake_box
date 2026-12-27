import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s33617 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126453166161978) (lf 1071965570348073030) (lf 90117)) (node (lf 57727112241189) (lf 1008900880973905964) (lf 57727112241189) (lf 57727112241189)) (node (lf 12396716473473078771728) (lf 981902373625217110) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 17114800375) (lf 792726996127137800) (lf 17114800375) (lf 17114800375))) (node (node (lf 42334217805837) (lf 426008) (lf 42334217805837) (lf 42334217805837)) (node (lf 132504104607917) (lf 1026937269984591924) (lf 132504104607917) (lf 132504104607917)) (node (lf 12691792317210438565912) (lf 1130514566540247052) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3326223) (lf 7453250294686092181516) (lf 3326223) (lf 3326223))) (node (node (lf 117108525670533) (lf 1116978477548339228) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823216705583) (lf 15301640250) (lf 69823216705583) (lf 69823216705583)) (node (lf 15504007331) (lf 1130507971215212582) (lf 15504007331) (lf 15504007331)) (node (lf 3178833) (lf 7453367393773962166294) (lf 3178833) (lf 3178833))) (node (node (lf 6375858207) (lf 119852807700520) (lf 6375858207) (lf 6375858207)) (node (lf 118211393151171) (lf 119860458373196) (lf 118211393151171) (lf 118211393151171)) (node (lf 69826572574799) (lf 138004682096744) (lf 69826572574799) (lf 69826572574799)) (node (lf 3416479) (lf 972878685722574886) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1204359) (lf 981896878281670732) (lf 1204359) (lf 1204359)) (node (lf 90068884532267569981440010) (lf 139649520484396) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1744981) (lf 9371981937213971415130) (lf 1744981) (lf 1744981)) (node (lf 136905708437688) (lf 130854232637448) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 253969) (lf 14227767320) (lf 253969) (lf 253969)) (node (lf 34638307581975) (lf 139646433312820) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275482) (lf 137998642053140) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195173) (lf 6493992585651732906004) (lf 3195173) (lf 3195173))) (node (node (lf 118209782210711) (lf 126454307012636) (lf 118209782210711) (lf 118209782210711)) (node (lf 1581121) (lf 981902372551442490) (lf 1581121) (lf 1581121)) (node (lf 65428391796839) (lf 138001058758704) (lf 65428391796839) (lf 65428391796839)) (node (lf 3473755) (lf 972878684917268506) (lf 3473755) (lf 3473755))) (node (node (lf 123158188507292) (lf 15301640232) (lf 123158188507292) (lf 123158188507292)) (node (lf 99740291233317385855918090) (lf 119861129461846) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856913489) (lf 792714901499052040) (lf 62129856913489) (lf 62129856913489)) (node (lf 9328607272) (lf 8781623047872106397734) (lf 9328607272) (lf 9328607272)))) (node (node (node (lf 2483134469) (lf 1117018061242564708) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125901) (lf 1080963973643681844) (lf 130303739125901) (lf 130303739125901)) (node (lf 9003002017000365523092) (lf 137998104625160) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204511772910) (lf 118754235842568) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 927828394321723526) (lf 117654858416152) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 9076653869361651925158) (lf 864791191127326774) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832803997) (lf 137998776467478) (lf 14832803997) (lf 14832803997)) (node (lf 3309873) (lf 7453367392674450538516) (lf 3309873) (lf 3309873))) (node (node (lf 50031738740763) (lf 8855473069064303984668) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624729795) (lf 125351439925306) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846502) (lf 134704671424600) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3506533) (lf 765702103586127908) (lf 3506533) (lf 3506533))) (node (node (lf 1351717) (lf 1035953265466703912) (lf 1351717) (lf 1351717)) (node (lf 1495239061920055308) (lf 131956428636256) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 811059) (lf 972859988789870600) (lf 811059) (lf 811059)) (node (lf 1026915282369413164) (lf 855780693203468336) (lf 1026915282369413164) (lf 1026915282369413164)))) (node (node (node (lf 1188963496839159812) (lf 1026906483658555416) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 7449468971) (lf 1116998268757737524) (lf 7449468971) (lf 7449468971)) (node (lf 972895731106496662) (lf 16845094920) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3211529) (lf 666609716973174796) (lf 3211529) (lf 3211529))) (node (node (lf 10403094675) (lf 1008892084880736284) (lf 10403094675) (lf 10403094675)) (node (lf 532539) (lf 9371909859828724056118) (lf 532539) (lf 532539)) (node (lf 105785658223678075989245982) (lf 1130494776941264932) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195205) (lf 6494001593950499291158) (lf 3195205) (lf 3195205))) (node (node (lf 10537361557) (lf 112155286732840) (lf 10537361557) (lf 10537361557)) (node (lf 125908377247941) (lf 126456722931776) (lf 125908377247941) (lf 125908377247941)) (node (lf 58830516477995) (lf 138001863393348) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457393) (lf 1071946878650482724) (lf 3457393) (lf 3457393))) (node (node (lf 1368103) (lf 963864884029063212) (lf 1368103) (lf 1368103)) (node (lf 6376005711) (lf 139654083887216) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 891802890870751240) (lf 1859763) (lf 1859763)) (node (lf 136348770959412) (lf 111063023091786) (lf 136348770959412) (lf 136348770959412))))) (node (node (node (node (lf 155659) (lf 139647037456442) (lf 118754235842640) (lf 155659)) (node (lf 26940786647049) (lf 1144008871808286764) (lf 26940786647049) (lf 26940786647049)) (node (lf 6107619411) (lf 9371954913417183887446) (lf 6107619411) (lf 6107619411)) (node (lf 17114783975) (lf 909820588183601160) (lf 17114783975) (lf 17114783975))) (node (node (lf 81000834017453136398098442) (lf 136347495333912) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 131954281685164) (lf 1117009263874179124) (lf 131954281685164) (lf 131954281685164)) (node (lf 136904298930391) (lf 1130534357749841932) (lf 136904298930391) (lf 136904298930391)) (node (lf 3227927) (lf 792710507210866700) (lf 3227927) (lf 3227927))) (node (node (lf 116558232961156) (lf 7822239228152575868956) (lf 116558232961156) (lf 116558232961156)) (node (lf 96114251527134608856825886) (lf 16643981370) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1603338648727339076) (lf 137999850127398) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3375445) (lf 909809593470238742) (lf 3375445) (lf 3375445))) (node (node (lf 10671579287) (lf 7114014760) (lf 10671579287) (lf 10671579287)) (node (lf 963883583311200390) (lf 131955086458956) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 110621361578709332299202606) (lf 738667307118723080) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3441023) (lf 855775195645329446) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1335435) (lf 1008923973604081750) (lf 1335435) (lf 1335435)) (node (lf 11476942986) (lf 8855419034664868462636) (lf 11476942986) (lf 11476942986)) (node (lf 1531270608053633044) (lf 9371972933313251541088) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056411) (lf 104459913379848) (lf 2056411) (lf 2056411))) (node (node (lf 647199) (lf 15301640216) (lf 647199) (lf 647199)) (node (lf 101717107957927) (lf 954863182198292534) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126020867820241050) (lf 1130493676490096662) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3227943) (lf 6494001592850987663380) (lf 3227943) (lf 3227943))) (node (node (lf 963870386419851398) (lf 7822338307344378200092) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953575601) (lf 1144031961552699450) (lf 12953575601) (lf 12953575601)) (node (lf 65428391780423) (lf 138000521101360) (lf 65428391780423) (lf 65428391780423)) (node (lf 3244383) (lf 972862188887408666) (lf 3244383) (lf 3244383))) (node (node (lf 2617548835) (lf 16643981352) (lf 2617548835) (lf 2617548835)) (node (lf 8043708269824413548682) (lf 131955757547606) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1657386792662138960) (lf 972858889278226440) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 117657073008680) (lf 7453277332776530870314) (lf 117657073008680) (lf 117657073008680)))) (node (node (node (lf 10000375941) (lf 1117019160754192486) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 116553870164020) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232775720983) (lf 137999715434504) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162371) (lf 5682263784414951669772) (lf 3162371) (lf 3162371))) (node (node (lf 5435957261) (lf 1026943867054456856) (lf 5435957261) (lf 5435957261)) (node (lf 9076653868811560468630) (lf 117659958689846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034719) (lf 1130496975293464602) (lf 53332690034719) (lf 53332690034719)) (node (lf 3506485) (lf 909808493958610964) (lf 3506485) (lf 3506485))) (node (node (lf 85232590957989897477251082) (lf 94561490010152) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235375299) (lf 1080990361923141690) (lf 15235375299) (lf 15235375299)) (node (lf 9076870067985174806694) (lf 16845832296) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457383) (lf 7453277329477995986980) (lf 3457383) (lf 3457383))) (node (node (lf 55528894308389) (lf 1117019159478976552) (lf 55528894308389) (lf 55528894308389)) (node (lf 130305886871693) (lf 15301689444) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056437) (lf 747682203089190920) (lf 2056437) (lf 2056437)) (node (lf 100064886702132) (lf 96764003221552) (lf 100064886702132) (lf 100064886702132)))) (node (node (node (lf 106507) (lf 1144000075715018776) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 14630469684) (lf 1450033) (lf 1450033)) (node (lf 1108003719927611542) (lf 1130484879725854732) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3326217) (lf 6124994649384040972300) (lf 3326217) (lf 3326217))) (node (node (lf 12013723795) (lf 7822194192156302082076) (lf 12013723795) (lf 12013723795)) (node (lf 532533) (lf 1144014369366818870) (lf 532533) (lf 532533)) (node (lf 193520556818520) (lf 138001058660388) (lf 193520556818520) (lf 193520556818520)) (node (lf 3227975) (lf 747680006884605974) (lf 3227975) (lf 3227975))) (node (node (lf 121506572230797) (lf 136347495333928) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026937276964839618) (lf 139650862661696) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16175177957) (lf 138001997611078) (lf 16175177957) (lf 16175177957)) (node (lf 3424627) (lf 7969759143044550311974) (lf 3424627) (lf 3424627))) (node (node (lf 10846928735012546469922) (lf 94565113954348) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 7449731147) (lf 8486484170782192386124) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 90166933094408) (lf 2007269) (lf 2007269)) (node (lf 1035927979182309430) (lf 118759604682840) (lf 1035927979182309430) (lf 1035927979182309430))))) (node (node (node (node (lf 548883) (lf 1116998270033264704) (lf 130849266532446) (lf 548883)) (node (lf 1400875) (lf 117659287601196) (lf 1400875) (lf 1400875)) (node (lf 14295916739) (lf 9372026971011221946454) (lf 14295916739) (lf 14295916739)) (node (lf 16577781943) (lf 855780690384781320) (lf 16577781943) (lf 16577781943))) (node (node (lf 95118293049477) (lf 116553870163992) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691421747) (lf 1080981565829988404) (lf 3691421747) (lf 3691421747)) (node (lf 1117015867454570708) (lf 1130494775867523092) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3522841) (lf 972878683977744396) (lf 3522841) (lf 3522841))) (node (node (lf 30238247673875) (lf 1008892084880883740) (lf 30238247673875) (lf 30238247673875)) (node (lf 140200686117047) (lf 1035940071326974010) (lf 140200686117047) (lf 140200686117047)) (node (lf 130307497681093) (lf 138001058709546) (lf 130307497681093) (lf 130307497681093)) (node (lf 3490133) (lf 972859989864153110) (lf 3490133) (lf 3490133))) (node (node (lf 15100797085) (lf 12885426216) (lf 15100797085) (lf 15100797085)) (node (lf 8486466157489704943750) (lf 119860995244116) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140203907735759) (lf 855760899175186440) (lf 140203907735759) (lf 140203907735759)) (node (lf 1138712) (lf 7969885243834116915238) (lf 1138712) (lf 1138712)))) (node (node (node (lf 1597603) (lf 1144031962425442390) (lf 1597603) (lf 1597603)) (node (lf 26941055131661) (lf 12214255668) (lf 26941055131661) (lf 26941055131661)) (node (lf 117112149942421) (lf 9150666049822886068324) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007261) (lf 107757508788232) (lf 2007261) (lf 2007261))) (node (node (lf 1187975) (lf 1026937269984591896) (lf 1187975) (lf 1187975)) (node (lf 101717107859607) (lf 1035927976698921014) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305051) (lf 134702523662358) (lf 15101305051) (lf 15101305051)) (node (lf 3162411) (lf 747678908983590932) (lf 3162411) (lf 3162411))) (node (node (lf 48929945346057) (lf 8043735265026314502172) (lf 48929945346057) (lf 48929945346057)) (node (lf 4765294659) (lf 119853881704506) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526599) (lf 134702926594110) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408225) (lf 7010510435711887654948) (lf 3408225) (lf 3408225))) (node (node (lf 11476967587) (lf 1080976068271767592) (lf 11476967587) (lf 11476967587)) (node (lf 981897982089117834) (lf 125358956118106) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175186156) (lf 738672804676943880) (lf 16175186156) (lf 16175186156)) (node (lf 126453166161960) (lf 855785095679164458) (lf 126453166161960) (lf 126453166161960)))) (node (node (node (lf 13221666949) (lf 136348770959466) (lf 13221666949) (lf 13221666949)) (node (lf 1062944631225090188) (lf 126450682773556) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232641372183) (lf 16443179016) (lf 52232641372183) (lf 52232641372183)) (node (lf 3252619) (lf 6493920523659648335884) (lf 3252619) (lf 3252619))) (node (node (lf 1187981) (lf 139646433312792) (lf 1187981) (lf 1187981)) (node (lf 136352328261814) (lf 126456051843126) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701855) (lf 1130507970409906202) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522871) (lf 972858890352525332) (lf 3522871) (lf 3522871))) (node (node (lf 711654513434574986) (lf 11543085096) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55531042086981) (lf 139646433312826) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642343) (lf 1130512370872401982) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457387) (lf 101166076461092) (lf 3457387) (lf 3457387))) (node (node (lf 125905692565667) (lf 1117024657037197352) (lf 125905692565667) (lf 125905692565667)) (node (lf 990904631520952460) (lf 15435907174) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056439) (lf 909811792090447880) (lf 2056439) (lf 2056439)) (node (lf 1138740) (lf 104465953439806) (lf 1138740) (lf 1138740)))) (node (node (node (lf 1155211) (lf 327704) (lf 1155211) (lf 1155211)) (node (lf 62125695672361) (lf 868404) (lf 62125695672361) (lf 62125695672361)) (node (lf 48934106603545) (lf 1130494775330652172) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260685) (lf 7453160222693544607756) (lf 3260685) (lf 3260685))) (node (node (lf 1220629) (lf 864776894657495068) (lf 1220629) (lf 1220629)) (node (lf 434205) (lf 981890277923356730) (lf 434205) (lf 434205)) (node (lf 1859683) (lf 137999715794980) (lf 1859683) (lf 1859683)) (node (lf 3162443) (lf 7305703369191469744150) (lf 3162443) (lf 3162443))) (node (node (lf 121506572181645) (lf 12214255656) (lf 121506572181645) (lf 121506572181645)) (node (lf 8412670172895966150788) (lf 9371927879724791709760) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676909) (lf 138002266128458) (lf 15906676909) (lf 15906676909)) (node (lf 3375481) (lf 7305703377987562766374) (lf 3375481) (lf 3375481))) (node (node (lf 127005875298467) (lf 819749694074175532) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198023) (lf 9150548947436481200212) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 101166210138120) (lf 8121147495) (lf 8121147495)) (node (lf 105562444922938) (lf 107759119499332) (lf 105562444922938) (lf 105562444922938))))) (node (node (node (node (lf 1204357) (lf 15033524320) (lf 1204357) (lf 1204357)) (node (lf 58827831861283) (lf 126455380754476) (lf 58827831861283) (lf 58827831861283)) (node (lf 14430134419) (lf 8855446081551400173658) (lf 14430134419) (lf 14430134419)) (node (lf 206716307161192) (lf 96764002959368) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 7526974222789667537028) (lf 963875879145439256) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 100067571941522) (lf 123152416636980) (lf 100067571941522) (lf 100067571941522)) (node (lf 1794139) (lf 138001058529300) (lf 1794139) (lf 1794139)) (node (lf 3277083) (lf 828744804740546580) (lf 3277083) (lf 3277083))) (node (node (lf 10256777031044749778962) (lf 112160655638556) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 139650863194294) (lf 1008922871206674490) (lf 139650863194294) (lf 139650863194294)) (node (lf 1099004218327990436) (lf 138000118448170) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342681) (lf 7969732114849716273178) (lf 3342681) (lf 3342681))) (node (node (lf 15101075613) (lf 13690830888) (lf 15101075613) (lf 15101075613)) (node (lf 58829979639883) (lf 14227947604) (lf 58829979639883) (lf 58829979639883)) (node (lf 139654084813006) (lf 76971182751752) (lf 139654084813006) (lf 139654084813006)) (node (lf 94567328481320) (lf 909818391173873702) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 1409359877) (lf 1144034161180262490) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292621) (lf 1008906378532012084) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510330671253) (lf 9372063008604333998182) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826438225983) (lf 111056043720712) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1695883) (lf 1117009263874179096) (lf 1695883) (lf 1695883)) (node (lf 105015642742935) (lf 105565330604086) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305045) (lf 1130512368188047382) (lf 15101305045) (lf 15101305045)) (node (lf 3309867) (lf 792714905257377812) (lf 3309867) (lf 3309867))) (node (node (lf 50029859676187) (lf 9150539909450900865052) (lf 50029859676187) (lf 50029859676187)) (node (lf 13356277955) (lf 1035951066443415610) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941351) (lf 138001998348358) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375461) (lf 8781397866791225835556) (lf 3375461) (lf 3375461))) (node (node (lf 12013854883) (lf 119853881704488) (lf 12013854883) (lf 12013854883)) (node (lf 42336231399437) (lf 136354072559706) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 101165136265224) (lf 974947) (lf 974947)) (node (lf 139647305891880) (lf 7969885246033140170794) (lf 139647305891880) (lf 139647305891880)))) (node (node (node (lf 1630343) (lf 1144050654123114616) (lf 1630343) (lf 1630343)) (node (lf 4228259887) (lf 12885426228) (lf 4228259887) (lf 4228259887)) (node (lf 119311441748119) (lf 138001997414408) (lf 119311441748119) (lf 119311441748119)) (node (lf 3449251) (lf 7305577262904345001996) (lf 3449251) (lf 3449251))) (node (node (lf 1543675923) (lf 85765799608348) (lf 1543675923) (lf 1543675923)) (node (lf 3959840795) (lf 139650191573046) (lf 3959840795) (lf 3959840795)) (node (lf 69825364418639) (lf 137999044706330) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309887) (lf 6272631657866327261206) (lf 3309887) (lf 3309887))) (node (node (lf 1286173) (lf 100059182432296) (lf 1286173) (lf 1286173)) (node (lf 11953940565911115702276) (lf 117660629778496) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 62129454227497) (lf 138001460822078) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309935) (lf 90166933454884) (lf 3309935) (lf 3309935))) (node (node (lf 1026915284114751620) (lf 864785690750517292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062970472097415308) (lf 16107044970) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056419) (lf 765702099425329160) (lf 2056419) (lf 2056419)) (node (lf 125353654517812) (lf 107764488208452) (lf 125353654517812) (lf 125353654517812)))) (node (node (node (lf 1155085) (lf 11543085080) (lf 1155085) (lf 1155085)) (node (lf 91882494649641645491191824) (lf 1008918473160097844) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526963769429) (lf 138001058463756) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211535) (lf 7969732107153134878732) (lf 3211535) (lf 3211535))) (node (node (lf 46732801155093) (lf 1008892084880834588) (lf 46732801155093) (lf 46732801155093)) (node (lf 69823350956091) (lf 14227767354) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504023779) (lf 1130496976098770982) (lf 15504023779) (lf 15504023779)) (node (lf 3293515) (lf 972878684648833046) (lf 3293515) (lf 3293515))) (node (node (lf 4228112411) (lf 105557411708968) (lf 4228112411) (lf 4228112411)) (node (lf 1468220762757849154) (lf 1144019866924957760) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 62129856929895) (lf 138004682096720) (lf 62129856929895) (lf 62129856929895)) (node (lf 3473785) (lf 882806693175001126) (lf 3473785) (lf 3473785))) (node (node (lf 126456052375686) (lf 11543199788) (lf 126456052375686) (lf 126456052375686)) (node (lf 62128917192781) (lf 9150593983432754987092) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800663) (lf 972868784883023880) (lf 8523800663) (lf 8523800663)) (node (lf 119856096297018) (lf 8781560015069509140550) (lf 119856096297018) (lf 119856096297018)))))) (node (node (node (node (node (lf 155653) (lf 9329000506) (lf 111057654382666) (lf 155653)) (node (lf 26940786663433) (lf 1026915279751823404) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728595) (lf 9371927891819419615318) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 101166478606344) (lf 16712130791) (lf 16712130791))) (node (node (lf 80999653353768227677749252) (lf 125351036878872) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132503030833297) (lf 1035944469373550644) (lf 132503030833297) (lf 132503030833297)) (node (lf 12691900407449987498008) (lf 137998105182220) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3195157) (lf 7969759128750899150860) (lf 3195157) (lf 3195157))) (node (node (lf 85771907383428) (lf 1144000075715215388) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823216705567) (lf 15435874362) (lf 69823216705567) (lf 69823216705567)) (node (lf 1035953273856082082) (lf 1130512369261789222) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211601) (lf 882787995705966614) (lf 3211601) (lf 3211601))) (node (node (lf 1302683) (lf 123151745237032) (lf 1302683) (lf 1302683)) (node (lf 127007486173379) (lf 123158993305676) (lf 127007486173379) (lf 127007486173379)) (node (lf 69826438324327) (lf 666609712007053320) (lf 69826438324327) (lf 69826438324327)) (node (lf 3359103) (lf 101166210596902) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1335431) (lf 1117004867103031372) (lf 1335431) (lf 1335431)) (node (lf 94569476931722) (lf 9371864818334892130348) (lf 94569476931722) (lf 94569476931722)) (node (lf 48933972254741) (lf 1080983764853407834) (lf 48933972254741) (lf 48933972254741)) (node (lf 1121531563521802424) (lf 891817184522125320) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 253963) (lf 14362001432) (lf 253963) (lf 253963)) (node (lf 11437512784544503578662) (lf 864791188308705334) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224209946) (lf 137998642167828) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227941) (lf 7969732111551181389844) (lf 3227941) (lf 3227941))) (node (node (lf 819742003734659206) (lf 131951865233436) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362592305) (lf 1035945568885194810) (lf 4362592305) (lf 4362592305)) (node (lf 61029942616135) (lf 1130507971886301232) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490139) (lf 101165405372442) (lf 3490139) (lf 3490139))) (node (node (lf 123158188507280) (lf 15435874344) (lf 123158188507280) (lf 123158188507280)) (node (lf 99740291233317385788735498) (lf 123159664394326) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856913457) (lf 101165002031112) (lf 62129856913457) (lf 62129856913457)) (node (lf 105562444922920) (lf 91266445197350) (lf 105562444922920) (lf 105562444922920)))) (node (node (node (lf 4630618117) (lf 1144039659006836836) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 105557411708980) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834291348) (lf 137998641561608) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1148555360443678910) (lf 130849266450440) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1187857) (lf 1144031961552699416) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 9371810780636921724982) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832738461) (lf 1130534358420930582) (lf 14832738461) (lf 14832738461)) (node (lf 3326257) (lf 882786896194338836) (lf 3326257) (lf 3326257))) (node (node (lf 50031738707987) (lf 9371981903129110954012) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161600707) (lf 1080989262411497530) (lf 14161600707) (lf 14161600707)) (node (lf 1071983720075411622) (lf 16443179102) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3359079) (lf 828759099465662500) (lf 3359079) (lf 3359079))) (node (node (lf 55528088969251) (lf 1080989262411497512) (lf 55528088969251) (lf 55528088969251)) (node (lf 130305886871749) (lf 136354475212896) (lf 130305886871749) (lf 130305886871749)) (node (lf 679987) (lf 82469680496648) (lf 679987) (lf 679987)) (node (lf 94567328989228) (lf 7969885249331675054128) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 1188972292932182020) (lf 1035913683047514136) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 4228243495) (lf 13690830900) (lf 4228243495) (lf 4228243495)) (node (lf 1108004270019068054) (lf 16845176840) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3227913) (lf 666609717644263436) (lf 3227913) (lf 3227913))) (node (node (lf 12013707411) (lf 774704901304713244) (lf 12013707411) (lf 12013707411)) (node (lf 483381) (lf 8265123229802647207990) (lf 483381) (lf 483381)) (node (lf 1843297) (lf 1130496975964553252) (lf 1843297) (lf 1843297)) (node (lf 3227973) (lf 828753600967917590) (lf 3227973) (lf 3227973))) (node (node (lf 10537361549) (lf 123151745187880) (lf 10537361549) (lf 10537361549)) (node (lf 117111747289221) (lf 12885770304) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630363545429098570) (lf 1130534361507938372) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3482023) (lf 828755801064947750) (lf 3482023) (lf 3482023))) (node (node (lf 56628003282983) (lf 981879282806980652) (lf 56628003282983) (lf 56628003282983)) (node (lf 7449747535) (lf 139654620758136) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 909817289648668680) (lf 1728691) (lf 1728691)) (node (lf 139647305891892) (lf 111063023288394) (lf 139647305891892) (lf 139647305891892))))) (node (node (node (node (lf 286731) (lf 139647305891898) (lf 130849266532432) (lf 286731)) (node (lf 57727649128485) (lf 105564659515436) (lf 57727649128485) (lf 57727649128485)) (node (lf 6107586579) (lf 9371972927815693402198) (lf 6107586579) (lf 6107586579)) (node (lf 17114783959) (lf 972870983906312200) (lf 17114783959) (lf 17114783959))) (node (node (lf 95117487743109) (lf 139646432870424) (lf 95117487743109) (lf 95117487743109)) (node (lf 131953275011216) (lf 1144030862041055284) (lf 131953275011216) (lf 131953275011216)) (node (lf 136904298930389) (lf 1130485979774369812) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277079) (lf 882806691430170636) (lf 3277079) (lf 3277079))) (node (node (lf 954848892909928580) (lf 864776894657544220) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 96114251527134608588390430) (lf 17046683706) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1603338648727339044) (lf 1130534359494672422) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3391829) (lf 7969903249436533407766) (lf 3391829) (lf 3391829))) (node (node (lf 12819095707) (lf 131948912001064) (lf 12819095707) (lf 12819095707)) (node (lf 1035941177349128326) (lf 136353133035596) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 110621361574202983892762670) (lf 747674506507681800) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3473791) (lf 7453367402570055188518) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1597579) (lf 1035945568885194763) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 8855446056262632734764) (lf 1417261) (lf 1417261)) (node (lf 1531272257522401300) (lf 1080987063388291168) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056429) (lf 104460584468488) (lf 2056429) (lf 2056429))) (node (node (lf 647215) (lf 16107044888) (lf 647215) (lf 647215)) (node (lf 101717107957911) (lf 963870381587251254) (lf 101717107957911) (lf 101717107957911)) (node (lf 1126020867820175514) (lf 1130494776001740822) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3260711) (lf 828753600833699860) (lf 3260711) (lf 3260711))) (node (node (lf 7896026205551422750854) (lf 8486421093999130017820) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526449) (lf 1008926169741606970) (lf 12953526449) (lf 12953526449)) (node (lf 61029808136231) (lf 138000521216048) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277151) (lf 6272640672762163413028) (lf 3277151) (lf 3277151))) (node (node (lf 2885984291) (lf 17046683688) (lf 2885984291) (lf 2885984291)) (node (lf 927853687049044106) (lf 136353804124246) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1657386792662138928) (lf 81370168852488) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 119856096297000) (lf 792726998274670634) (lf 119856096297000) (lf 119856096297000)))) (node (node (node (lf 11074117765) (lf 1144040757645852683) (lf 11074117765) (lf 11074117765)) (node (lf 792728653582860428) (lf 117653516009524) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48934106488855) (lf 137999849668616) (lf 48934106488855) (lf 48934106488855)) (node (lf 3187075) (lf 6051198665889813790732) (lf 3187075) (lf 3187075))) (node (node (lf 3288473609) (lf 123152416636952) (lf 3288473609) (lf 3288473609)) (node (lf 136902151184567) (lf 119858981978166) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825498701911) (lf 1130500273828397082) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522869) (lf 909808495569223700) (lf 3522869) (lf 3522869))) (node (node (lf 85232590957989897410068490) (lf 819749693805658152) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8338874188302428700867) (lf 1117019159478976570) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243941) (lf 134706147819630) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359083) (lf 7969786163542802956324) (lf 3359083) (lf 3359083))) (node (node (lf 55528894341157) (lf 131948912394280) (lf 55528894341157) (lf 55528894341157)) (node (lf 121509793800333) (lf 131956697071716) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007267) (lf 765696601867108360) (lf 2007267) (lf 2007267)) (node (lf 9328607284) (lf 972874282844225584) (lf 9328607284) (lf 9328607284)))) (node (node (node (lf 221195) (lf 94560953106456) (lf 221195) (lf 221195)) (node (lf 26941189365801) (lf 15033172020) (lf 26941189365801) (lf 26941189365801)) (node (lf 1777753) (lf 1130485979237498892) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 6272568601973985820684) (lf 3178765) (lf 3178765))) (node (node (lf 14161207443) (lf 9150359765465805717532) (lf 14161207443) (lf 14161207443)) (node (lf 532525) (lf 12885426234) (lf 532525) (lf 532525)) (node (lf 193520556769360) (lf 1130507971080994852) (lf 193520556769360) (lf 193520556769360)) (node (lf 3260743) (lf 7969741119849947774998) (lf 3260743) (lf 3260743))) (node (node (lf 10537312397) (lf 139646432870440) (lf 10537312397) (lf 10537312397)) (node (lf 954875284410613892) (lf 9371900858127027437632) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16175177933) (lf 1130534361642156102) (lf 16175177933) (lf 16175177933)) (node (lf 3473779) (lf 8781415882289246978086) (lf 3473779) (lf 3473779))) (node (node (lf 10847144907794660253730) (lf 1080958476085526572) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 6375989319) (lf 981896876067078220) (lf 6375989319) (lf 6375989319)) (node (lf 2007253) (lf 1071946878649925640) (lf 2007253) (lf 2007253)) (node (lf 100064887128118) (lf 12348883038) (lf 100064887128118) (lf 100064887128118))))) (node (node (node (node (lf 548899) (lf 13691347020) (lf 548899) (lf 548899)) (node (lf 58827026571307) (lf 119858310889516) (lf 58827026571307) (lf 58827026571307)) (node (lf 14295916691) (lf 8412724223781565628506) (lf 14295916691) (lf 14295916691)) (node (lf 16577650871) (lf 891809487940616200) (lf 16577650871) (lf 16577650871))) (node (node (lf 112711552835717) (lf 119852807700504) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959873587) (lf 1144031961552699444) (lf 3959873587) (lf 3959873587)) (node (lf 136354006221012) (lf 1130496974890811412) (lf 136354006221012) (lf 136354006221012)) (node (lf 3162395) (lf 76972793921548) (lf 3162395) (lf 3162395))) (node (node (lf 30238650343447) (lf 1116978477548388380) (lf 30238650343447) (lf 30238650343447)) (node (lf 140200686117023) (lf 112157300195386) (lf 140200686117023) (lf 140200686117023)) (node (lf 130307497435301) (lf 1130507971483648042) (lf 130307497435301) (lf 130307497435301)) (node (lf 3539285) (lf 8781623039076013375510) (lf 3539285) (lf 3539285))) (node (node (lf 15101075615) (lf 981890277923356712) (lf 15101075615) (lf 15101075615)) (node (lf 1663051) (lf 123159530176596) (lf 1663051) (lf 1663051)) (node (lf 140203773452495) (lf 882782497342062600) (lf 140203773452495) (lf 140203773452495)) (node (lf 85771235524636) (lf 891803991993270310) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 7158066364012550996100) (lf 1035947770123173978) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 918834384642424884) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510599237829) (lf 1117019159479009382) (lf 121510599237829) (lf 121510599237829)) (node (lf 1941725) (lf 909835981346619400) (lf 1941725) (lf 1941725))) (node (node (lf 1302673) (lf 1035944469373550616) (lf 1302673) (lf 1302673)) (node (lf 135802102669479) (lf 100062672142390) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853205) (lf 138001058545686) (lf 14832853205) (lf 14832853205)) (node (lf 3195179) (lf 7969759133148945661972) (lf 3195179) (lf 3195179))) (node (node (lf 48929945329673) (lf 8412670146501176623132) (lf 48929945329673) (lf 48929945329673)) (node (lf 5033730115) (lf 1080983764853276730) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526567) (lf 138001461477438) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440993) (lf 7305658340891777351716) (lf 3440993) (lf 3440993))) (node (node (lf 12013838499) (lf 1117004865827602472) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 126458467762266) (lf 1679437) (lf 1679437)) (node (lf 132507124990128) (lf 747680004065902600) (lf 132507124990128) (lf 132507124990128)) (node (lf 9329000488) (lf 972878685991010346) (lf 9329000488) (lf 9329000488)))) (node (node (node (lf 13221798021) (lf 139647305891946) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693858444) (lf 7114014772) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 65426780905495) (lf 16845832200) (lf 65426780905495) (lf 65426780905495)) (node (lf 3318163) (lf 828743704692031500) (lf 3318163) (lf 3318163))) (node (node (lf 11879456909) (lf 1117024657037197336) (lf 11879456909) (lf 11879456909)) (node (lf 16644571321) (lf 12214681654) (lf 16644571321) (lf 16644571321)) (node (lf 69825364451415) (lf 1130511268944838682) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211583) (lf 7010456384819777716246) (lf 3211583) (lf 3211583))) (node (node (lf 981871590655615114) (lf 963864884028997672) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 55530505150469) (lf 1144046255204073530) (lf 55530505150469) (lf 55530505150469)) (node (lf 62129454243881) (lf 1130514569895690302) (lf 62129454243881) (lf 62129454243881)) (node (lf 3506539) (lf 7969849213937586257956) (lf 3506539) (lf 3506539))) (node (node (lf 125905692565637) (lf 1144046255204073512) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062962225558880396) (lf 131956831289446) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023651) (lf 84667764260872) (lf 2023651) (lf 2023651)) (node (lf 112159514787892) (lf 104465953521726) (lf 112159514787892) (lf 112159514787892)))) (node (node (node (lf 1269899) (lf 119852807553048) (lf 1269899) (lf 1269899)) (node (lf 62126769446953) (lf 16107044916) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526963769431) (lf 1130496974353940492) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293453) (lf 675616915288408076) (lf 3293453) (lf 3293453))) (node (node (lf 46732801122323) (lf 10469408796) (lf 46732801122323) (lf 46732801122323)) (node (lf 368669) (lf 1080969471201902650) (lf 368669) (lf 368669)) (node (lf 6913040483) (lf 137999715909668) (lf 6913040483) (lf 6913040483)) (node (lf 3195211) (lf 7969786155846221561878) (lf 3195211) (lf 3195211))) (node (node (lf 990878240020267148) (lf 918834384642424872) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026937276964839556) (lf 1035933474525855808) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15906480301) (lf 1130534361910591562) (lf 15906480301) (lf 15906480301)) (node (lf 3408249) (lf 7969786164642314584102) (lf 3408249) (lf 3408249))) (node (node (lf 100066766635142) (lf 100067101294636) (lf 100066766635142) (lf 100066766635142)) (node (lf 16040714443) (lf 8855419056655101018196) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 855775192826560520) (lf 8121147479) (lf 8121147479)) (node (lf 1105978) (lf 972885278631592004) (lf 1105978) (lf 1105978))))) (node (node (node (node (lf 1335429) (lf 15436177510) (lf 1335429) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 11543593004) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698569923) (lf 9371972930014716657754) (lf 14698569923) (lf 14698569923)) (node (lf 206716307161176) (lf 111063023042568) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7527046280383705464964) (lf 105560230330392) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3557072917) (lf 1080987063388209204) (lf 3557072917) (lf 3557072917)) (node (lf 52232909905995) (lf 1130507970007253012) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293467) (lf 7010438369321756573716) (lf 3293467) (lf 3293467))) (node (node (lf 10256777044239291973655) (lf 116558702215196) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 139650863194270) (lf 1035944469373550650) (lf 139650863194270) (lf 139650863194270)) (node (lf 9003074083391570215076) (lf 138000118562858) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359067) (lf 828753601236353050) (lf 3359067) (lf 3359067))) (node (node (lf 15101075601) (lf 14227767336) (lf 15101075601) (lf 15101075601)) (node (lf 58829979607107) (lf 131955623329876) (lf 58829979607107) (lf 58829979607107)) (node (lf 1144046262788341966) (lf 76972122275848) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 9328558120) (lf 8781559997477323096102) (lf 9328558120) (lf 9328558120)))) (node (node (node (lf 2483101701) (lf 1144034161448697946) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577771) (lf 1026920777309929524) (lf 130304007577771) (lf 130304007577771)) (node (lf 9003002018649834406084) (lf 1117024657037197418) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1720444884563640414) (lf 111056983244808) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1302663) (lf 1144030862041055256) (lf 1302663) (lf 1302663)) (node (lf 135802505322647) (lf 7527136373262611120182) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101305037) (lf 1130514567211335702) (lf 15101305037) (lf 15101305037)) (node (lf 3178801) (lf 855785094202769428) (lf 3178801) (lf 3178801))) (node (node (lf 50029725442067) (lf 9371900838335818137628) (lf 50029725442067) (lf 50029725442067)) (node (lf 13624713411) (lf 123152416636986) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 138002266783818) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391845) (lf 6494019616045590200356) (lf 3391845) (lf 3391845))) (node (node (lf 15235080355) (lf 1080983764853276712) (lf 15235080355) (lf 15235080355)) (node (lf 44535388872717) (lf 139652607492186) (lf 44535388872717) (lf 44535388872717)) (node (lf 974931) (lf 855766396733407240) (lf 974931) (lf 974931)) (node (lf 94567328546860) (lf 8781541985277836836906) (lf 94567328546860) (lf 94567328546860)))) (node (node (node (lf 22541666164741) (lf 774704900767711256) (lf 22541666164741) (lf 22541666164741)) (node (lf 7449485359) (lf 954868679756480564) (lf 7449485359) (lf 7449485359)) (node (lf 135804250415303) (lf 138002265882632) (lf 135804250415303) (lf 135804250415303)) (node (lf 3482023) (lf 7453151215494289850380) (lf 3482023) (lf 3482023))) (node (node (lf 1812111379) (lf 10469310492) (lf 1812111379) (lf 1812111379)) (node (lf 3959775259) (lf 8043699250522946633782) (lf 3959775259) (lf 3959775259)) (node (lf 105785658228184424664186958) (lf 137999044821018) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3350935) (lf 6493992586751244533782) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 3892740136) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289283) (lf 119859653066816) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500738601) (lf 1130534361105285182) (lf 66527500738601) (lf 66527500738601)) (node (lf 3342703) (lf 972867685774458916) (lf 3342703) (lf 3342703))) (node (node (lf 125355399856260) (lf 11543150636) (lf 125355399856260) (lf 125355399856260)) (node (lf 1695823) (lf 16643981418) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 792723697592205320) (lf 2056403) (lf 2056403)) (node (lf 126450682724363) (lf 972886383511928902) (lf 126450682724363) (lf 126450682724363)))) (node (node (node (lf 24740957921293) (lf 954857684640038936) (lf 24740957921293) (lf 24740957921293)) (node (lf 91882494649641645491159056) (lf 1080976068271767604) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 53332287332377) (lf 1130507969470382092) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244303) (lf 738667311682322444) (lf 3244303) (lf 3244303))) (node (node (lf 46732801187861) (lf 1026906483658752028) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823350956087) (lf 14362001466) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789635) (lf 1130500274633703462) (lf 15369789635) (lf 15369789635)) (node (lf 3342667) (lf 101165136855062) (lf 3342667) (lf 3342667))) (node (node (lf 6375596059) (lf 475176) (lf 6375596059) (lf 6375596059)) (node (lf 1468229558850871362) (lf 9372026958916594040896) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 69826572574827) (lf 138003205570648) (lf 69826572574827) (lf 69826572574827)) (node (lf 3506553) (lf 891813892429758502) (lf 3506553) (lf 3506553))) (node (node (lf 1035927981061849222) (lf 918828887084318764) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12396644407632502292496) (lf 9372026969911710318676) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8523800631) (lf 91265773649928) (lf 8523800631) (lf 8523800631)) (node (lf 125353654517818) (lf 972886378143219782) (lf 125353654517818) (lf 125353654517818)))))) (node (node (node (node (node (lf 286725) (lf 131950724382778) (lf 972888577166475338) (lf 286725)) (node (lf 57727649128487) (lf 1035922479140782124) (lf 57727649128487) (lf 57727649128487)) (node (lf 5839167571) (lf 8412724221582542372950) (lf 5839167571) (lf 5839167571)) (node (lf 16712130775) (lf 855777391849848840) (lf 16712130775) (lf 16712130775))) (node (node (lf 81000833945388945089052676) (lf 126450682724376) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132504104607889) (lf 116555346772020) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709622509781) (lf 137998105296908) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162391) (lf 765688909446594572) (lf 3162391) (lf 3162391))) (node (node (lf 954848892909928580) (lf 7084369465202851627036) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823216672815) (lf 868410) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876069) (lf 1130514568285077542) (lf 1876069) (lf 1876069)) (node (lf 3244369) (lf 882787997316579350) (lf 3244369) (lf 3244369))) (node (node (lf 1302679) (lf 125351036928040) (lf 1302679) (lf 1302679)) (node (lf 127008023044291) (lf 126457528238156) (lf 127008023044291) (lf 127008023044291)) (node (lf 69826438291535) (lf 675616911396012040) (lf 69826438291535) (lf 69826438291535)) (node (lf 3383707) (lf 101166210678822) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597575) (lf 1117009265149542484) (lf 1597575) (lf 1597575)) (node (lf 11544125578) (lf 8412670155297269645356) (lf 11544125578) (lf 11544125578)) (node (lf 1531272257522516036) (lf 1144034160576118874) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136905573990584) (lf 909831583300042760) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 385035) (lf 14630469656) (lf 385035) (lf 385035)) (node (lf 11437512784544503578646) (lf 12214288438) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558295504352788506) (lf 1130534358286712852) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162407) (lf 738671709057744916) (lf 3162407) (lf 3162407))) (node (node (lf 963857191810515078) (lf 136349911810076) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106115691389105) (lf 117654858416186) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029942616103) (lf 1130512369932877872) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162463) (lf 855768597904474138) (lf 3162463) (lf 3162463))) (node (node (lf 123158188490896) (lf 868392) (lf 123158188490896) (lf 123158188490896)) (node (lf 120410416455883) (lf 126458199326806) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856716849) (lf 855765297221763080) (lf 62129856716849) (lf 62129856716849)) (node (lf 1138728) (lf 1071947978162028582) (lf 1138728) (lf 1138728)))) (node (node (node (lf 4630683653) (lf 126453166194790) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577765) (lf 475188) (lf 130304007577765) (lf 130304007577765)) (node (lf 1761367) (lf 137998775795720) (lf 1761367) (lf 1761367)) (node (lf 140204511772862) (lf 130849266532360) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 1140957193) (lf 1008926169741606936) (lf 1140957193) (lf 1140957193)) (node (lf 9076626847213796245654) (lf 112162400469046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034775) (lf 1130493676758532122) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391797) (lf 882786897804951572) (lf 3391797) (lf 3391797))) (node (node (lf 85231410240267290920763402) (lf 1144000075715657756) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235342531) (lf 1144039658134208570) (lf 15235342531) (lf 15235342531)) (node (lf 1108012517094375590) (lf 16845832286) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3408231) (lf 7010555471708161441828) (lf 3408231) (lf 3408231))) (node (node (lf 29140078370853) (lf 1117018059967332392) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713566560397) (lf 139653010145376) (lf 112713566560397) (lf 112713566560397)) (node (lf 1666396739890462770) (lf 82470351585288) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 1080958477897957420) (lf 891809489551409200) (lf 1080958477897957420) (lf 1080958477897957420)))) (node (node (node (lf 1188972293469110281) (lf 85769020735512) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 7449468967) (lf 14227767348) (lf 7449468967) (lf 7449468967)) (node (lf 9076770979996205891734) (lf 138004682096648) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260681) (lf 8781316788803793485836) (lf 3260681) (lf 3260681))) (node (node (lf 14161191059) (lf 774704901707366428) (lf 14161191059) (lf 14161191059)) (node (lf 483373) (lf 9371927874227233570870) (lf 483373) (lf 483373)) (node (lf 53332690018385) (lf 1130500274499485732) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162439) (lf 7231871356900223533078) (lf 3162439) (lf 3162439))) (node (node (lf 14832345243) (lf 7113965608) (lf 14832345243) (lf 14832345243)) (node (lf 125907840311429) (lf 131954281152576) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630363545429098538) (lf 1130514570432561222) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3359091) (lf 7231889380094826070054) (lf 3359091) (lf 3359091))) (node (node (lf 56628540153895) (lf 1008900880973856812) (lf 56628540153895) (lf 56628540153895)) (node (lf 5302214727) (lf 8855392030659290234956) (lf 5302214727) (lf 5302214727)) (node (lf 9224480056518695862450) (lf 972867685371379720) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 100064886734902) (lf 12348883024) (lf 100064886734902) (lf 100064886734902))))) (node (node (node (node (lf 548875) (lf 1026926277485690944) (lf 118754235891800) (lf 548875)) (node (lf 57727112224777) (lf 112161729380396) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430150867) (lf 9371981935014948159574) (lf 14430150867) (lf 14430150867)) (node (lf 17114783927) (lf 93464796938248) (lf 17114783927) (lf 17114783927))) (node (node (lf 95118293082253) (lf 954863182198259736) (lf 95118293082253) (lf 95118293082253)) (node (lf 1080969475564863632) (lf 981902372551442484) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1117015867454570708) (lf 1130488178797658132) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3293463) (lf 909828289194442764) (lf 3293463) (lf 3293463))) (node (node (lf 116558702747780) (lf 10469457948) (lf 116558702747780) (lf 116558702747780)) (node (lf 96114251522628260181950494) (lf 981896874993221690) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1603336999258325028) (lf 1130500274902138922) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424597) (lf 82470352060438) (lf 3424597) (lf 3424597))) (node (node (lf 12819095703) (lf 136347495383080) (lf 12819095703) (lf 12819095703)) (node (lf 1035945575395639430) (lf 139651667968076) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 140203907735783) (lf 765688905285599240) (lf 140203907735783) (lf 140203907735783)) (node (lf 3506559) (lf 7453376409769309945894) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1335443) (lf 1117010364661170262) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 9372026947921477763116) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307530437) (lf 8855473108646722584676) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056413) (lf 1071961172301299720) (lf 2056413) (lf 2056413))) (node (node (lf 9961593105864873607178) (lf 16643981336) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 105015777091751) (lf 981884780365168694) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224362949183415074970) (lf 1130496975025029142) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3309863) (lf 7969741118750436147220) (lf 3309863) (lf 3309863))) (node (node (lf 13745439023113) (lf 918820093004709916) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115624272048) (lf 1026940568519524410) (lf 106115624272048) (lf 106115624272048)) (node (lf 108203214782563847118798918) (lf 138000521297968) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3318163) (lf 6494001601647080685604) (lf 3318163) (lf 3318163))) (node (node (lf 2886000675) (lf 981896874993221672) (lf 2886000675) (lf 2886000675)) (node (lf 981897982156300426) (lf 139652339056726) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1657386792259289136) (lf 81370839941128) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 125353654517800) (lf 7969786166841337839658) (lf 125353654517800) (lf 125353654517800)))) (node (node (node (lf 13221601413) (lf 1144040758518464614) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693907620) (lf 119852807700532) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232641470535) (lf 138000118136840) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195139) (lf 6124985642184786214924) (lf 3195139) (lf 3195139))) (node (node (lf 5435957257) (lf 1144037459110920216) (lf 5435957257) (lf 5435957257)) (node (lf 12886417590) (lf 123157516910646) (lf 12886417590) (lf 12886417590)) (node (lf 53332690001951) (lf 134702523695130) (lf 53332690001951) (lf 53332690001951)) (node (lf 3359031) (lf 81370840432660) (lf 3359031) (lf 3359031))) (node (node (lf 120407194837147) (lf 94561892663336) (lf 120407194837147) (lf 120407194837147)) (node (lf 1613893) (lf 1144040757645852730) (lf 1613893) (lf 1613893)) (node (lf 66527500755045) (lf 138004682702958) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391851) (lf 792723701350400036) (lf 3391851) (lf 3391851))) (node (node (lf 88253503491431971867082756) (lf 136347495776296) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130305886822541) (lf 136354743648356) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007251) (lf 855768595756695560) (lf 2007251) (lf 2007251)) (node (lf 105562444922932) (lf 909831590682116158) (lf 105562444922932) (lf 105562444922932)))) (node (node (node (lf 352267) (lf 3489988632) (lf 352267) (lf 352267)) (node (lf 62125695688745) (lf 15301640244) (lf 62125695688745) (lf 62125695688745)) (node (lf 53332287348821) (lf 1130488178260787212) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195149) (lf 6493929530858903093260) (lf 3195149) (lf 3195149))) (node (node (lf 12013756563) (lf 819740897712701468) (lf 12013756563) (lf 12013756563)) (node (lf 532509) (lf 954868679756480570) (lf 532509) (lf 532509)) (node (lf 15101305049) (lf 1130512369127571492) (lf 15101305049) (lf 15101305049)) (node (lf 3293511) (lf 6494019608349008805910) (lf 3293511) (lf 3293511))) (node (node (lf 14832345237) (lf 100059450884136) (lf 14832345237) (lf 14832345237)) (node (lf 1026932878448541828) (lf 963875880487796800) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175177901) (lf 138002265931850) (lf 16175177901) (lf 16175177901)) (node (lf 3506547) (lf 828759099599880230) (lf 3506547) (lf 3506547))) (node (node (lf 10847144912193109426215) (lf 1116987273641361452) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 7449731143) (lf 8855419052257054507084) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 765703198936973320) (lf 2023543) (lf 2023543)) (node (lf 1080963975456096310) (lf 130854232637544) (lf 1080963975456096310) (lf 1080963975456096310))))) (node (node (node (node (lf 9518817198302440800260) (lf 14227767307) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 58827831877675) (lf 123156845821996) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698602707) (lf 8486511200076538052698) (lf 14698602707) (lf 14698602707)) (node (lf 2039929) (lf 909823886718533640) (lf 2039929) (lf 2039929))) (node (node (lf 112711552966797) (lf 7114014744) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388643) (lf 119853881704500) (lf 12282388643) (lf 12282388643)) (node (lf 136354476007638) (lf 1130500273425743892) (lf 136354476007638) (lf 136354476007638)) (node (lf 3195163) (lf 972854492306014220) (lf 3195163) (lf 3195163))) (node (node (lf 47832447000599) (lf 1144000075715264540) (lf 47832447000599) (lf 47832447000599)) (node (lf 140200551833759) (lf 1144026463994478650) (lf 140200551833759) (lf 140200551833759)) (node (lf 1099008066820260036) (lf 1130512369530224682) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3359063) (lf 6272631660065350516762) (lf 3359063) (lf 3359063))) (node (node (lf 12953297041) (lf 1026926274868150312) (lf 12953297041) (lf 12953297041)) (node (lf 50032947060803) (lf 125358553464916) (lf 50032947060803) (lf 50032947060803)) (node (lf 139654084813030) (lf 891789696731021320) (lf 139654084813030) (lf 139654084813030)) (node (lf 85771235573788) (lf 8781541983078813581350) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 1089541) (lf 1080983766665396314) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 954863182198259764) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510599237781) (lf 9150666050922397696102) (lf 121510599237781) (lf 121510599237781)) (node (lf 137455329968348) (lf 972886377069330440) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1695889) (lf 116555346771992) (lf 1695889) (lf 1695889)) (node (lf 105015642841239) (lf 1080963973643714614) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832853197) (lf 1130507970141470742) (lf 14832853197) (lf 14832853197)) (node (lf 3244331) (lf 7231916391796985692180) (lf 3244331) (lf 3244331))) (node (node (lf 1261056275853246472) (lf 8486457122796149047324) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 5033746499) (lf 1144034160575987770) (lf 5033746499) (lf 5033746499)) (node (lf 127008828350631) (lf 134703329247300) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490145) (lf 7969741127546529169444) (lf 3490145) (lf 3490145))) (node (node (lf 15235063971) (lf 981902372551442472) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921925) (lf 14630600794) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175186096) (lf 765694402843820040) (lf 16175186096) (lf 16175186096)) (node (lf 131950724382760) (lf 101166479114282) (lf 131950724382760) (lf 131950724382760)))) (node (node (node (lf 1237127) (lf 1117024658312331376) (lf 1237127) (lf 1237127)) (node (lf 3288719403) (lf 131948912001076) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151126) (lf 138001460477960) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326211) (lf 7010429357724455305228) (lf 3326211) (lf 3326211))) (node (node (lf 1450129) (lf 1144050653250650136) (lf 1450129) (lf 1450129)) (node (lf 4228341803) (lf 131953610063926) (lf 4228341803) (lf 4228341803)) (node (lf 69825364451407) (lf 1130512368456482842) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244351) (lf 693636812295585814) (lf 3244351) (lf 3244351))) (node (node (lf 981870491076804746) (lf 981879282806915112) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 11953868503918561476612) (lf 112163071557696) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 66527500754985) (lf 138001460625470) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162479) (lf 855774096133701668) (lf 3162479) (lf 3162479))) (node (node (lf 94569074278532) (lf 819749693805723692) (lf 94569074278532) (lf 94569074278532)) (node (lf 1062970472097464460) (lf 136354877866086) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023635) (lf 84668703784968) (lf 2023635) (lf 2023635)) (node (lf 119856096297012) (lf 1071961177267748926) (lf 119856096297012) (lf 119856096297012)))) (node (node (node (lf 1400971) (lf 125351036780568) (lf 1400971) (lf 1400971)) (node (lf 91880723694654925561987088) (lf 16643981364) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332287348761) (lf 1130500272888872972) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326221) (lf 6051225687487578062860) (lf 3326221) (lf 3326221))) (node (node (lf 29139004497941) (lf 918820090991247388) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564735) (lf 1144019866924613690) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 137999715991588) (lf 7181475939) (lf 7181475939)) (node (lf 3244363) (lf 792716004097916950) (lf 3244363) (lf 3244363))) (node (node (lf 1302559) (lf 1026920777309929512) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 8855473088855513284672) (lf 1630279) (lf 1630279)) (node (lf 1080994217999302828) (lf 16845094992) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3424633) (lf 792724800862027814) (lf 3424633) (lf 3424633))) (node (node (lf 126455045701766) (lf 7822239236948668891180) (lf 126455045701766) (lf 126455045701766)) (node (lf 16040714439) (lf 8412724220483030745172) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 891803990382395400) (lf 8121147447) (lf 8121147447)) (node (lf 1138746) (lf 7969903275824812474438) (lf 1138746) (lf 1138746))))) (node (node (node (node (lf 1597573) (lf 16107266160) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 131952938975276) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698569875) (lf 1035947768177016922) (lf 14698569875) (lf 14698569875)) (node (lf 206716307046488) (lf 118759604551688) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 7527046286980976582794) (lf 1144019866924613656) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1387137825643986964) (lf 1080990361923141684) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232909840411) (lf 1130512368053829652) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326235) (lf 7969669061156398088212) (lf 3326235) (lf 3326235))) (node (node (lf 10256777044239291965458) (lf 119857237147676) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1144019871287656606) (lf 116555346772026) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1099008066820014244) (lf 138000118644778) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3391835) (lf 7305658335394219212826) (lf 3391835) (lf 3391835))) (node (node (lf 105563720745104) (lf 14630469672) (lf 105563720745104) (lf 105563720745104)) (node (lf 99739700883462732043010058) (lf 136353669906516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 139654017630414) (lf 738671705165299720) (lf 139654017630414) (lf 139654017630414)) (node (lf 100059182333963) (lf 91266445082662) (lf 100059182333963) (lf 100059182333963)))) (node (node (node (lf 4630585349) (lf 1117015862219309152) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 1035927976698888244) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834406036) (lf 1144050653250650218) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1720444884563640382) (lf 6979977224) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1695879) (lf 981902372551442456) (lf 1695879) (lf 1695879)) (node (lf 135801968320663) (lf 8043645207327418089526) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101304989) (lf 137998776270870) (lf 15101304989) (lf 15101304989)) (node (lf 3211569) (lf 972878684514615316) (lf 3211569) (lf 3211569))) (node (node (lf 50031738724379) (lf 8043744272225569259548) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161584323) (lf 1080987063388209210) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 16443179088) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424613) (lf 7010528450110397169700) (lf 3424613) (lf 3424613))) (node (node (lf 12013887651) (lf 1117012562409111592) (lf 12013887651) (lf 12013887651)) (node (lf 1495239061920104460) (lf 126458870415456) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974899) (lf 882787994900283400) (lf 974899) (lf 974899)) (node (lf 94567328596012) (lf 93465468338218) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 22541666230281) (lf 819740897712504856) (lf 22541666230281) (lf 22541666230281)) (node (lf 3154468903) (lf 105560230330420) (lf 3154468903) (lf 3154468903)) (node (lf 119311441649815) (lf 16844980232) (lf 119311441649815) (lf 119311441649815)) (node (lf 3514795) (lf 666609716033650700) (lf 3514795) (lf 3514795))) (node (node (lf 1812127763) (lf 918820090991149084) (lf 1812127763) (lf 1812127763)) (node (lf 34638576115755) (lf 9371864823832450269238) (lf 34638576115755) (lf 34638576115755)) (node (lf 105784551419033653416149022) (lf 137999044902938) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3547567) (lf 7969732112650693017622) (lf 3547567) (lf 3547567))) (node (node (lf 1946378261) (lf 105557411659816) (lf 1946378261) (lf 1946378261)) (node (lf 125907840311491) (lf 123158187999296) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642281) (lf 1130512371275055172) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408241) (lf 8781623046772594769956) (lf 3408241) (lf 3408241))) (node (node (lf 1026915284114751620) (lf 918828887084269612) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465227) (lf 17046683754) (lf 5436465227) (lf 5436465227)) (node (lf 2056371) (lf 101166075904008) (lf 2056371) (lf 2056371)) (node (lf 9329000500) (lf 108864000032838) (lf 9329000500) (lf 9329000500)))) (node (node (node (lf 42333143965709) (lf 1026915279751708696) (lf 42333143965709) (lf 42333143965709)) (node (lf 91882494649641645356941328) (lf 1144026463994478644) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 66526426865689) (lf 1130511268005314572) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260687) (lf 828753600296828940) (lf 3260687) (lf 3260687))) (node (node (lf 83417800140907063963435012) (lf 1035913683047710748) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638576148527) (lf 14630469690) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369789603) (lf 134702523793446) (lf 15369789603) (lf 15369789603)) (node (lf 3391821) (lf 7969849206241004863510) (lf 3391821) (lf 3391821))) (node (node (lf 4228112407) (lf 112155286781992) (lf 4228112407) (lf 4228112407)) (node (lf 1468229559387799623) (lf 116561923440716) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 69826572574823) (lf 16845176926) (lf 69826572574823) (lf 69826572574823)) (node (lf 3187075) (lf 909828290939273254) (lf 3187075) (lf 3187075))) (node (node (lf 26940786663461) (lf 954857684640153644) (lf 26940786663461) (lf 26940786663461)) (node (lf 12396716465226540220432) (lf 8412697199984778100822) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7986798647) (lf 91266444738568) (lf 7986798647) (lf 7986798647)) (node (lf 126452897726522) (lf 8781623065464292442182) (lf 126452897726522) (lf 126452897726522)))))) (node (node (node (node (node (lf 548869) (lf 136348770959418) (lf 1071967769371410506) (lf 548869)) (node (lf 57727112241161) (lf 94565114003500) (lf 57727112241161) (lf 57727112241161)) (node (lf 6107603027) (lf 1008923971389489238) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 891806189405683720) (lf 16712130743) (lf 16712130743))) (node (node (lf 81000834017446539126980612) (lf 7113965592) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105564995944592) (lf 1080980466318344244) (lf 105564995944592) (lf 105564995944592)) (node (lf 136903762043093) (lf 137998105378828) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211543) (lf 7969786150348663422988) (lf 3211543) (lf 3211543))) (node (node (lf 116558702747794) (lf 100066027552796) (lf 116558702747794) (lf 116558702747794)) (node (lf 96111964126363120197550110) (lf 16107044922) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 57731139018789) (lf 137999850012710) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342673) (lf 7969885235038023893014) (lf 3342673) (lf 3342673))) (node (node (lf 1564831) (lf 126450682773544) (lf 1564831) (lf 1564831)) (node (lf 127008023109831) (lf 13691076684) (lf 127008023109831) (lf 127008023109831)) (node (lf 110621361578709332567638062) (lf 693631310173929480) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3408255) (lf 1071957877524906022) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1204363) (lf 981902375839809622) (lf 1204363) (lf 1204363)) (node (lf 94569476931722) (lf 9371909854331165917228) (lf 94569476931722) (lf 94569476931722)) (node (lf 1531272257522515988) (lf 9372026973210245202010) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2089211) (lf 972881979022753800) (lf 2089211) (lf 2089211))) (node (node (lf 385055) (lf 15033171992) (lf 385055) (lf 385055)) (node (lf 105015777091763) (lf 918834384642457654) (lf 105015777091763) (lf 105015777091763)) (node (lf 1126020867820241098) (lf 1130488178931875862) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3211559) (lf 738671709728833556) (lf 3211559) (lf 3211559))) (node (node (lf 963870385950048390) (lf 139648446742556) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953575609) (lf 1080981565829988410) (lf 12953575609) (lf 12953575609)) (node (lf 57731273252903) (lf 1130514568956166192) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211615) (lf 882790196339834906) (lf 3211615) (lf 3211615))) (node (node (lf 1335331) (lf 16107044904) (lf 1335331) (lf 1335331)) (node (lf 120410416439491) (lf 14362165334) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129454063665) (lf 909808493555515400) (lf 62129454063665) (lf 62129454063665)) (node (lf 112155286634507) (lf 1071947978162110502) (lf 112155286634507) (lf 112155286634507)))) (node (node (node (lf 4630814725) (lf 1080990363735162982) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577741) (lf 112155286782004) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232775721031) (lf 137999044263944) (lf 52232775721031) (lf 52232775721031)) (node (lf 140204511707326) (lf 5534689831825006821388) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 3288473613) (lf 1144034160575987736) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651826838) (lf 116560447045686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701915) (lf 1130494776270176282) (lf 69825498701915) (lf 69825498701915)) (node (lf 3473717) (lf 891794097059708948) (lf 3473717) (lf 3473717))) (node (node (lf 85232590831888008332066826) (lf 9372026939125384740892) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161633475) (lf 126450951569466) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720617126) (lf 16443179112) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424615) (lf 7305703376888051138596) (lf 3424615) (lf 3424615))) (node (node (lf 55528357437477) (lf 1080990361923141672) (lf 55528357437477) (lf 55528357437477)) (node (lf 121509793849485) (lf 126459138850916) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023669) (lf 738675003700232200) (lf 2023669) (lf 2023669)) (node (lf 1116987274916986924) (lf 909823888060923952) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 1138699) (lf 1116978477548142616) (lf 1138699) (lf 1138699)) (node (lf 7449600047) (lf 14362001460) (lf 7449600047) (lf 7449600047)) (node (lf 1108004270018969750) (lf 1103463281961631756) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3293449) (lf 6051207673089068548108) (lf 3293449) (lf 3293449))) (node (node (lf 10403111059) (lf 7527046286976412385308) (lf 10403111059) (lf 10403111059)) (node (lf 483357) (lf 9371981917422762115126) (lf 483357) (lf 483357)) (node (lf 1585320401457315920) (lf 134702523777060) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211591) (lf 7305658333195195957270) (lf 3211591) (lf 3211591))) (node (node (lf 86322065875085) (lf 131948911951912) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182341) (lf 136352327729216) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630361895557480490) (lf 138001997496390) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3391859) (lf 7305676356389798494246) (lf 3391859) (lf 3391859))) (node (node (lf 56628540203047) (lf 1035922479140732972) (lf 56628540203047) (lf 56628540203047)) (node (lf 6375989323) (lf 8043744298613848326220) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 90166262005768) (lf 2040053) (lf 2040053)) (node (lf 864791188308672523) (lf 118759604600920) (lf 864791188308672523) (lf 864791188308672523))))) (node (node (node (node (lf 286739) (lf 1035933476740448320) (lf 1071975465952723032) (lf 286739)) (node (lf 57727649128457) (lf 116559775957036) (lf 57727649128457) (lf 57727649128457)) (node (lf 14698586323) (lf 1144031961552863318) (lf 14698586323) (lf 14698586323)) (node (lf 16577781975) (lf 101166881308680) (lf 16577781975) (lf 16577781975))) (node (node (lf 112711552868493) (lf 475160) (lf 112711552868493) (lf 112711552868493)) (node (lf 131954281685136) (lf 1035945568885194804) (lf 131954281685136) (lf 131954281685136)) (node (lf 123159866687700) (lf 1130493676355878932) (lf 123159866687700) (lf 123159866687700)) (node (lf 3326231) (lf 101164465651724) (lf 3326231) (lf 3326231))) (node (node (lf 1237015) (lf 954848888547131420) (lf 1237015) (lf 1237015)) (node (lf 106115691372703) (lf 1026932871938015290) (lf 106115691372703) (lf 106115691372703)) (node (lf 1603338648727093284) (lf 134702523826218) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3473749) (lf 972859989193064470) (lf 3473749) (lf 3473749))) (node (node (lf 12953313437) (lf 139646432919592) (lf 12953313437) (lf 12953313437)) (node (lf 1035945575865442438) (lf 117661971955796) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 132507192058063) (lf 792710503452475400) (lf 132507192058063) (lf 132507192058063)) (node (lf 3539327) (lf 891803991053746214) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1597587) (lf 1144031961552699403) (lf 1597587) (lf 1597587)) (node (lf 3288703019) (lf 100059450884148) (lf 3288703019) (lf 3288703019)) (node (lf 119311307530389) (lf 9150621013826612281444) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007277) (lf 909834881834975240) (lf 2007277) (lf 2007277))) (node (node (lf 1187979) (lf 17046683672) (lf 1187979) (lf 1187979)) (node (lf 105015777091735) (lf 1008906378532044854) (lf 105015777091735) (lf 105015777091735)) (node (lf 1126020317460381850) (lf 1130500273559961622) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326247) (lf 747678908312502292) (lf 3326247) (lf 3326247))) (node (node (lf 48929945346069) (lf 7896161312436369653788) (lf 48929945346069) (lf 48929945346069)) (node (lf 1597507) (lf 1035947767908483130) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 1130534360165761072) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342687) (lf 828753601907441700) (lf 3342687) (lf 3342687))) (node (node (lf 11208532131) (lf 112157300195368) (lf 11208532131) (lf 11208532131)) (node (lf 981896882577490058) (lf 123159932829786) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132507192107185) (lf 693636807732150280) (lf 132507192107185) (lf 132507192107185)) (node (lf 126450682626059) (lf 792726999885283370) (lf 126450682626059) (lf 126450682626059)))) (node (node (node (lf 11074183301) (lf 131950724382826) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693907596) (lf 123151745237044) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 65427317907527) (lf 138000520839176) (lf 65427317907527) (lf 65427317907527)) (node (lf 3227907) (lf 6272559594774731063308) (lf 3227907) (lf 3227907))) (node (node (lf 5436219409) (lf 136347495776280) (lf 5436219409) (lf 5436219409)) (node (lf 16644513974) (lf 125356540198966) (lf 16644513974) (lf 16644513974)) (node (lf 69825498701903) (lf 138001058578458) (lf 69825498701903) (lf 69825498701903)) (node (lf 3424567) (lf 972858889681436692) (lf 3424567) (lf 3424567))) (node (node (lf 120407060603027) (lf 864785690750451752) (lf 120407060603027) (lf 120407060603027)) (node (lf 55530505150531) (lf 131948912394298) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731273498665) (lf 1130511271360757822) (lf 57731273498665) (lf 57731273498665)) (node (lf 3441003) (lf 972878685588357156) (lf 3441003) (lf 3441003))) (node (node (lf 88255274378863047984037892) (lf 139646433312808) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1062970472097464516) (lf 139653278580836) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2007219) (lf 891797393312530440) (lf 2007219) (lf 2007219)) (node (lf 1105972) (lf 972881985465417790) (lf 1105972) (lf 1105972)))) (node (node (node (lf 614411) (lf 3892641816) (lf 614411) (lf 614411)) (node (lf 35737416605737) (lf 15435874356) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426882133) (lf 1130493675819008012) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244301) (lf 7231799293808627335180) (lf 3244301) (lf 3244301))) (node (node (lf 7748434236364146507923) (lf 85765799706652) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 434221) (lf 963875879145439290) (lf 434221) (lf 434221)) (node (lf 15101296856) (lf 1130514568150859812) (lf 15101296856) (lf 15101296856)) (node (lf 3342663) (lf 7969759134248457289750) (lf 3342663) (lf 3342663))) (node (node (lf 14832345229) (lf 864791188308672552) (lf 14832345229) (lf 14832345229)) (node (lf 1026937276495052932) (lf 981890278997311552) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676941) (lf 138002266046538) (lf 15906676941) (lf 15906676941)) (node (lf 3252619) (lf 7010555472807673069606) (lf 3252619) (lf 3252619))) (node (node (lf 10847144912193109418018) (lf 1144008871808237612) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7449862223) (lf 9371927886321861476428) (lf 7449862223) (lf 7449862223)) (node (lf 8523817079) (lf 792724797103849480) (lf 8523817079) (lf 8523817079)) (node (lf 1116992772475125814) (lf 882809987549134910) (lf 1116992772475125814) (lf 1116992772475125814))))) (node (node (node (node (lf 1138821) (lf 14228217940) (lf 1138821) (lf 1138821)) (node (lf 58827831894059) (lf 125355869110316) (lf 58827831894059) (lf 58827831894059)) (node (lf 14430134467) (lf 1008926170412744794) (lf 14430134467) (lf 14430134467)) (node (lf 1693419988264484952) (lf 972874282441244680) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 6346382602072256233604) (lf 139646432919576) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282388627) (lf 1144034160575987764) (lf 12282388627) (lf 12282388627)) (node (lf 136354476007636) (lf 134702523645972) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244315) (lf 6124994653782087483412) (lf 3244315) (lf 3244315))) (node (node (lf 10256632915856673923090) (lf 9150449837458353291292) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 105565935550622) (lf 963886874261880890) (lf 105565935550622) (lf 105565935550622)) (node (lf 1099008066820260004) (lf 1130514568553513002) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3277145) (lf 6493992588950267789338) (lf 3277145) (lf 3277145))) (node (node (lf 15100780689) (lf 105560230330408) (lf 15100780689) (lf 15100780689)) (node (lf 58829979623499) (lf 126458065109076) (lf 58829979623499) (lf 58829979623499)) (node (lf 131957436235982) (lf 909804095508938760) (lf 131957436235982) (lf 131957436235982)) (node (lf 1116978478823964700) (lf 7969903258232626429990) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 872488965) (lf 1117012563684425818) (lf 872488965) (lf 872488965)) (node (lf 97318390292645) (lf 981884780365135924) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307415701) (lf 9372026979807314968678) (lf 119311307415701) (lf 119311307415701)) (node (lf 2089087) (lf 1071965570347876360) (lf 2089087) (lf 2089087))) (node (node (lf 1302667) (lf 1080980466318344216) (lf 1302667) (lf 1302667)) (node (lf 100617327796375) (lf 1144014369366425654) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853149) (lf 1130511268676403222) (lf 14832853149) (lf 14832853149)) (node (lf 3260715) (lf 7969786154746709934100) (lf 3260715) (lf 3260715))) (node (node (lf 1269787) (lf 954848890023739420) (lf 1269787) (lf 1269787)) (node (lf 5570617411) (lf 1026943867054456890) (lf 5570617411) (lf 5570617411)) (node (lf 135805726941383) (lf 134703463465030) (lf 135805726941383) (lf 135805726941383)) (node (lf 3514795) (lf 747687705076613156) (lf 3514795) (lf 3514795))) (node (node (lf 11476983971) (lf 1035947767908483112) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921869) (lf 131956025983066) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175169712) (lf 792716001010696200) (lf 16175169712) (lf 16175169712)) (node (lf 136348770959400) (lf 7969849217236121141290) (lf 136348770959400) (lf 136348770959400)))) (node (node (node (lf 1368199) (lf 1144046256076603504) (lf 1368199) (lf 1368199)) (node (lf 3288719399) (lf 139646432919604) (lf 3288719399) (lf 3288719399)) (node (lf 119311441748167) (lf 138001863180296) (lf 119311441748167) (lf 119311441748167)) (node (lf 3350935) (lf 7231790286609372577804) (lf 3350935) (lf 3350935))) (node (node (lf 1204243) (lf 774704900767809564) (lf 1204243) (lf 1204243)) (node (lf 4228341787) (lf 136351656640566) (lf 4228341787) (lf 4228341787)) (node (lf 69825364451359) (lf 1130514567479771162) (lf 69825364451359) (lf 69825364451359)) (node (lf 3277119) (lf 6125057705276382412822) (lf 3277119) (lf 3277119))) (node (node (lf 981871590588432522) (lf 1144008871808172072) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11953940561512599404548) (lf 116561118134336) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66528037642341) (lf 138001460740158) (lf 66528037642341) (lf 66528037642341)) (node (lf 3285391) (lf 7969885242734605287460) (lf 3285391) (lf 3285391))) (node (node (lf 125355869642914) (lf 94561892728876) (lf 125355869642914) (lf 125355869642914)) (node (lf 8707854107422429315212) (lf 139653412798566) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023603) (lf 747687700647411720) (lf 2023603) (lf 2023603)) (node (lf 123154631229492) (lf 909834889216999492) (lf 123154631229492) (lf 123154631229492)))) (node (node (node (lf 1663115) (lf 94561490010136) (lf 1663115) (lf 1663115)) (node (lf 91882494582086001678942224) (lf 17046683700) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526426882073) (lf 134702523580428) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162383) (lf 6493992581253686394892) (lf 3162383) (lf 3162383))) (node (node (lf 46731190542357) (lf 954848888547082268) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738356244535) (lf 13690830906) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181492323) (lf 1130534359360454692) (lf 7181492323) (lf 7181492323)) (node (lf 3260747) (lf 909828289865531414) (lf 3260747) (lf 3260747))) (node (node (lf 2080595991) (lf 1144014369366392872) (lf 2080595991) (lf 2080595991)) (node (lf 56630687883331) (lf 1080969471202246720) (lf 56630687883331) (lf 56630687883331)) (node (lf 1957999) (lf 16845176912) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 855785095410728998) (lf 3449251) (lf 3449251))) (node (node (lf 1035927981061849222) (lf 8412535047308448284716) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130855776895174) (lf 8855446078252865290324) (lf 130855776895174) (lf 130855776895174)) (node (lf 8523800679) (lf 909818389160312840) (lf 8523800679) (lf 8523800679)) (node (lf 112159514787898) (lf 909835983359918150) (lf 112159514787898) (lf 112159514787898))))) (node (node (node (node (lf 1138823) (lf 16644137080) (lf 1138823) (lf 1138823)) (node (lf 90068884532267570048622602) (lf 136350985551916) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8043744303020015894674) (lf 8855473103149164445786) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905708437720) (lf 12348882952) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 7527046286980775231620) (lf 13690830872) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1499191) (lf 1117019159478976564) (lf 1499191) (lf 1499191)) (node (lf 1558297154224275530) (lf 1130514567077117972) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178789) (lf 6125057704176870785044) (lf 3178789) (lf 3178789))) (node (node (lf 118209782145171) (lf 123155772080156) (lf 118209782145171) (lf 118209782145171)) (node (lf 139650796011678) (lf 1080980466318344250) (lf 139650796011678) (lf 139650796011678)) (node (lf 1892455) (lf 1130534359763107882) (lf 1892455) (lf 1892455)) (node (lf 3440987) (lf 7969759136447480545306) (lf 3440987) (lf 3440987))) (node (node (lf 123155906789520) (lf 15033172008) (lf 123155906789520) (lf 123155906789520)) (node (lf 99740291179273090748661770) (lf 139652204838996) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974385) (lf 747678904554258440) (lf 1974385) (lf 1974385)) (node (lf 100064886702120) (lf 972868785286086694) (lf 100064886702120) (lf 100064886702120)))) (node (node (node (lf 1409392645) (lf 125353654567012) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125925) (lf 100062672109620) (lf 130303739125925) (lf 130303739125925)) (node (lf 9002984002601856041108) (lf 9372063014101892137072) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1720444884563509310) (lf 118753564753928) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1695903) (lf 1008923970718318616) (lf 1695903) (lf 1695903)) (node (lf 7010591510958326464662) (lf 8265006136212335362102) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832804045) (lf 137998776385558) (lf 14832804045) (lf 14832804045)) (node (lf 3244337) (lf 7969849205141493235732) (lf 3244337) (lf 3244337))) (node (node (lf 50029859659795) (lf 1035913683316555804) (lf 50029859659795) (lf 50029859659795)) (node (lf 15235326147) (lf 1144037459110920250) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720846534) (lf 16845832272) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3457381) (lf 7969759141945038684196) (lf 3457381) (lf 3457381))) (node (node (lf 15235113123) (lf 1144034160575987752) (lf 15235113123) (lf 15235113123)) (node (lf 1495237412451287052) (lf 15033253984) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 811091) (lf 909809593067159560) (lf 811091) (lf 811091)) (node (lf 864785695783780396) (lf 101166881767472) (lf 864785695783780396) (lf 864785695783780396)))) (node (node (node (lf 9740061028098951421956) (lf 10469212184) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 4228243499) (lf 1080969471201902644) (lf 4228243499) (lf 4228243499)) (node (lf 1108004270019068102) (lf 138003205521416) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3178761) (lf 7969660049559096819724) (lf 3178761) (lf 3178761))) (node (node (lf 10134659219) (lf 954848888546983964) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 8855392018564662329398) (lf 34638576050203) (lf 34638576050203)) (node (lf 105785658228184424395685918) (lf 1130534358689366042) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178821) (lf 738672809240461334) (lf 3178821) (lf 3178821))) (node (node (lf 1946329101) (lf 426024) (lf 1946329101) (lf 1946329101)) (node (lf 125908377182403) (lf 125357211287616) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076604459) (lf 1103500669115629636) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441009) (lf 90166933569572) (lf 3441009) (lf 3441009))) (node (node (lf 125355869642884) (lf 954857684640104492) (lf 125355869642884) (lf 125355869642884)) (node (lf 5436465223) (lf 136355548954736) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 855774093314916360) (lf 1859795) (lf 1859795)) (node (lf 131950724382772) (lf 1071965575314260038) (lf 131950724382772) (lf 131950724382772)))) (node (node (node (lf 42333143932933) (lf 100059182432280) (lf 42333143932933) (lf 42333143932933)) (node (lf 106114751766673) (lf 1008922871206674484) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769369) (lf 1130512367516958732) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293455) (lf 7305658327697637818380) (lf 3293455) (lf 3293455))) (node (node (lf 117108525670547) (lf 85769020932124) (lf 117108525670547) (lf 117108525670547)) (node (lf 69823216705591) (lf 15033172026) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007363) (lf 138001058676774) (lf 15504007363) (lf 15504007363)) (node (lf 3490125) (lf 855766398881218582) (lf 3490125) (lf 3490125))) (node (node (lf 6375596055) (lf 116553870164008) (lf 6375596055) (lf 6375596055)) (node (lf 12027736550504854511682) (lf 117661435084876) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129856897071) (lf 138004682096734) (lf 62129856897071) (lf 62129856897071)) (node (lf 3219847) (lf 101166210482214) (lf 3219847) (lf 3219847))) (node (node (lf 22542605918217) (lf 981879282807029804) (lf 22542605918217) (lf 22542605918217)) (node (lf 101553901350691461298487312) (lf 8486484176279750525014) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7986667575) (lf 1071947978161569800) (lf 7986667575) (lf 7986667575)) (node (lf 126450682773515) (lf 108858631241798) (lf 126450682773515) (lf 126450682773515)))))))
set_option maxRecDepth 524288 in
private def p33617 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5640a35153845a31ba8a8c03900bd453e31385dd0ba2061c85d82c5063d4536682852b1ac9452e3bf866ca293425c13b5147853e42728a2c629198e335c295905519a9450e3c18738a15b17148568738a283012c04b513f8d4e44f63bf86b2a2334464354513b8af6308289ccd0518b64484065904ea26f19dc3be866aa26b013404d4b478c4e2d342bd8b46928318a460f8b49027a2502886c3e907da359232bc6ef015a195c34046538d4a1ab432586530cbe1bb488651338ca244c633d80aca25f441c12d86292212332468a8d19189a0fb42d28c1f16920504896c0ad0cee19ec32586510cbe1ba4886d10d00c544ae056837b0cf644a63b786e8a24b06340ef862706360c7c190829f04f61aec32586770d4a02b40f69124a24f08f411251258282331a891c1a7045144860d681eaa23f0cd4228837ea23b00b4114511783d242740d382291a19445631483e907da43e669390551a4943de2af8335093a0e8a0efc07303bd43d60368231018e442a63cd0551ad109e687b90d7215642ec13c8d10945b1a2408b4a2b81ae037485c8cc884f343e486190f72176435c313818706360c7c15c827918f128a602f8003022d1f0e88a80ac84f332cc118826100da015c87a8177018e08c4190826100da1f0c51480c107b609e2514c62b0c52189c0cd85b31a7e16946a28a2d1452131c51547c380ee1f0c2af8d3aa1eb0c84667907f21820064016815903aa33a4063804121ea43f604182750cda1af63bf86bca1f342ec69050f780ae43dc0d790f9030e43f25bdd11701592dde3b7868896eb189c5bd8b770b062dd288dc68922331dbc33d51178cfa444e8218116a207445c62950fd81a243dc03890ef00ae430c313831b063e030419082b921c2440c1159109222643f46905117841e352287ec25b07b6445c0658279815a19dc32586bb21fa09e288bc3db04b6441c62e80ad0b4a445633f82790d83194c3605113996605dc6675111a21e336c0bf8ca6a21f05dc0bd8cbea21b001c1bd510b84b64262884c06b00da3322883c0cf01963172881c1af0096075287bc07121de015c8618627030e0c6c18f8321055a0ae406880c121c243dc8818d1119663484667826102ee01ac1ed9099019e34fa881cd21220633a2882c07102d64242881c22d1a211a163be8684a20302b484ad0950cbd43fe228811ca1fb169469f50fb80ae43e615681f28d331d5c34c50f78c4e0c7c1568ce921eb34841048c52930f189c10a898f0b06261a879c187063d43c61169098a1df06dc11450ed8a3e0dfa875c627064a43a61568318a1cf0a7c19090dea1cb095c31380ad213219ec190865106321aa414f81e8a16342c435250e382ee045a870c1632181437e13a904d03d143763be86a4a1b7431486b50d98efe1a5286bc62b21ab093c12990d180ea4342869c25321a306c411450cd876618a482a83c51ad6358c6bc8331219a35fa867c77d0dc943361ef817b015a19dc33d864b0ca21c0437483fb098a0de2865c69521931dfc33c50c78cf202b2862c1870c4e0ca418d50c3a1763532860c62900e6054a85fc627063d422e2ee85d100aa015c162908aa17b02cc14350bb8c4e061c193831aa173062c83f50b781be048a85ac68b0eae1aaa859c11700be1a14858c77d0cbd1a0e3bf8682a15f0ab418f50ad8f0a1d92855c075044942a632986aca14f415423450a58f0e1d363c0874ca127424c6bc50a3855e048a84dc6ad015a194c33f41df8c52426a0ebc1d70036077a850c0732135427e053909d835a07a284dc0e702ad426613a9097815a1aec84ac77d0ced424e31480cf04ea1aec3258677015a0f741ef908ca123012404b508f8c520fac1f3908d9ad641546b9508b8c4e02ec18f5089a10633da843c62701660c7a842c057210706bc0f947618f1616ac32dc65b0ec140662f7863d2032185a840c01d0062075283fc62920fb01cc0ab501d8bde407283dc5db0ba2118c1c650798c4e167405f831aa0ef163432141bb8bd6121c31141b9837206ec2f2465d884e1c4430d865d0ef541d63b986c58f021b12839c6070bce0b2c311461f8bce187a838c5ef0c3541be0da8032a0db17ec31f46cd8f0a1b32398c70b0f021cc2835c407084d41a608a82a48ed31da42e2470d8eee1c3238dc7850e35419e38d87850ee1419606a82868cb3196436782a48e2b1e1438a5063850a0302830c02d005e140a22ac11508a9417e27387338eea1ddc399505d8bd21454319843aa0b710142125059803200bc1b5505781c6040a819c3412065415603b83f106820ec2829c0df02054146081802d03b5413e13b904d8d4a1df435d504b8c4e18d2824c0b5017e067a823c0590716183c1c450458dd6410e3ab868aa08302e405e8032836b06cc0da85e488c3183c230805907e20e2a81fc05907e20e2281ec5d30bbe118a392c77d0e49069625d83d88343069405981a08c4b179c312503b8bce180431150398c4e2d4281bc0d506560a3a81ac6e50efa1c02819c07707e20ea2818c5d108c62c92233c4670baa1182817cc5b093a3182816c05906720e2a815c4c30c69088e0db8222a053186428590278ee61cee3c0873aa04b176c2e68573204712ec31a5021872e129280fc53b2029407630c901b8c7a40663b887838f0a1e0a80bc411082600ca80ac1b703f5404e2628409093d) (ReplayFast.packedGroup 6 0x1b5436c876f0e5a1aa433f81ef015a147c1f7859d211d46fe8df8cdea34706c48d151bf85be347a8dec3b11a4d46c60bc806b23611b8e3b786e2a377076c8dcc1b1049d46de36d86eea36b01c411c8224a36705ac82951b1860e051436c872d0d3546be171890ca35b44dc05651ab809608f48d4c1b103a9432e16f80ad219605128d3cd0d05be348a874c62721d1469603a90eea34701d411b8226a34306bc87d4b4385c62d0a8cfc0df00aa0634091519b818a466a64cc12d1931466e0418061233345a433750bf81ba045a84ac2df0435323e53b82e3161532362628c28912b035444a4c0f8c4e2b060c5831a912b060c83f8021005a077c03985dd0ba2431444a82c894a7101c21248ff80da086a2c5c2e91489054e18c805b02a6162c52988fe93d30b845b148ff83be01cc2ee85d10c56060c83f90e10042436c16182c921de093c06a832b112b0a3c06081f50b1e18ac2d8458b82a6016c039818320fe4384016858a82a7016c0ef889513d232a403986290306054c0b08c8f025a23fa4f4c05b063227a40ea8a5383be17742e8802d035e42e416449e980e618a400c818302ad226e1718b50912b259444a81c505ca294a44ac05b00e607040c190e120fe00b42c589e8910f0b8c503458b8c5608a4128405b988e016c6658965041e337202dcc4700b62ba402d83190bba17442c5832b0585162e2c5896480b7259402d858b91360c641588cce80b72594862889500b601746688887191a2b0406a828f050e167c115858b03460674271815902d6336466d8c6d07c21004034808316db1c1c592c6db0ce9162e653817d0ba2189c2ed80b721de336c664910904be162c66a846908a22db459282f9181d162e02b8319053e18a482a8cd707ce02b433c867b0cfe1dfc3b7872d0d661bcc3448759043a069c009800f03ea0e8c08e851f0a76134c2c58cde912b33443138894a0731ae4339c72d0ce52a860668cd8950b00dc01d8c6d14bb331449bc0d304860a1a468c07101a6090c8a048b5a18a332a443cccf188e234445a83190c4e294c5508a5d110e0be40968cd1055e329a468cccf188e0c644b28937025a329c158889b998e081c66e489591a2225417c889a916b22d4623493785c6225245ac319199e259445a88ff912a0b8c44348b5825a329c158832b198e080c665486590ca221c54280f711fd219643280f501f224da432c8b501f62192818ccbf0c72330a51fc0ad212a018218ccb05147e2c1418c862705fe466232ec40708fa1972368c20919890c663688319232634cc0878629166240e42ed8d5709a6131c59290311676122416743198c4e0c648888327199d2a56313832506311b463688a3f85c628fa3c7c5ef0c311b46170878f0da22a546994a99830e431485c90e1005a006486b81d4952b42fc0c58cce8da30c9c3688cd1152a0cac6914a9580e618a431582690306055c870802d00320754114824e8da30b84368878f85c6297238ec7810e391b46171919b0bf60a4c4b286d105461e3c102820119d233ac1928ce48f1f33748ce8d588da318a454a85fb0da21b743c7863f05ce131c47f8199153146763139110a337189c8ccc2e31541465e27487330c351dd63bb8774a32b19fc056519399a2077c65a4cb3996646460ef8cce8e171e04385496593120b8c4b251238452344a5a7c5a5169d2de684e81e922463322560ccc719a217742e88ca705920a845608ab295d30c946674ac18c4e2b0417b82ff16f12b063138ae905f22b028c7c59f0b2946362fc84cb0c7d46068ab8d52a24b01cc112511183160c7a881c1a7044d077e0c481dea05f01cc314902ea11701cc3148037007231ec64d902f81c2059c0aa495581a2441226ac4d52301254e664855f19ad135613484d504f242ec4aa44d5a176254c26a895599fe080c62948d7a05e311a26ad0ab030e17442ee8627063e42ec4a982c503be44248c4831b0642422c3148957129a25543cc91030b3a1664060851f0b3e030c0ca912511ae135409e8cdaa2070f6c1f984d72132033c6ba8d6d093a336226bc14109ae336a4a9c627030e0c7c85d908b21560ae44a985950b3a07d42cf83db005a42e488491110c4e0c6c1908d111a7e095406787c292a714ec8818952a31716dc2cc49538c52255431389570ba2176c234895309a635128c4c25504ae33e2515cd1b1a2a28ac87fc17f21fd461e19a8014a2c30fac1f39160a30b0824670518381c242e28c0c94d05c625228bfc2e311c9424605980b72121428e02a818d214545ae31385950b3a167c1ed87c293d3281c17189e8a22709a48b14585a22619f435580ad0b0a07ba358c77d0d61454e17189eea1cb45ac8a98c72930f41546b646518c52345c82a8d148c97096c056867b0ca21aa433b864b0d76189c0d69121213a439428f829f130e0c644e783210afa09ea8bec075044a08a411581a721c945ee0d6852b03dd45e60569177a23242728bac76f0d5145ce6568c93189a45c60968116a2df032c0638c40a2db07f41018c48a2d708d41188ce2a2cb189c8b251698ede198a8b3c62918b6415462c5151840645428b1c62722c645960c682af063d458e13c914ea2c3341482a8d02a2bf02b488d811ca2bb1144684515b819e02b28acc0bf063d455e3148b75a0aa359a5b9c62716e62dd42be8b788d7b1acc35e8276a2ab)) (q (ReplayFast.packedGroup 6 0x32ac0d88ca903fe470c339806b02ea189c2ce851f0fce1b7c131914f19691b7e84d81ea8dab136465f91c3195619cc0c18ca700d605d405f862704ba1b7c661859d0a3e1b540f586ad0e5a19fc05687e7819a32f236fc4d91956097465f91c30306329c31486df197612743e1c55f05b62cc236fc6730306329c0358175017e02dc3149055075a0ec465c83b3005e0074197833b0a5632dc01e837b0dca1b9c374877d0efe1dbc36f864d0cf60d5400a80ad0842036c0628c8b18d605ac08246d5840e3302339c0b7034e06b41148cac89b317742e8810f0f8626b44b982f505420b243f38aa112da136406282a10ce603741508263017e02dc3138aa505be1b540f681e90a3e069c0d4859d045233946718d1f18e618e4468818f15851b560ba86290d5a1aa4396876f0d1a1b5408e830b0996134c55e819315c5136615087e715420374035826302ea19cc48281a903d21ab4354872d0ede19fc34686d5015a047426c830a8ce73514695832b157a19cc551496d8f8626b44b982a1021e17742e882f505921f9c550826301962afc56c8d7f00d6098c5b78d1b05be25b25b7c175017e02dc3148229044a00c411583b121320fa46b74ad984c60a843f380cb157e2a84035818302ea02dc5528ad90c720fbc8e64ad9a12646fc1158224957f02fc313859d0b32147c2cf8ad903d92a861318183016e336c5bc86ad0e5a19fc333818302ea336406683e1015a000403147e78542098c0c18175017e080c0ff8207157e336c6678ccb198a0cac8d18aa10fce47046644abf83fe080c15091cf120b189c55282df19ca264c1958abd158604f4263890503222afa4c9cd11234633a24b9c7c323ea47240c191f519a21f0c08785dd0ba20b248ef89ad12e634cc87a8b6f1ab602fc313859d0c5217642e889930a892dbe0c18cd100d6448c08781750c5209941f78b73217e45040f586ad0e5a19fc37680ad23fe03146a98c7b093a46d45b7855f1a254506314852b1aa2264e82a8d53093a264a5b9c265019602b433b867b0efa1dbc35d86a904f607ac2cf85790a3e2dca87ac18319a201ac8918175016602dc0c7832b217e032c12b91fb1ab60fbc84c822b044a344c87a822d18f6450467551fb84ae02fc313859d0b32147c2cf81eb15b3413413d49ad821e060c56c89ad229e33424d6cad90f86043c4d68207229e35624d6c10f15b2477c3e180bf016e18b431485dd0ba218ac8fa82c912e647ec12b825d217e344c11491b5006231ec1d88d5507aa354c1db849d135947ee89180dd23fa07ac356872d0dda47fc6a9849d23f547fe05f80b70c5241541d88d51065e11441f5837ea3fb02fc313851f0b3a356c2928d58a3f701ac0ba869b23f30bb40a347678f021d9c2e24973a246037403581750c5225cc0f486ad0e5a19fc346811d08a2354482a8d5307ce02b40668d5492e702fc05b862d0c5218ac12b825d1a46344c11491b5006231ec1d88d5507aa354c1db8972a3eb043c8a751dfa29e355a56cc7c3021e17742e882f505922b62339c06b04c602dc16f813d1a3608a411291b5034e08ac64281e9018a00dc04186730d5925de313897705f225b28e7c2071af945860d682df16e308ac10d4ad985422b6257ac2f915492b663138aab954a0be456c47c3821e060c05f80b70c5217742e886270bb6331c8a782c91a0234243e18aef093a341482a83b11a0611a40188451045233e416f8aab05f62ca2577c6290c4e473c17b82fb16691f0e6849161021e453c68085dd0ba20b240c18cc700d605d405f80b70c52189c8ef8d0b0b32167c5778cf904520894018822b0762341424e8abd050233ec06582590f852af63148627157a2dc417f8af095df3424087914f1a02060c66386290ba2189c2ed82df23ea2bd4578849d09a634148538aeea3eb043c8a78d0104be02fc31391df1a1616642cf8d0922c2063c8fa8cfb23ef0cac67f51f58306331c0358175016602dc06587c3045608c41168c71228233828efcd09021e453c68085dd0ba20b240c18cc70c52189c2ed863923be33e416f8ab7166a127444b8d05022a41542348b28a3bf3424087914f1a0218e413391610306331c0358175017e02dc31486270452089401881b104560ec46708d05093a2dc467f832b19f6032c8ef51f3809e040a8f8c1ff0076017a8f7d1690d7d44068808064a24702dc0d381ad224547b668f91a319ed47ae2ce8d2e94bb297466551e9893a34228f3c25f04aa348a8f2c3df1ae9478e05f862707ca0fa46b48d7f23c314ec2ce51df841242628eec037007231c48178c90a3b700f403051618c5245828ecc2671a3d475e05f80b70c5233bc82a83b119da0cbc2288378a1db46948ea8ce283f702fc05d80b70c52354c82a83b11aa200c4197845121da07ea8eac0bb2105422614f80bb2111474e28f81f4a16705d405986390b120c2c2cf8321051d28a6514872d0d5a07a40078005216528a6333868d145147461f7908ea23344640f651cf8c52189c57282f915594736056830b0cfa472e3ab86d6a393081c6ac51c7864208ac14351c5a36a31aa8e1c62907ce0fac65d9055197146061f383e107d6460285fcd23054232ba5bbc0dd02ee01b416f82a1028a42fc34bcb770d2d432600a80ad2192193235cc72d0d71339667290d11a1947060d691c1060e0b7c66e51c18c4e) (ReplayFast.packedGroup 6 0x2b433c877f0de631f487b8d5298fb060c26c91a52212442c0ba81fb060a356c6898261015a02fc05d80b70c52448a0fdd10b060a0dd40c184d9234a44240ba80bb228202b433c867b0cfa1dfc3b787570d2a1acc374872b23f606145b881fb18fa05148fe800f01b6037410d8c8b045647544aa8ca9046631aa63ec18509b246940c180bf016e18a48df82df22aa32b468d8d1708a20ec4197837896e34424314862716e22cd40a580dd20612dc68df82df195a346c31c845109c107ee0ac818309b24694884910b02ea0c148a080ad23f6061433e87570dae19ec3b786e90cf21dfc359869503f602ec09e91fd16e231f484991c7239a08ac10d91d7035632a28e6c0bf016602dc31686290c56025c04e801d009a0ec41e751c78bb617441ba84690c4e473464486d118d5424e8d2914111a2420c8e68c89053e424631c830c98fb176c2e8837508d2189c03c815b239a32943688c8a96e302ec059817509b2060c8d2910903f6442c1829141015a47ec0c291fd238e19ec3b786e90cf21dfc3598375017e02dc31686290c56475484991df16e247848eb822b212231f48ec83d4a3af060c26c91a52212086c10f81ab19ee33cc2af91d6a12702ec26c81fb06ea0c148d291d5016618ac03c82512126064c1435093817613641ba8305234a4754315807904a2060c26c91a52212442c0ba8305228202b433e87570dae19ec3b786e903f602cc05d81a1060e0c8428f830906fa134c84951fd8bb617441ba84690c4e347c65686d11a3547ee885830509b202fc05d80b70c52470c891d123076147e61d983aca3eb04b403051eb87660fea8f2c12d02312dc66568c6b195242440d58b70a3c302fc05980b70c520eb404c8c81093a32128efc4d9234a0c148a0910b03f6060c8848175016602ec028804918e6471c63e51d986760ec28eac5d90ba206bc29f81f4860f07e4143829f06420c1a8e3c0ad0cfa1d5c36b867b0ede1ba433c877f0d660cc41bd851f03ea07e40d3829f0436471c18351cf803607d28e6ccbf1946321406e815b028947162288cbaa38713648d281832383054c8dec95319bd46062af83a2a2ab05d40c28cad1a36114431c849d09c1450612f91d8a24719ec3b786e9065e00c48e9837aa22b0a7c0f9510b860a0fb41ef8d78860b0c14876c3eb23c90c1687680bf0c4e16642cf859d0a3e060c26c91a5221205d405b862922164454182837d06f6114419783350762061465d4305a21205d405f80b70c52189c37486eb0ede1d5c33d868b015a097c6648d19030a0ff465683b301ba11441d6811d1a2e0c1417e849d1669445605f817509b246940c191090c4e167428f90ed21261ba43b7867b015a443612f8d1aa1270dec19a9092a21718a438287070ede1b6c374868106f602b4197833504be43d61d88d16a1db07ec26c818321da33448758ccea1db07ec05f86270b32167c2ce851f030613648d2910902ea02dc314909b030e35540c28cb501ba11441be86e50dce1df43bf87010d2a0ff420083b309c60eb46998d53065612748aa81a0a137061c6ab508fa1d63512594d1690e0907ee0fd8b29030e348a844d04506f92ca60fd80bf0c4e18ac5949115231634ba594c4d9234a07ec686825f0306332c16f910902ea02fc31480ad0cf21dfc34a86b31652349482a8d271a5a34bc2af8221043e003c17981449a5b189c8f04cb784be0b7c008801302960e6c1104b29830613648d2910903f6343412f8175015a19ec3b786e9017e02dc3148d2d16520dec197833523792ca605f86270a3e148c8f54973806207ca368c4510c722ca20fdc0bf0c4e18ac8c581fa8617083c89641fb830613648d2910902ea09e456c830b19a2356c6898d57030a1b4465a80ad01ba19e40fd877f093a1a5416d814a861732dc26c91a504f22b64844830b0da30fa44b9430b89b209e48d28ad9196e42240c1910902ea02b433b867d0efa1d5c35d86d7061618e466d8d1b05be0c1c14f91d5213633ca185c18309b24694884827915b205d4056867d0eae1b5c0c28cb706120c2c65682df194d0c2e0c184d9234a442413c8ad902ea02b433e87570dae32dc185829f061219dc3be86bb0cbe422431586d121da475401d8209049a09d402f90e5025a255464946d1830613648d2910902ea0b7c0a9821523aa1b448855089830613648d2910902ea347c8df8d7f211e02b433b867d0efa1d5c35d86d7060e422484dc209045a09d265bc18309b209e48d28ad9064632da849c0bf016e18a46b79055076235a4197837a92e718a41f7897299d341546b74cb7a34a44240ba8cd11aae06148c08cb5015a037433c877f0d2a07ec24e91f883f705d48c080ad0cf61dbc37486291aa607ec82a829f1aa231e6228915e945b1dbc5164b798c72346a5b9d10d1ad60f946b94b6f8c5616da571c67701592b668f382591a2513660c284d8958702fc313859d0c5217642e885451aea41541ee8d6e957f44246648aa3835a1b7a550c3e71ad926b64d6826504ce34024d6cd0b04c6356a4b9c3ed12db31e46b749058ede1ba41bd46d585ae2cd2339c55f1661136626c818302ea02dc6538cab197e01ac33991c30daa32b41148031036232a40ff8905198609944b686df019603148e28cae92db02fc05d851f0a560e2c65c490589b2060c6538cbf016e02fc36a8cad0452))) (q (q (ReplayFast.packedGroup 6 0xdec28f85950b3e358412a8d2b23c30c946a24d6187ba02b433b86790efa1dfc38086b31ac145e66b783dd019a01ac374876f0cf602b412a91fc827f02ec313831f053e35d4066806b21de08a468481a7036233cc0ff803b00c6197c3be8649002a04fc8bc5187804a0fd46b48335016a02e41ee80cd028601ac31381792062346c12f80ad0cee19e433d877d0efe1dbc38086b30dd20dec28f85950b3e35861fe83b3072e0ed41db821f1ac2321489ac22b226940c687782291a1206c4131903119e543d606580c518e908be117821a89b3136405650bb815a19dc3be8c818e020ff258ac2030dbd009605d862d0c52189c31580250b322c5403b83ad19020ec258ac627004a166458a849d1aa643145b74025962a009424e817b00d602ec31383db07ea0fcc6b28d5323c635b418f91d7019a0a7c06e845122be095485d4025893a05ec03580bb0c52189c31590f50b32461c03b91fb0762344c012831b20c616da8c3c0bb0c4e354c6b68d17063603341f0807521de089468282811a4e080c8be50f580d602e41ed83f31aa635b468b80cd21de08a468281b119de07fc8be90bba18a349a58ac0bb0c5a18a4313862b162a01dc1f983ad07621664640c025067647840604b15a176097c8c3849d02f6050c035862723ae35b406e80cd07c202b433b86790cf61df43bf876f0e021a5435986e90d52051458a85990b3a167c28f91d31aca34b468282a1035a07ba58acd6d07c2033405c80bd016a0fd46b28c81162a086a85dc49d02f601ac31490bb21ea01dc1f980250761461e02a8143017618b431486270c5643d412f918700ee0fcc1d683b10182166419d91e1a3c20f628c3c49d02f601ac3138d6d019a0f8405686770cf61df43b787010dd21aa48c385990b3a167c28f91d31aca34b46828d7123ab081c89051d387c2033420084c506f9461e035849d1ada03340bd83e1015a19ec3b786e90cf21dfc35986950cee1df43808055017602e405a83f51aca320410d8b15028a035c0088379088a0492640c1a7002606b41bd91d31a092c560ac862d0c5608ac58a8097013a01341e74b159ada0f8431686270c560f546408081162a131c1fd50f5893a05ec03590bb23f6475432850bb9ada0f848ab41438282050c87a91871aae42ec6a252038b3e09ea900c025018143d631590f500ee18a41f983ad0c5a0ec419d83d9004a02ec31385990182478606985b6a1eb43d424e8d53217634ea87ac49d0c520b7c8f08023003e009405e822921e947fe8b28d44a2f335d403583dd23fe346c12e9178a3ff35d41ee806b22fa47f68628d2aa30f01ac16f8d1b00ea43bc8fd82291a1235bc0d381b104c633cc0ff803b1aea189c06683dd0dbe02b428f86790b3a1dfc1fa864d230e35a28f1cd5322ca34ea8f0c49d028201ac16f91e1060a01d48778229034e06c48f191fb80ea08a4018862907e60ec28f1c6271aca35b46828cef07ea03341f0826303fe167428f86dea3c30b7c0a091d587d6127403580bb0c5a18a4315915700ee0fcc1d683b106760f648e1c0d10181455e68b8d6d00ea43bc06682291a0a06c41318cef206302b40ff803b09b319ec0fdd16900c502ee0c180bb019a336405d80cd09b202fc314818703f6455c8e190f723aa40c46ab8d6f1afe0b7c3395031a3aa470c05d80cd03f6455c0c386290c4e47845988b3523c618e481851e3817e136405d80cd03f643dc6bc51e1830e02ec06691d505be35528efc6391775475605f84d9017603340fd90f7234a347c0c38d131a3618e48e191c78c52189c5dd51c383f602ec06691571ada127405d9155819a35d287bcd2d1acd31f66bf8451198525ce2ed85d106ea11a431486271a2632b468d8d1f08a218e460146d18c4e1b423f3c451164107ee26c91a50176033468c81871aaa0b7c0c280bb0fce176c2e8837508d203346ba845115f502ee26c8183017e18a40fd80bb19aa415469691c2817707ec0c184d9234a44240ba80bf017606140c3915521ee02b433c877f0d2a1acc37991df1a5a25cc0a391c718f925ce31491df20aa478c8ea91e112e5475666191d51ab5478e65691e181ba0b9c0a551df997234546a891d581ba0b7c0a551c7828e052406e82df196925ce65a8cbb196e4602340c681015902ee0fd818309b246948848175017e02ec05b8629030a061c84d9155060a43dc16f80ad0cf219f43bf87570d2a1acc36b91c712e641548ea91d723be03740a251df85be47646b7863905da0c228ecc2df0abe0bcc10f51d7997e127465d51d59afe12748464973a34a0c1416f86291ad635a424e86391aca0c341d8829f12e5471e0c184d9234a442405f81fb030e45540ba90f7015a19dc3be8701016e18a431385991a5a167c6b48d67093a0ff48fc8d64a2ab455412f82611aa234b46ad5155a34a344c68a8d2d2281442e1ee8d788c9f1dbc3275093a282424a87bc0bf0c5243dc8e88d6923c633a287bcd2d1ad20f846b3508d8c52423284dc6291aa2355c82a849d1aa50c16328849d1a3507ee0c184d9234a44240ba8305221607ec66f8cc923f6098405650318abe354a63ec0dd195907ee81881fb060a0dd426c91a50c5217442ed81872136344c6ad8c7d196a11a42288d530abe127460050939a2609846ad503183f6442c182818309b246948848175031a355c6898d5b04c2) (ReplayFast.packedGroup 6 0x189c8ea8b51240a0c2603b862916a615e41844b5380ee18a48f54b4d9aaa25168758d3e861310041fe84c507660de419783ae851305ec03582df051203346bc86390c4e263c02e88968513097c10891d1015a19dc33d867d0efa1dbc3ab87010dd21b5c1448b4d0c720c245a986270c5616cc4a28d2896a7189c5a8862920aa01dc8e8862b0b662d4c2bc85a51a4a47ae1bd837d065e1314841d1eb075d2d368e8825f015a19f43ab86d70cf61dbc37486770efa1c0431490550c4e18ac6b58d2f1af225042d98309128b2d4c139898e85134744056867f0e5a1d6433e87570dae015c5a68639061a0c2414f8321128a015c31585890b3e0a3c069908304a20a225a6d1d1015a19f43ab86d70cf61dbc37486770efa1c0402b862920aa35ac6bc8941061a0c2414f83211286251628f81f8928702b433d876f0dd219dc3be870100ee18a41bd91d3065e167c1d88809816a0a3a0a1c8090286032c0668d55218a34a20a1c93f004a20246ad82610ba218a409c90550bb215248e8817b00d602b433b867b0efa1dbc38089450286250c6ad8627240214ac16d8b4ca40334048b1d16319fd250e35486e91282250a0a1cd5b1aa2340c0a18d24928b00948e8806b02f624fc4048d5b04c202b433d876f0d521ba433b877d0e021744314813920aa17642a48627128a475416d8b4d240248168628d50a40314ac8628d00a3ab18a482a80bb0c4e25046a8831b064a34e24a2cd671287098405d86271a0e35540d6852b063e0a7c0f74809804a1744314813920aa17642a4893f02f601ac31382df04be251431c8b4d101203348ea48098c72189c5a885d10c5241542ec8549169a15e45a9862b0b66474405686770cfa1df43ab87010dae0c3418483210c72189c314880900ee02ec316862b12860eb41d880c122670cec06983d8928718e431385d10c5241542ec8549169a474405a89430a5644cc68349438c4e250c68151338c4e2d442bc80bb0802138c0d14945928a03346bc49459a16097c2e8862920aa17642a491d1015a19dc33d867d0efa1dbc3ab87010dd21b5c31490551ad647444a289411af131be90083b0928b189c5a6830d128707944c7494180ee18a426984c706f20fec19783b3075d24fe0128945127e46948bc8d12927f44cc01289451ab604e405d86271a7624fc4d6825b04ca0c6c67d832519fd24fe3148077045200c41d783b30362089411585d120aa17642a491d102f601ac31580ad0cee1df43358701128e31bc1e291b5012a16cc4a184c7127e25041ff91d59a0e14ac6b3493f8af615f45a3813d127d356e8618d5aa2672514314813920aa00948e8817b00d6347c67c8d1304ca34ec89986890176189c18f829f145632b48b28d10928718b4313862b07b216cc04a8943027a2d445a6857916a5250e3138942a30f342c6978d63040600f40314945804a34ec4a2912da34a347c31c82d7206b189c5854d3b819603140668d191a5246d46414945804a0bd44d685d10c5204e482a85d90a9201dc8e8817b00d6189c31580ad0cee1df43358d3b0c7240d41128229045600c40d883af0766251409e8b51169a15e45a985b3236a31bc4a3c037010d25161d9822b015a19dc3be866b0ba217642a486270c56022463791b5012a16cc4a1c947128a15e44a14c6f98e231fc63790cd8a5607fc89650358c7200942e88629027241542ec85490c4e0c1467c852b05ae2d3269dc07700d618a468f8225045208ac01881b1075e33dc1d990cd0076021c64441438406192a09cc49d1ada03340128d7323a205ec03580bb0272050c68b8261015a19e433d867d0efe1dbc3ab86b30d521b5c69d8057206a354c8bcd0c504f140d66b68d730c4e18ac16f86391016030406a85b31a4e16945a94d3b84c202ec3138d051a76354c18f831b053e0c2a69dcd05035a09840bd806b05be18e410d82eb0611050e03a90ef045234140118031034e06c41328cef03fe1b7c28f838b229904e624e8d6d019a00946b991d102f601ac05d8627016a0fdc1ba81391a2e0984056867b0cfa1dbc3ab86a90dae050c84d831f06360a7c1858d05055a34ea185d09d040634ec1928d26828712746b982611ada05ec31582df0c720c2419085b10c4e2d4c2d2828f1a4d04e605e80b9004a12746b991d102f601ac05d862721de08a4682802d034e06c41328cef015a07fc33d876f0d5207a414f8123063e475c1508d52804b18a4012813900ee41541f983ad076235a41d9832f1aea0f7c06686270b3216742cf851f07fa40d41bd413f81960f941854139804a35bc6ba83dd019a02ec313813f0b32167c09c8d1b0286029c0bc910f1aae0c7c18d90c5053e0ae41908d2b1a124136101827b209a42720a1c6270b3a147c0128d6f07ba033403581431aae45e446c8d691a5a34246be825d035a358610386de91b30f7419a837a8287189c2ce851f07ba0334035825f015a19e433d877f0ede1a5435986e90d5232dc1bd8d691a5a34248ea8d7c8273189c2cc859f004a35d4066814300d602ec315807521de08941148d090456008c0d880c119e60a0c0ff8d2b04a6095c8a4808d0272236209fc0251ade35d405c80b507ea35a419a91871aae04fc68d8d6123ff47fc8875203a13a1a9432991e38efa147c35d92030b29358605d8627063600946b7833507ba03340a1806b22f2)) (q (ReplayFast.packedGroup 6 0x31fc6ae9082a2c318e46b74d639ade346c1ce91b5076e321265bc6790efe1acc34a817900d642343fe8cb71ac5420e31486271a12342c36ac6390da9357631490550cf21dfc37980250c4e35746b191df02f20f6c05c802500d6420a6b1c6790efe1bcc34a817907b602d405c802500d642343fe839d05be0ecc1da83b70292358c6448159009a0262841d0311ade460468d4d5d8cf21dfc34a86770efa197c0bc80b5004a01ac05d80070022018c0a5814703fe0b7c0ac899319db0cac0ce4c7f804a18a43138d691a0635ac31c8b3505be34548d18ced03fe26fa377c17907b602e403583f307ea35946818263015a19dc33c877d0efe19ac34a86b30de61bbc1ce8007196e34548da822518fe08ac04346ef84c602d405c806b07660ed41db8d5d18fe46d40268d1522c2026a1bbc02500d618a42ec85d10c4e0dd41ef86ef19ee26b42a483771aae34046ad817b0a5602b46108c1d0cee19ec2bd877d0ede1c043748401099626221bbc3750dde33dc4d683df00d602ec3148179015a19ec3b786e9131203541bb8c6f80ee31ba1bbc67b0ede1ba433c877f0de617441ba85d90a920f7c012806b06ee0dec841914d0a560e748c083b719f246d46385083804a18a43fe8b7185be2bf21bbc6290c4e0cd41bb8d6f1ae62c9631c8c2093130dd41bc837d065e0cd48c5914d1ae51bbe1ef8375004a01ac31485d90ba2189c3778d571a0205ec4c48d5b135a152429580ad1842307433b867b0af61df43b787010dd21004265837c93130f7c012806b07e6354c19a898911b2149c6ac49898dce1ba43bf876f0de619ec1ce80ad076e097463d91b51a251bbe1ef837500d602ec0bc86ef135a0fdc05686770efa1c048ff8445131202f405c8629024a2c9401784e3210526260358179015a19f43ab872b0cf21dfc34a80b9004a04dc5b88c7d2062468c11484511952069c4c48caaa3ff19ec3b786e90cf21dfc34a86770efa1c040bc80b501720f7c012806b017618a41bc832f00220ebc0a383b302b20fec8abc4e3033d1bbe0bc80bd01720f7c03580bb0dde11148ab80ad04be098c6848cf908a208a4655802d0249455e377844507e60f7c05d86270cee19e433d877d0efe1dbc38086950dd247b41bd851f0b2a167c2008cc109c62c9605a80bd0bba174409481a306560b02377c3f302f202e41ef806b23fa02b412f826322ae33e419a91b5044a0de4638822b0dde0edc5928946a3fb19e433d877f0ede1a5437491ed06f1330666085271a1211446554cc19afa114466051ed82f200940358011066a052c16f9156939718ac2d985d90ba2189c6818d250a92080c2d289caa3d702b488d8118a3c30ae418f51d9a34a34628ead0c51aa9462e314917980ee0ec24e5c9c71396160c4e951558abe2c12897cb4716912d36893806b169a349c68282030b4a4522893c25b04ca33ea875cd0d19f2080c295912ea137015c060508f990646d468c4cf78bb217443138cf69ac3189c31583e32316423209dc17900d604ea69fc6270b3a147c6b08d769a770bcc10d4cf78a8a16725a8c1cd05d209d25a6c06b015a273c67d80750cee1df432f82290362338401d820900c5273e03a80ad0cf61dbc374852b11b208a469481a71629262629581ff0dbd24fe101807500c600dc01d8c89224e33da3fec67b0ede1aa468f807521de342c17a89ad017647b40ff81a9045207a4011802d053e0a840918cc28d4b0a8451444d789ae3594325c3dd1acd135e1f283df1ad90e5612c826319f50c8e313862b23150a266818d151a4a01d41148203034e07aa0a1c33506f104ee06e81398542457a012c629004a04e409d90551ad2050c8aa83231aae47fc6bf839504c20fb403581ad051214ac26b86de86474554035817905be18a482a8d7f1ad20fb413080ad0cee1df433d876f0dd21aa419180570cfa1d5c36b86790efe1acc3808d750c960dec28f81f503f2069c14f82210b060c32325c26100ee18a41978013075e08841d990350af60ff2191cd7f04c235a41f680bb0bb217446848549035a14ac0f787fd06fa0a7c1508445025232fa0a1c025027235fc314813b20aa35a41f6806b1a3634ec0a18d5702f20c8a26bc2031a550c8e03b9030827704e48aa8025027235fc6b783e90276355c0a18d1b0abe0c8c1cacd09211e09e2191c025027235fc0a18d1b00d604dc31382891a56080c4e7864b09ae2622144c0bb0c4e478418d41438176189c03a90ef21563424114831f063608ac13281a703620a7c1908cf303fe07a4352877d0d7609d48fe413b804a04e46bf83e900d605e413380ad0cf21dfc34a86b30276469468d855f05be4764110800f028904ee01281391afe0fa4035817904ce02b433c877f0d66342409d8d1b0abe0b7c0d68220827704e468480251afe0fa4035817904ce02b409d8d2b0406050c2d28d748287099c05686770efa1aec191827a827701d433c877f0c9a19dc3be866b027201ac8da82250452321411581a7006e251c04183950276005209cc025027224fc0a18289169a03348bc8d54969b24fc012813902860a246ad826123a205ec03580ad0cee19ec33f877d0ede1cb438086e90eb22d3413c8d23213635544a0c9410b4a0c242c34b4d804a4744035817b127e04e40a182891ab60984056867b0ede1ba433b877d0e020b6c5a6862920aa) (ReplayFast.packedGroup 6 0x189c18d832119d6089411583f3015a19ec3b786e90d5234e48b590990a3e080c46c8d049a7302ec313831f053e02e467d8ce503fe445a675c6271a1a33e412b8203015a48048f1867686ef02e4183802500d618a41bb8d091a56355c10190311a361f0e16f898086ef0fcc05c830700d61f0c1bb8229036234e46808d2319d6095c101803b09b134e6183802500d618a431383951a2302b433b8aa123fa1df428f87010b2a167c2008ced89962eea3e1c3f3016a02e4183806b0c4e479c056867715421df428f87010b2a167c20083fd19c60ecc6808d531a460edc1da8203229231ec89a8d4e86ef02d4183806b0c4e34346898cf904b2080c05692010cee147c3be85950cbe1aec2cf806304ee00dc01c822b18e64414649430786ee0c1c1ed883321da43dc41c4307860e1f0c0bc91d496e318a431382df0c722cd24a2cd7910770fd46b347c3860e0ddc4a2830706ee4694012806b1aaa33b468c4307860e43146744307a18a0c1c1bb8b710f8620ec6ab91a5004a19ce3148d691a3635fc82a82df0ce635ba41dcd2d1ad11f0e1bb8b71234a00943148d1110761f0a688c30706ee469402b8025017618a46968d511a2a0b7c3fc8c2496e334441bb91a51aae00943148b711a3534461838377234a015c012806b0c52344484980ad0cf21dfc379883b1a26356c65a8d5300ee448a41dc30706ee469402b8025026e02ec314862701aa03043fc883b0c7246fa688c30706ee015c01280bb0c5a18a43158d1101aa0304038807718f60f546a98d33876e2082688c377060e189c2ce851f00ae009403580bb0c52035406080770ff220ec550830101590c1e8628306996f0fd469c4cb5866a4602595c37900220cd408e8cba936b18a43138b351656132c59046d788a20462183cce9060e0ddc8d289b5004a18a436b87c39a2635446ad90550f86354a36bc377234a26d4849806b015a0c1c01286290c4e18ac65b86d51a360b7c5988b350af616c459946d58c52189c36a430799d20ddc8d289b5212632d46ab8377234a26d4849806b015a19f43ab86d70cf61dbc37486790efe1acc34a8cb5016a015c0128d1105be052c008800f06f6086c28f822b060d34468d28d1a996b26d41bb802500d602ec056867b0ede1ba469d8d5b196a34446994cb586ea18a42e886270bb611a465a845118020df42c18c029a7700943148b71225a0dda688c057056207cc0fc802d0a3e04ac222837c936b0ddc8d2802500d60fd467489b51aa23454676c2df04be02b433c877f0d2a1acc0a4814b001e34ea674c17902f6355a4dac06b19d202b44da8ced04be34ca676c377234a26d46884ce9936a0fcc1bb91a50c4e19dc550877d0a3e1c042ca859f080235141f98d111a66338e01286290c4e47f416f84cb166926d61fa83f3016a0ddc8d28057004a01ac2e885db19da02b4195828f0b1e07e40fa82b1035e11a4674862919c6097c65a8d59136a33aa671c6291a3a32b467189b588a208344da4ced8176189c33b8aa10efa147c38085950b3e1004271832b034533a68868d56954319ec3b786e90cf21dfc34a88d906f647b46a94839a3a235d2419c3df1a910dde86283768ffb4464056469f84ba42721bbc3771aaa0ddc01280bb0d3e0f6c31487fd23a235fc1f683e919d220e23fec3db0c5233dc82a8aa11ae91a7e1bb8d0702f201ac1bb869f1a7e26b405687fd1af235d402c8025017618a43138cec8ffb26b401280bb0c5217642e886270a9220e43fe852b106630745978c2105be18e42bd8d1b23fe307a3fec6790efe1acc34a8179004a01ac3fe4d3f8176189c67b859900b247fc6838d1904c606b469f469f82f20ddc012806b0c52189c05c9161135a02b433b877d0cd6197c34f8d751a0e35e431c8b3505be346484791a30452089401b8cf1003600b40d3822b03fe47c40e6808301ea05640818ca08ffb1ff416f81ad23bf34ec0a4516182f20ddc03583f307ea35b46838d67066a098c056867b0ede1ba41bd8d638a4e35da6aec6e71a9b1dfc3794c7f80ea03024c9c07707591bbe16f87f886ef0094035862906ee1bbc6a489931aae34046a8817b00b241546a98d4d135a356c05686770cf21df43bf865f0de631fc6ae4d4d8176189c2cc859d0b3e47fc28f8d1304ba321a6a4c62907c20f744b649938dde0ddc01280bb0c52189c6a489ad107201644c98d091a1633b631c883b184b0354060499380d605e4056862920aa19e43bf86f30d2a05e4012806b0c4e264c67682df166a05240ac8c2523024582612c0bb184a3532676c62920aa19e43bf86f3004a01ac31387fd23be358a4c9c6790efe1a5433b877d0cbe05e4012806b0176001c00880630296051c0ff82df02b2264c612c0d519d920e631485d90ba2189c6b48d6b0a9218e46108b35184a20e42bc82df184e47fc68a4d49804a02ec314862719ee16642ce805920aa167c28f91ff1a922dc467c4d4982f201ac1318c87815a19dc3be870107fa480410381ff1ae2352467a83b7190e0cac49b5201815a19dc3be865f00c6001436f51ff80ea08948e4c2830181420e06a819e8ddf0ddc012806b0c520f6c3778d571aa205ec82a83f51aa626b46ad80ad0cf21dfc34a86f31aba00440a582e7028d35768c0839d1a260edc8da8c7a98ff001c8e480628ddf0f6c1bb802500d605e437789ad015a)))) (q (q (q (ReplayFast.packedGroup 6 0x3552339c663006a341c68c8d5504c601d4114822502f2069c115893e8cc700d41838d28806b0c1c01a83db07be0f8c1ee832321190c2e16f82a1155908be10187c2813f18a487c4035860e0094314862b045e16cc01a82792186027c2d289bb0513080c8b1409f86160c1c117803504f2430c4e586e500d633ec04f80ad02f634aa04fc0bb0c4e19ec3b786a9013e343403a8229063e33940d3829f03fe07a204fc62920aa349c012855f176900d6183862b045e16cc1858025051219cc674822f135a0a24183862b0b660c2c012806b006a356c68086d50b4a33b410180750a3e452436f822b220500d611789ad00d602b433b877d0d760a24183862b0b6600943148627006a169441a8c2716660be413d82031a1100d63318075045e26b403580ad0cee1df432f830b05124234685820300c601ac05686790efe1bcc34a8025006a001c0018005006e0e740a3893f19120ecc0ac822b013d198e33182888ce7469484986d502f219ca36ac6291ab6354468985a520aa3002339c06b015a19e43bf86b30d2a19dc3be865f234a0c1c315822f0b660c2c01281370ce61b5468f91bf16f124fe03580ad0cf61dbc3548025040642640f4829f15dd198e183862b045e16cc1858025026e19cc41a91bf0cc520d631486270b4a18e46134289860e08bc6918d2f1a56009431c91c6845f0c2c18380bb0c4e08bc18f828906460ab465b4289860e20d419180bb0c4e0c7c14f806b07ea340c6b4820304ae05ec8be80ad22ee3452117c30b060e0094035893f051246941918ad907ea33a46a88d15015a0b7c33c877f0d2a1acc0a5800f045d0a26183862b0b6e0a224c4c7670e890a26313830b127e1664183802500d6189c05c83f519d2340c6a88263040602b433b867b0efa1dbc35d86a90512147c2ca859f229209ec1158aef044a0a7c84e8d148513340c8908288927f0c1c41acd2507ea0c8a185c307004a18a42ec85d10c4e18ac1ba8b2b0b660c2c13c90c30a9233b449f8cfb0a5644ec60e430b99d22cac4c491a521260094183862b0b662dc4185806b0c5202b433b86790efa1dfc38086f31456356c68985a5196a20d41fe91f91aa528ae5958989234a424c03580ad0cf21dfc35986950cee1df432f8025060e18ac2d98b7114560b7c5bc4a2b8c52189c5154989860e18ac59585b306160dd4012806b0bb217444d68549131202b40bc8d5b19da348a4c4c3750ba217642a489ad0c5616cc33b867b0efa1dbc32f86e90d5226246718ced18fa01546754ced8b4a24fa675c4450176342c63e820300c600140f4829f0251338e1ba85d10bb2152431486271a4633ec6978d2b19c318e42958c2096570c1c18583228cc700943148afc86170c1c185866304f233a45954c019aa6157c6114b2b804a0c1c18591a50cc609e431585b316e2424c03580ad0cee19e43be877f0cbe1a543598b2b05b62de6012806b0c52052c5998003001e018c138821a96e318a431391a71a5e2cc459a8b4d8af62cca595c62b0b6618a43138d131a1a28ae68f85a516f2309a331c30b0176189c3318ce923c2443a331c3f3061646941ba8307004a02ec31485d10c4e176c331831b063e0c8414f82ad057211a45158b2b04aa2cbc600821716412cae183806b015a19ec3b786e90d122cac5978d4519c24712597cd2b08a232ba515c3751a36345c6568335145611443478aa1a36e0de2331c3f3061602d405e80b9060e009403586270cc6479c05686770cf22a843be877f0a3e1c0434a8595239e167c20083fd07662cbc6b78d57076e0b7c642814902b20262597c67b0ede1ba401286290c4e338c6a9833519da0de2331c3f306164694183802500d618a43138d131a36343412c8d1086170dd418380250bb21744315830b0b661524331817902f6356c49f85a51a5524fe3148627184e308c2c18c1e8cc70c1c18586e500d602ec31380ad0cc619ec3b786a9127e0c7c861829f22f6458a49fc30706161b943318211004a24fc5978b4d1a112cbe1ba85d10bb215243148cfb234e34bc2958b2e927f084418386e5004a24fc5a68d0116e2342a5a6c06b015a19e43bf86950cee1df432f8025026e080c90080630a56000c6ad91bf029524fe6918b711a5d1b964d691272185198e3158307017204dc18586e5044a08a40d88253045600c403580ad0cee1df432f87010cc633ac5a6893f1a1533ae31483af07660f141fe85a5230d1b961ba85d10bb2152431585b321d6347a331ccfb19ca4334697430b860e02ec313830b014e05ec6748d091a560c6c18f820306420a7c1bb92031a350dde05c8229044a069c11590de86170c1c03580bb0c4e0ddc18f829f06163424695820304ae02b48bb8d3886170c1c33182110616462412e8cfa8617198c05d862706ee0c7c14f831b06420fcc183806b015a19ec3b786e90d521b94670830b1a09338603580ad0cf61dbc37486790efe1bcc33b877d0e020094313833511b20e8c1bc851f088a16548b5859f042a100427189b48dcb349c19a83791a4211448b28cae8cc702ec313837706360c841f980b9060e01ac6758229044a00b40d8822b1a7234ec12b8d0519c200ec10480630cbe198c3be876f0dca1afc46c827d1a7f147c8c74d3b817a0c1c05d8cfb1a4e339419a803b03fe018c32f877d0dca0de42228451024a32ba69cc0b90176) (ReplayFast.packedGroup 6 0x14ac0d682a1025a16145734139a282033401281530736261c03680ad0cee19ec3be876f0e021ba41fd8309098a330c09c8d0a930f347c2958cf887370dd42e885d90a924504066896d00da0e6a4b6c6271a3e33e4656863905422b9a419c02519be20cc8d28cc919b618e416a90349067009466f83750c5217642e886270a92331c2958cdb164a009466f8cc70a560dd42e885d90a92099c06683db0c4e20e41fb8cdb0c72212c1cdc0ad0cee19ec3be876f0e021ba45a94301804a02ec31489b706023344039815700423094012919319a218a403980bb02ae038464d812d21160f6c1f983f51aa6355c6a8833515790c0601280bb0c520c0460e8301073600944b689871066352431383010b32167428f839b136e009405d85dd0ba233dc02c91ff20c620e418382c903be331c66e8263040e2afa4c3c375106633da4b6c62d0c5218ac039807100ee31b41ea8d3319ad20ce05d8b7086030e6c4db8025017618a42e886270bb602e41ed83f307ea20e44c3883319b235d46b681df02ae01bc65e846901ae11446018b21060225b24c3c02510720fd41ed80bd017226dc05d8629130e3354036825f03be055c0568cb901ae038433d8c9d0ede04b4344811716f20a846814833804a20e41fa83f307b602e41cd89b7017618a42e886270bb620cc49f8cd71ade01b412f81df02ae32ec23480d708a2300c590896d85fe457a419c833234a009441c83db017a02e44db80bb0c5225b40ef8157005a035c07081f50a3e236401a86eb04be1d5c68d8cad19261a2c52ec45123c925b60378833234a009441c83db016a02e44db82690c4e332412f87c3006a02b41d983b5076e147c33b8cd318da16543be804d0136197c1408cdd150a297410680629067009441c83f307b602e44db80bb0c5220cc682893f19ae35bc131806d12d920ce012883907b602e405d86291066077c0ab802d04522cac12f8c7984c633e2595c33500de26dc01a80ad0cf61dbc3748cc106f120ce012883907b626dc6638263006a149c66e439b936e009405d862907363344039815700423094012919319a218a403980bb02ae038464d812d2116054c1ed83f307ea354c6ab8b2b1aa10e6e4db8025017618a41cd8833183b336441dc07302ae00846124833936e0e6c01280bb107620cc6968cd500e62dc2419c629136e0e6c67b90551076189c2cc859f0b3a147c419825f00da009441c8d49015a19dc3be8701183a321c6824c1d8b3e26dc0128153072e0ff241dc627136e0e6c2cc859f0b3a147c419825f00da009431483df107202b441d86770cf61df43b787010dd2474c1fe8cdb1ade0ecc03983ac936f009405d80c5019a320c8708cd88737009441c83f507e60f6c05e80b91066097c03680bb0c5202b433d876f0d120e6c5bc89b719b235d40ef8157197a035c0708c0188a247946504b79804a02ec3148cd503be055c65c802d01ae038464e812d222a045a4dbc025017618a441d8cd71ade077c0ab8cbb01ae038422891e5193d0e6e419806d04be009441c83db015a19e43bf864d07ea0fcc05c839b1376341c4db8d6c873701b40128153017618a466a8d031aca055c0d6839b01ae038400a8039193926ee012883907e60f6c05c80bb0c5220ec66b8d6f1a0a25b60ef81571976035c1508c789067009405d89bb12da469468c8cc9106601cc5a68b7181aa426a5a6c0251992077c656862900e602ec0ab80e1192604b401c815307e60fd449f8d1b130e2cae1cd8abd88a20184515c3791397433c32f4893804a02ec3148cd11a2601cc449496d9376009405d86290c4e25b467b859d0b3201641ba90550a3e167c8ff86511a3233e403783dd04c620e4643496d9376009405c83f307ea25b44c3893f1072098c4db49bb818a033484749b780de0f6c01280ad0cf61dbc374883b19b235d46b181df223e32f24c3c025017618a466a88931a2925b601280bb0c52331c4498cf8927f009405d862919ae345c449d11d02ad20ee0128153072e1f0a41cc17d030232fc0ef8cda8f8701bc3138035015a147c33b85950efa167c64046e59a2e468c677403580de195c46c4025806a032c0668d29218a0092339d0d90dcd009601a80cd018a032c01286291a52355484782df130200d4012862900ba224a183caef157900d61838034845f18a44b64035845e00d441c4663930e359a183c22f060e0a261ed8322845f0c1c0128663045e1f0c86182790dca19cc14486290bb217443138981137e26e42c182150abe15ec4db913920aa15221bbc20306ed1f0e1178663006a0c1c05d8627063e19cc12a87c3053e01ac68382b9064632f441d8d7501ba05dc63c47c38cc619cc12a80bb0c4e08bc18f829f006a01ac101909d0d5a1cb433f80ad02f635d2339c22f0cc600d405d8627063e0a7c18d83211a3201d487790ab0452341c11581a70406095c86f422f806a35541178673006a0c1c01282df0c4e18a459a8b310c5616cc5a68d78845f08bc8d280351a3119ce01a867300d6198c183822f234a2b6405686790efe1acc34a91d91aaa00d4183802500d618a416f87f90296052400780db02b2086c1158231045a32846418cf10646013c05a80968de701d405686770efa1aec3fe86df053e069c5778227045609d236ac22704564522339c1791aa908be3398663006a00943148d07045e)) (q (ReplayFast.packedGroup 6 0xdd423485d90a9201bc6b98cbb1ade4534228882a9287080c1ba85d10bb215244b69099229214ac5a382f70ff9161669390bf195e2cbc037915e817b0c0c0ef813f06ea2dcc05e89430b0a349c03681ad229a2c52425c22915090c0e1ba85d10bb215245b980250c4e18ac66f86631996335c663852b109616cc66c912f0b4a0c0c61b484b80de009466580cb139d0fde65c83f7193920ce6828cbb193e080c1fbc2a1025a28a209fc0bb21c243d205ec33507ca01bc1ca862900e602ec0ab80e101ae077c05686770cf219ec3be877f0ede197c32686890d5202f409f83ad995632448ae91e4827f18a403980bb02ae038406b81df035a005401c8c951916080c150909c817b18a403980bb02ae03840ef8d0d192632b41fb8cf8806b00d41808322806b0c0401280bb0c5202e405e83db07ea26dc41c803503be055c01680d701c208a43e1813f1a4a359465c8c9d00de04b405686770cf61df43b7865f0d12454408b91151a0504fe18080b90c5202ec01a8157005a08a43e180e103be009441c80bd075a07d428f813e8f87479c56c8d0c827f20cc6bb8d191ada34a4036813e875b02e431480bb060200d40ab802d0452038406b81df004a20e44db83db072a254c03680ad0cee1df432f87c3075a349c6828cbb07ee327a3e1c9b71a0e32f46508d2907ef04b48a843ad866a0f6c1808395004a20e44db80b90c5202ec01a8157005a08a40ef80d701c2254c03680ad0cf61dbc37485dd0ba20b242ed83f508d243040a9883313761f0c1bc851f15de0c1c1db8b2f22d608548708199136a321201ac025107226dc1fa83db016a02e405d86271996335c66c8cd504b201bc3e18035015a0ecc1da83b70a3e19dc6698c6d0b2a1df4026809b0b3e1c04115840122d6138c19081a2860300940a980bb0c520c041d68cd12326356c0398157211600bc0708c9b025a0fdc03682610abe354c1d883db136e355c0bf8a3e87ef224c1d6c301017618b4314862b07ee212c8d2883b0cc601dc1d683b12266426a425c3f7004a02ec314884b128a01dc82a83b119aa00bc0ab494590960c044d683f7017620ec4a2468b9986347c6858d6b02fa0a840d689730d161d5c35581ef0a3e0e2a4e9c62900e602ec0ab80e101ae077c012815300de0fa42af8cf9192632b409682a1022e1a2c3ab867d015a03144c3d0e118e5161601288390c5201cc05d815701c2035c0ef8d1f1afe25cc03691d10d161d5c33e85850159251601281530176189c66a8cdf198e335c331805900de0fa48d191b523fe3314636883919b606a40ff80c50c721b7c2bc89d29097174418085d906ea15244d683f7004a02ec3148627107225141c98077076200bc197907f19be336c8a283ed0c720dec42586e90ede19ec4db80ac928b0fdc05d89451076261a4b6c62900e602ec0ab80d703be009441c8cc318fa342c150915f0b0b03142c249458602009441c89ad07ee02ec41d80cd06ea2dcc0128cdf198e335c2958034907718a441d4663804a47021fbc301004a054c31483f7107225b48d29141157a251468c855f0cc52af605e91a5130e077c31480b90176055c01680d707b607cc14f89b71aea32f468c845100da457a4c3c02519b125b601283f7107202e418080bb0c5226b44b68cd903be055c01680d701c208a45ba89b7150925b62e883010bb20dd42a483f7004a189c2ed8d7919b2341c6ba852b03be18e465e846908a230324a1c5d10bb20dd42a48d1b130e25b21fbc3db017a02e41808025017618a406683f710722af48d291411286077c0ab802d01ae03840fa8ae7072641543288cb9193a01b40968b21815a28b60f9867b053e28b2573c51f234a45040128839019a0f6c0a98ae700da02b433b867f0efa1cb432f87591642157c1178d710c7216842c44b21819a330c652803923e92b9e31585b10c4e347c68d8d1d0c7216845f04abd804a0fdc41c8301135a03341ed80b9017618a44a181df02ae00b406b80e104522a141c990550ca2340c65c8c9d00da0a840968b7a950b0f6c012815312a601b4056867b0ede1a244b9855f1a0a32ec09c8c9e92e7330c65281391a15254e1ed80b9127e33e4656806f054202b488d9172928703341ed80b9004a054c3148cd519be41544a98cd7234646d4112806f198a31b411580ad00760edc89b8086906703341ed80b9006a24fc65d8c9f105f01b401c812d147d0fde2ee85d1060220cc0ef8089017a18a405c80bb02ae00b41ba81f503e60b0c14f851f0452450401780cd07b6009441c83f7075e0ecc417897300da02b433b877d0e020ff42cf9036905f0dd41fb8025107202e431480bb1066055c01682292282038406b81df019a0f6c417806d015a19dc33d877d0ede1c04374868916a632fc8b88ca2905f02e431480bb1066055c0168229228203341ed80251072176c0ef85d106ea11a41fb86271a3e346c6568639065611444178942873705f46618cbb0613157c6564139854245c2044c1df0bba174416483750bb2152405c86290176055c01682292282038406b802f2182056406683db004a054c2ed883907ee11a41d783b3061204e44b9806d015a19dc3be866b0e020ff41fd84e3136a0854044839b0af216168708c88873718a43138c2109962ffa184c02510720dd42e885d90a9245043138d7f1a36342465f8ca300da) (ReplayFast.packedGroup 6 0x189c6638ccb0152332418d831f04520c8414f803106ee0ec2054c089004a332c66382030c52029482a8cd50726027c05480a1014e00d405e90c3228a194c89040bd813e028405380350176189c1f9831b063e1664190829f0b3e4132052c22f0112027c05080a7006a009405d8627198e332c10180a500ea42ac114822b06360c7c0d390e6814b080c0128cd7013e028405380350176189c3318cc906360c7c190829f209a427c2cf86ad0b32165439683f50a3e1bb466c88d919a9027e01a809f136e0294191830304f10296117809f011218a482a8035004a17642e88cc719aa332c1018257017a430c2a483ed0a562afc3d7917c813f26dc01a809f0176189c18f82b90636469402b8629060202ac1cd80732182460c0ac832304f243840ca90d701820eb4052825509aa324c5a6826b025a21ca052c0a5004a054c64a8d0d18ea00e4096821323350eb6657825519590e6e01a80251992095445a4301806a027c05d86270636015c314830100e643040ab918301ae065406083db073602b4036806f127d0e6e01a80bb0c4e0c7c156829f0cf61dbc344839b1932045a1cdc0350176189c18f82ad004a32ca191d0c500690c0601a809f027f02ec313831f055a0094667409f806a17742e8809f0602077c09f8c0f233a0c941624301819600d401288b4813f00d404f83010613077c8a74301806a02ec313831b004a331c12b8ae91995027e04f822f83be453c01a409f811200946658cd7198e027c1ee8cd8813f080c0128cd700de00d405d8627015a45f433d8cc90ede1aa48a3831e811300d401280bb0bba1744313831b063e0c948c882c4806b009405d8629060200d46688d23232601cc0ef8157027e00b401780d701c202246a9905507620ebc6a883db07e60ecc44982292126356c6ab806d02fe0fdc0564089804a00d48c98cd10c5201cc05d815701c2326c09680d7004200b4180813f02a601bc0448d01234a344c3e1855f1ab6027c590817f1aad027e1ed83e51a5a3542044c06f004a00d48c98cd10c5201cc05d815701c2326c09690c102b20c0409f908b1a464544330877f0cda35548708c7b076e021201ac301004a00d404491a50f860c0c41c862920aa01dc1c9802501761744313862b0bb60c24846809f19aa194406581df02ae01b401783b1075e0f6c1d980ad1ace16cc11784690cee169441a86390efa304438084c507fd0c26314905500ee02ec2e885db06460c248608157027e00bc06b80e107620ebc1ed83b308d20e6c1d683f7015a01b4034898687ef19dc33d877d0ede1c0434483f7197a30046ba43f78b4a0ff21d6cd1f198620bc652439b82b200940a986271a5632bc5978c951a1a34bc31c86d1007204b403682152336289c04a8c74861300941844323804a077c184cccb2212337c06583ed015a19dc33d867f0efa1dbc39687010dd21d640128cdf07da332c065862b19b216cc66d894110690c0e1f983228113009441c8301072a18a401a905500ee0e4c01280bb0112027c66a8d030196077c0ab820301c20fda044c301006a0e5405e862920aa01dc05d85dd0ba2189c2ed830303be055c164802f0762022465e8d071af235d423482a10c7211445704303872a02f41c9802519be332c663914507da032c10192010ca604e600581ea817b18a482a802501760fcc8fd918b005e0cec83f8cd3199633546639109007a032c10180630cbe1df433b80ad07be336201ac02502a600d409c91a50cc6077c1cd803502724694331862900e602ec0ab80e101ae00b4180813f03be450405e83031976327c68b812d00da0c2405683db1ac235b2184c05714590c0e01a8139234a198c31480730176055c07080d7005a0c0409f81df004a054c181914100de0c2434580ac861300940a991a50612015c33d876f0d120eb42af911522e50eb633b877d0cbe329401c812d00be083c6c04139804a20e41808035017a26b41d6862900e602ec0ab80e1027e077c09c8833013d04e601a89ad060202f41d6807303be04fc31480bb02ae00b406b80e1109617742e882c90b0a04e4345c3e9221504e6892822b00de18a403980bb02ae038406b90c102b204fc0ef80ad0cee19ec3be876f0cd6197c344897302721a2c8ee8cab1922020c0968c7100be08f48c2468b80de02b433d876f0d5219dc3be86bb0cd608ac0128153040609dc84c857915de1b7c0f68397000a06a41508087195208f46354139995e325409c8cfa8b0b18a403980bb02ae038406b802f0042077c4e9868a875b009466f86631996335c66a8cc700de0fa441c8203019601d40128153015a19dc33d877d0ede197c35d86a9075a329c15087fd03d215e40d386d4875b080c0658075004a0eb40168227045609dc2d28cd8875b02ec02c8123053e07a40028062817b00d4180802502a602f48d2866303be04fc1cd91410cc618a403980bb02ae038406b81df06ea2dcc0128153075a01bc056867b0ede1a2418485850abe31f48f28ca48b0b324c52e8d1a86130c2466143ad9a2e32ec64f8d6f00da04b422891ea8607349c686855f1a5d02f60128839006a26b4180830300e6077c09f86290176055c06b80e106ea2dcc41580ad0cf61dbc34483ad006a0c044d6830303be20ac31480730176055c06b85dd0ba20b2409f837516e602f42c291250456250a415c5db0ba2))) (q (q (ReplayFast.packedGroup 6 0x13c82b43a980ee0ea204dc0710135145e2f485168cff015c80f41f380ae07ca1d5c07707550ebe03b83ae83ef015c0fb41f580ae07d20fcc05703f1088e03a8222844f01d411346478c4e191a321c6270c85190631386408c8b189c322443d8bd610f2254c629095112ae31484aa895b18a425644a78c52129a1c5c0590715048e02a812282530154094412b80aa04aa04cc0710131025e0388096813b01c404e412780aa049a092c055024914562f485148a3b17a428e45198bd2146228dc5e90a35110e2f58442887f17ac21f443b8bd610ea220c5eb088118862f386208c47179c311415180e605420aac07302a912be31484ae871b01641c6438f80b20e3a1c4c059071119f61c98156845301d4114467b804a459a33cc6030c3d19de1a0903e8cdb015c80a4663804a3182328c02518bd193e0128c5c8c97009462c45c9804a315a2c2c025189513760128c4889af009462243f7804a310a1d8c02518810eb60128c628737369c0ad8d96872b06141c8c055216d0dde2b78634864701540c28122861715cc12643078ae60f3a182c05907210c0621a810c84df1cb436c426b9efa0a8477b41df8db61bea0abd0c50045054e33581378efa1a4a05dc069018e08d40208082804704dc011802518b631540378183218205840ac90e103be00946278c4522de3104621825902fa00fc0a980830cda1dfc33c80bb18b9054e012822b046244946264137826e015c01181df00e618a42ee85d10306055c01681f305860cac44a41378046077c2ee85d10592009462a818321c204dc18c81df02a608be0128c5282a70cac18380250c5a18ac6258c5b188a0a841cb83d502a62aea04fc1c92051008e05e803506020b7c1358023234a0094314862b189e027c182830913022bc413789ff18a609340d7822e8613009446b430580460c14196409f804a313c62d862b18ca16cc04f4305a34a009462786290c5608bc0d78c49049a08b446b89fe845f00941178c5900ae18a42e885db03e60ac462288d718c211a43f3426b84d60c0416f802518b600948aa8c6484d7009462d802304d60c02181c185018109ae16f822f04d6009462c8303066a08bc0128c5918c60b7c12f80d5234a44242e486290bb218ac1828287126e08ac62485170356425435a876f0dd20dec46b89810a9e2cb2182c0250656314a181c02518ba18b4314862b18820f541db88d716190c060118289a34a0292135c3e50c9508be1fa8d2c804702f4011803482a7189c11782f915b9027e0128c4d18ba0b7c2af8b4e8047008c0a98025013e312c112813f0436009446b8c610c7218a431389bf235645b2112c02518c9086e03a862b21a608920a9c023013e0e540bc806b051204fc03a82290362089411580250c4e312c46b910722da1bcc69f9148813f009404f8c5a827f009462740ad8cfa02b204fc023013d02ee1ee915a813f0e540bc806b004a312c62e8c4d189e033c1ee82df035a02b433c877f0d2a1acc10d822b046208b46208c4900e2012c4aa80d11886025c06d81590289008e05e80250046315202dc32b0599008e2ee85d104d60b2401180250c52189c6258c4518ca235c63082a100b5008e0118175017e02dc2ee85d10c4e16742cc851f013e34146b88185059232ec150813f017635ba09fcd170dca0894100828112ee25ba05dc2a101ba098c314862705be06b45568ab703de134c054c0a90d59027e01180bf0c4e166405b85dd0ba209ac16480bb234646d41128281060e127405f86270b3a147c035817519e6321404f8ac31a1235d46be820104c603243fe40bb8bba174413582c901760dd40118025027e054c46b830682a702fc3138599031e0a048e6413f8c5a18ac0a983d506020b7c117809f054204fa180c6291a3233e46398305076e0a8456d426b830a008a117c62915662ab41cb8aa6817702ec01a413fa3ee0c1a05dc023017e33dc05d4023804602f60128c468047008c01ac02518a9008e0358023006a01d4112822b236a468c0bc802518b6009463283e9017902ee2e885d90a92009431486271896319462c88d719c23182011c025188e00d401183f5004a02ec62a402380ea08a4011862723fe166205dc06b017600d403a8225045646d48d184d7027d084e00a864f0cdd054e315862d07aa18a431391d7197a31ac1db8b0d17de0bfc56d413f804a316c05ec025189631746248c4104c601041db80c9235a021a01ac035017733a441c8cd081531cb4346811c813f12748eb82a11a11016e31c8ae4806b00946238035014a17742e882c9004a18a46258c4518aa235c1854035814a00d404f91bd00b5027e012862918aa316c63282df0abe235c5984035814a015401280d5006a030462380250c52235c3778c54806b00946238025011200d46304089804a316a01ac0a5013e4424044877f0dce1a9c393849d07ea0f6c02a80250c52189c6258c5518b206b416f8335166a02a426e844502520a7c01a40a989960de2044c6b30d2a12740128c5505be02248ef40a5804a313204fc09f04be0974680409f98f2344a044c00f035a052c8f48d04806b07bc2938c62804b00d401280bb234a022419190e121ae027c26a8a9921c9027e0128035064602ec313831f0572027c657817f1a55022601a813f004b00d418480a500ee022404f80a1014e00d401280bb0c52) (ReplayFast.packedGroup 6 0x333e2ac850a996701c4013801700ea01cc08481730c66093c17182ef0f791f263e487e48f2b01dc03984b3199d1e4e65987930f2932ce1738cb299b317fc8344cb7996e201a669c4f5042a0e5c2b346cb8d961c4a668c07100ea01cc73a8f1504623c5a667c40f0959332e03880750656092a662c01700520752661c5590f6d0a9608782a494bb29741284cc18ada093a65fc0170052076a32cc6590f111e4e1718792997b01dc0398415095932ee01b806123321cb23e4c2e30f9132e61708810996f0b8c3f04cb5804e02dc09146238c0a188a659c2f10f9532be0db81f4995b083428389a09957013404d41bd837a06fc2f24ca980da09548ca4ca7835e07d21d1c3e5066a0dfc6ae83a28c9306a43244ca581aa0cac1434ca38a560df2650c3ab22f212d46064c9f80de0f9c38b4c9d841e3e1264dc4e509bd32660698239013532560c58150992717dc31e4c9181aa061c0604c8b86520c5a644c5570a1e321e8138618990b0edc1da8e56990716ac640c65b0ef131f672f81311c8d31ee81c821e98f30b343114c7587ea1902298c0d11cb90d161a286410a620e2a35ec55f0d7931b61188c6c8d2f036c096869698e7013c0844c718cd6020a636c083207223fa56dc17701ba05120a0c3e90abe098406483b7010a19ac35886dd073e0e840098adb02820882635cb2907f91efe3df82e90f7531968cc808298c7036406e8e4898c303b483e4c5f8c9a198234bc177028a1a5c08c4c5d80a600ca62dc1ab046623fa62cc4ff18af18442f24c5584aa06ac116821c98a7169413d4b7387e22dca627c18b062d1c1e383878d0e421bcc2bd85630b7218ea626c24701a6026a625c16d0c693126126824f02de058c3be80bd014a0b7c01a4a5794ae0bbc5044c47949e0bbc5004c4589e6142a621c40508da109a612c405184931062748c378e221e32612c46d231a109c610c70d0f11307625c8634982312e421d4c0f8c0e1882606c4150951300e0708150820f043400c8106980315ec31e4bff8bce187c5bcc5d10c692dd6207843a96e70d041c54b718a121c643a743738ad216da1b4c369003a0dca5a9c5d90c692d3e02683c506760daa5a6c61f0ba6145a5a3c4c709d12cd6259840f08792cbe385873b0a1216fc2124b2d8bd218d2595c40f08812c9630984689643103421f433d8bbe145c28a8053067a0daa58ac40d08792c361b0851a95e31aa43814aef8ee6186a574c10108812b9e27e84fb00652b9623c8425069a0f623ffc40f094d065e0cb819101811f6e3ed82e30ffd2b8e14085b295c306c41134add8eea1d3a09cc6ed225242a409c913095b701bc1f4871695b301c48e14ac38032075255fc339071126264c4852e957b013404c430d85be0c320d2c99322f20cec0d24abb957a05dc55d4abd957a3b4c0bf8f24957b05f40bc81811da92aee0bd81791dfd2ade8a586e695330dec4e58062950b114439e9045023929762f481da947f00f4065820f00c528b60738322944f0624073815087af15cc1eb49d381c2060c0b08150939f032402183bb010d1af611681ab0d7926fe0c28329034526ee01780e301ca0c1429bc5310a6e17924dbc5030bc926d606a895502d601241238099021a26b625f85eb0c69261e03881729303130431a4977868a0d0c2f2497380da097c865426b84d63f324b7c40d08751e060c3878092db16443204953a16207a207ec2ef01f9251e3058644928b00dc1dd8061128746640424941864a0a3a49fc325062d24de0c68325055e0c5a3bfc25d035a01b489891750efd0c0e02a830291af098489848b58ad618d244ac28711270a3c439c56d04a1212e19883789073147c1c542bb85760ad42f2483587760212419c4bf087920be1b6803103b520ae19c836a8fcf00c41b647c38e2e1a0432f91b700c6001c1bc47af8bce18d23c2c2570a4a168c82781ea8f0305ac0ce477f83d20a7c18b477d849218d23bbc4bf0c6907760da81dc8edf0fd4816476d86620dea3b5c32705991da61fa80c08d7b095435e821c8ecb0ce41b7476382de18d219fc33f067a17923adc04b04920f3404d475982f61c5a3abc60b0c811d5638884e68e8f095c0fe80c7008208d43a34751858e0492369d13d0da50b1e30982c0857f0afc2eb82c68e97015c590474987de42ca3a3c06921f9118623084628e8701b484a473f819a0fea09dc26302751cf61f3911e8e6f01a48cd473580b241ea397c04f20a11cb603489468e57013c0ea414580d60512043c069010d0876036821c828f01ac0a3414b80d6052a041c06901050e7e037839e829301ac0a4439d80de0e721d0c06f074102160348084844301b411043a380de0e8a10fc06d043d1c9e3bb87688e471ddc3a346cf8eee1b3a38cc7770e791bf63c086fc8d471dbc35147178efa2b8a324c77d0c911bc63be87548dbb1df437846cb8dba1b2a348c6dd0d211c4639b87348e0f1cdc39146ff8e6e1c4237dc7370dfd1bce3b187508ddf1d8c3a446e98ec61cfa32ac7850ca91b963c2874a8dc31e143a146db8db61d6a36cc6db0e5d1b5636d87188da31b6c38346b58e5a1d62359c7570e551ab63ab87168c9b1dfc32646a98efe1b82350c77f0d4117163b685c48d2b1dac2e246558eca171200ac6550029193632680148c93192400a469381ba438a0ddc60503751a2e31390768d13)) (q (ReplayFast.packedGroup 6 0x6c11350318a56194a3edc0b5044e00c41d545498a5615243ed4ccf8392333a423c847072940b62ea861e8d370c4434d5029805a00640ed501f835e07da56ecadd0c3540562f08544a02316b4640861ca0030cac6fe4fff87e6165a329ca990ca5300e0d68c029fab013c08549ed85e20bcc4f64fcd8c2618441c64fb19f562f5c2bc8bdc9f5715f42bd8bd09f53184427c853e9f4b3e942a8855d13453e964d4855317a9309607d8c249f472f342ae89a080bf00dc02f4f93881e12a26b1c5010065319619983b50739017e0628c6500bd054e6b1820302a53cf6143856d051d37f606a819d03460a1c14784bd1bf91b3e2be863d0f121b3c39182a30b8214ba578c3bb008603241ef833115e2212c37391290d521c141aa847b07f52bc61dd8043019211c423a835515e20fea5fcc47108ea11dc5fc4d158be213cc68a86189b03360430c4f33897e1102798c16301313cae19285b69e4b075428d48ff91fe1ae46544f15853e313a109c33504251b5e0bf86d6822f05fc08b4f0385d609da0a9c1ff1e8d011602281529dff12ec45a4ef7892e125476bc4bf081a110276ac25704ba3802769c235010d3ae62b48e8189f2145273ac7790c3935fe1e58d7e9ce708bc31a4e6f8bc6175c2344e23875a18d270cc25d224137f62b686349b4f0c5c7114d999c720ee46cc4d818caa1dc26a4c4f90a2d1a966a48dfc8a8f098c35245438a8e174c2a14d7f879a18d26bec5ef0c7535e62b9809507b135de25986349533004c0028a989aeb15a428a4d73807a01841ab86a90cc135c627985088fe70b8c3f94111822604448644d6f956e02126b6c571209535ae30382cb0c4135a62b886349acf03e421541e7a3e2197c0f387169ab30a446ac4d6588963b5a6b1cf3304123dc26b0c1fd03fe385a6aec20302663a826adcdb7025e36826acc4f3188a17f48564d578c0a187a6aac6010c3d354e2cc8546815302a40f74d51886a18d26a7cd4f1f463e4c2918fa49a9f353c7ff85252001353e293852b20211e3631f87558eaa1e326a4c1fd1c31351625b86349a7f3ae46d082071d5134ee30086209a73080c0ff8f429a6713e42a247778ad61dda697c6650dd60de400380608ca7194c0f54153819205ec0ad849d106a054c6364d2d898210ea0fdc3fb03f61c12695c3dd076a0e741aa86e30de934a6820838a9a4f0fd41c54d25817e02d40d143a986760ea2636c0db02b6051a34dc60d0c85051616f82310d360514001800f18d91a6e34d86990d7219c43a180050105348e24e814a9a430604133909098db09546364d1f82ee037408e4d1d82fe465268dc3490bc9346600d8102980709740f74b2780a20db20b3c16718052a460be811c91f717d447d8a9115e60ba452a4a919a0a2ad247dc5f511f6251c1708ad506222d92540c3f306920eaa499c48509dd23ee2f988fa8e431bcc39048fb964e0b8c548486191f62a0443080f912652a0607a80fb116123ee44188fb01ee2a0268bc055024a009c0604d158ee61cec2844d138b1a344630486409a1b1034685c6130bc934262e0829c9a0f13d42844d058c1a340e18886449a0310542538b7308d116f62ab85bd0dd2142c2dc85c10c3241d414e45bd8d8e1de414e85bd0c311c1e26387070b7e16ec67dc563214a18ea5b8c6270b2a430a383c4c70e0e127a42bc5ef0c2d211e309845e906315ec414c4f516e2158a24fc4c7093d1fb627a87390dca158a3efc57909ee158a3e5c573012a093a3dacf631efa157c7c3426b84d600a40f987bb19821e4c3ef87ed0f6a1f2c42347df84d61eec66087930fbe1ec405c87b30b2e15e47f647df84d61eec6608793017201dc03a87df1f6a3f8c2cb88450abe3fb23efc26b0f7633043c980b90b2e00a40f987cb0fbe3fb23f7c7190ebd1f7e2bc87ea8f9707947c2479b9092154c3db426b8f76330440e826b0f4a154c40d426b8fea1eec6608793196a02e405b879b0c06182418f826b0fbe1fbc42c82ff0f9621423efc0b90aba1e7c3dc82ff0f661f2e2cc857b1fa909ae01481f3017201dc03a87ed10ae09ac17f8fb1109e16642af8fd48f371fd43dd8cc10fbe1fd43e5855d05c61e6a3e5c7930f7b188465b47bb8f761f2c3de468b8c121a2a413c8271052131c4184cf980ee01cc25b84aa99ef33dc73983b51cdd33de1db83b91e0533ce301862099e300a40f94cef85321792676c07700e617542574ceb8912188a3ddc2e50f751f7625d87dc8b8b1714674c6ff084933962b4863499c7130c1ea47d389621f4a3c9c793059d1f762b587dc8f770b8c3dd47df85c61f7a670c07100ea093c1258571197d330603880750502330266ec633049d1f2e17787ca99a312e42428b1499970fa4659c5890d6a4652624cc49038a072c3d64c498f36071c3ec47dd80ee01c41ea47d7838e1f5627a850a8fa701dc03984aa8f93157430c4793996a01dc038801700ea00a42f381f30f260cac193819900461f2465987cb0f3631240ea87bb1996071c3ec87dd042a1f5c31a84c3096e1f4c3ea83971d0208d47d447d78fae01d42b785690fa61f7c1fc82711f55332e03a8cd098930c9c195807519963122659c077064e008c19585e71966130431a82ef19960b8c3de4ccb802e00a4665857103b5336e1cb856299a3334466d82df1e62377c1018f4499b73cf476c82a11e55) (q (ReplayFast.packedGroup 6 0xfcc63752038ab6155c4d3445589a611528ffc57b1906215a22ac40908a947f61a88b8aa3f70b3431050a58e7642928fccd4d0e0546c6260843c8e43036c8d844a38ac61c8425151f78c1e17946b1c4ff1ac547d623b88cca2cf0d6c22047758aae1dd48b34e759cea142a84cc259019e42628f8c2910bf61c9a8f6c56b07b12bbe2038aeea3d716342d84e758dd239d247fc25511fd2bbe2fa8aeea2870d445c14c41890e2c5231fcc410c7d25ae2bd85590c76450c3ea495792ae0bbc4b5495792ae27ba8f4c4c3228d479e0968ef2917b131c26588bca3cb13d42b2486d838e21b28f1c5591321478627b85fd0af2477e0f2852ea3bb0fcc1a391788ed301643b451d98062107a89dca6d05d22d7a175c2eb22762962175c2e905d531e63008c78a3af0d4489751d58a2a014c0ea51d3971e11d445051d1974611c4453501ba036186a8e7c0eb024d473613885aaa38f105c2f2501187f215741389010a2c315ec8b051c587260d341e7471f8c421894302848e8e1b1c7c3868a52a387123c6aa51c187f22e6a8dfc04d02e546f62b191b58aee44528d7c5770c8146b62b48d48a34f15a428e505fa0be186a8cec17301a2026a810c4072041466e1fc91938af616a28c8c01b00620daa62bc5e909f2315a8c7cb970aaa266a769ced31159462623c847d114d461e82a845e9da711ec5e14bf984e24582367c5fb0d9d0a8e14885f505452fc65358ed314c911b68c3846d22ee22e45fc8bf0a30f2e4c5e1846f1745461609282bea30311fc4404a9787f2298a549c99307e64452546ca8d152e13145494a8d8996131c546517d892a10ea8bdca730aba257a8bbc47f08e6228a8b9c0af016e068a8b8c8a708ee2e8a4c3c073130d438682a899321c211a28b7c17301a2068a672c5e919c945ae19d83aaa2cf15ec6be4707872e1c1a8b2c3f9176d458e1fc8bd88eab132c23987551af910b62ea842d0c3d4586641878ea2bb15142a0915b87ea0e228aac4d30c7545460da81d4a29f15bc815514d86760eba860c40d2181025e0248096a28f15ac3d74bfd898e2ff2860c4872181451630885010bc945063078494a2770bbc5054c0589a630124b5c1c712d5409e8138616a27312cc207913780a6013c22043498ad20d2289ac5690b612b8e2b48993075e0fcc5718348a26715b45714c87990e341a897cd0719d333a43a0494f839607244a75013a026185a213c0f9084d44b6029836ea24f160c2fb863a95df0a443b38aeea24b0d44597512381a2025a890c0f71115447e25d84eea23b1144730511b824611a2881d1030e81255e0e48956a2331b843b8511788d63552389c61105891a4607c885e85d70bac4ed41358e261a4409a51158c021902886c6410aee158a47bd10d11ed346e2bb85b2868f0d1c68d4349806200741a4510f89ee160c2b1510d85de23a2792c5d509510d261a4833b1e49442e1b5851aa213012c04c510584d20932881c6ff085543f61a48502a1f3183432250f786a2416a87ac34107e20eaa877c4071b010f1e1e38634908f211c23350138ee61c7480950ed9a2a43ae17891aea1cb0b9c479506780ee405c21d843d067603fc01949178aae29ca176c91705d91cce05f831c89d313a43998616894b419c2524bfd89962ff281fd0e5207d2ba625f836315d1439e31487aea1cb0ba41718aeaa1c70b8c58250e1817e048a579c2e315e5437e016822895cb11e4572861c913b0ba444e50d385220a72866c4170065197607c865c96d70ba45b550cb85a6339a864c4c30f5d18f62fd82fb0c79430e017801d02112b9626187730e162b926c0c4f70be23602860c60508bd42fe37f874095bb0d2419d8514837f06fc0d885168fbf17c456e87de8eeb1dd43c450bb88f22f02530c5c3084d245e17882e9122d0bb648082ed14c142de1f98598a1671dcc30e509b89f2426a858c74d214b1d742d4509f8bee15f431d509d89ea333a663ccc70b5607f4297509b8c0614fa84ac57b0b062f4a434c0fb01f221a2827c47b209d127e203849ea12710642f2509189a63f42847c0cf2175423627a809f8ab6027a845c01d03b541fe1f985b295db09fc1294a5b94b60b8c1748aec94b729241708a5a9f573eac5ec50198af6406283dc1d30a351dd63ba878ea0ef1c9c3a74c938afa324a83ac183033941a63b986169217242c4785057816608a40168150a0a31804322446d88f211b45d5504f88da228a826d04d12230bc41718910a09b293c17388f89487290c487c2e305e2243a521c8f705ce2922485c2e905e20b8c48548f191e20bb417088ee91e323c41738a42a07f296481ac2e114893b4e23c847b111135e60c1819e9a2b23cc1738a4483f703340fd414584b205121a2c45b068925ce0bc897299430fcc6504a5d8a9a3452317c62f14b934be0668d2e9a570ccc6954c53819e314a64dc3e119352a160bf8a84861b097c18649bb87ea26ea3c2c2050f0926fe06a89be9a47010476947078af61c1a686c17b1a45337e2f58d0c99470fb46514835819220d23c0c0d10f01251606489448e87097c3a14737806e1cda632c3dd18c9335e2618d7899ab06140924cc9831a4782663c54b18891cb6062872c8a9301ac314806f19ae415466a806d1992469466391fb19be17642e885488fb70f2412087db206a026a81cc9930756103c19d8440a06b) (ReplayFast.packedGroup 6 0x142a358d0b10ac50e7e0298750843f14ac2928fdc843b1cec385850f053610a20a0c55f04b60fa41db81410462001c002839f043a1ae437c4141876e08c42af825b019e0fa40a080870cd61ac436e821f027a0e82931c1b903ed498603a807104961e6292fc17f08922b8a0a1c3e502853e4e2598f92a31b032c03146598bf219648c647f3892a10f23e7c7f30f9d465e23c91969903320430c525d80b2015c92dcf7b08a23e0a162c5e10ba60b1262fcc5f00c5496639d874d188a495e8f281c104220932663c4f30f0e1e243c5873b0e46196c6634bf98aba2fe292ac0cf11fd494e0de8228a4a314ec0fa4d2f87be34ba629c25b18a50c360bc830ca48f181492343d7812a0f5a672c62719c9348e0638d228f030c9c3c0524f896230320a7c4b7029d468e2b891a296eb12cc5ba524d81be3352499c4b91265357682a80228e93099c3a44ccb80de332a1e9c1ff1ab90f461e9863307a1492e13f80c0a493014482c8104a48f122430f524580a20daa921c5910181490618980c09df316742d84e1d9d7a38740968ef8a0db131c8364aed811a2bb291cc0bf0b3148c60398077095948ae08f82c4a44f3e24918521389f60d7c28a4145818e05128ead22b0a39206617c8a448f23206423f8790a0ff12dc83f45398a7217927aec6110a893c867a98f211eb9471e1d78022a34713f40e88516837f06fc1145093830641f283fccbd242a00ca7e7c2e314d12c3627e8b0c8697105c1a54fc19f5a2fc27d9c613238d1c361148250893f1c3424f4fad85c648ba26ac55516c10ec609f84d507610d261a4903e9e9f183c8494e87830e48cc0d14b0d8ad22c323a8c0770ea1342e3148d0a9d073a0c7d68e8704663d2a741cf4f045a08d47414f4f9cf208c479f4f218c723d6a685cf891a153a460578286829f053c9094d0b882a342a637c18902492dde0298514933f463c23c8bbd0aaa267a5a7d227050d151e2b4851688cb02d41434349833211942b4854706920a0474885b2869317a42b484c10c6a18a40ca818f07622d3c09f84d5004641fc1a4917889ab42ac26a823101492d3e3148569218a008c63785b0906b010c41a454788ca15a42f48547169e18d45bb828121ad2dde24b8b770ca204fc1d88fc104622b840524b778c5217442ed90c50046194482a845f08d92d3e5a7856923552d3e2b485b70a8e05940b6818f02b20cac1948b4f06422b0c8d1849716ee0a7c79041b38bc206cc8ea4f219e423ecc75e92391f9d2dde84281231c3a3c847c08fb31d7a3f3c77c812d16ed3a460e88229049d311e0c5907c958700b4561454788ca15a42f485b30a8e18d424b8651076213747e08233215602923a8c33b0065151e0b2816d031e130c2b484650b662d3c2b48c47092e352428b851d0b6e178427e9059065207d43a8812315763fa477c8f4f1c3a3e047488ebd1f9e04b410680c50a8d311e2b4832b0b6d1cd639a8c46a45f2bfc23c8af8a34f0ebc27d833b0a35454e177922ea2170b948a950b9943e0bbc53a4b0d803600c48854ae381b204622d9c28104a5119681f85e90ad2119426086350c5217642d98b0d15c6008c390c327045d16ce81f8465098205ac3904465a07e15a423285b30986469c026922a9e570a04114824c969f2fc41778fc08e6b0b8c17289e48b6715a42f486350bb208bc28d8b4f2171119681f8199009640fc2b484650b66130c1b58031235607522d9cb4f0ad217a431a822f1e56008a232c5690bd23ae42d981710c6a176c2e8849718e6194401780df08da1cd423245b39d7240fc2b48721098616cc8d5c2810b6d16ce2b485b28e4346ac02585690bd218d4314822f014a1c840ea809515c642e619380228e430fdc1908159035e161412e90b9017a0c9c1678035053e1c8285cc031005a18a483e90b9017e48fe8c580228b67012c2d942c1858a0b040c68124a47b103424a523b8bb618d291cc25f0e430b7c39052378bd235122d9c09b01a616ca437c2df10dd1d463a882be9a8b18a46a25215883a12dc90a84a90756053c820414d829a12a280ecd1b20393afe83f8992917f22fc75f51778c223e242f24e0f8072018269cce0f1bba34e47975171a2ee45c258cca7f05c62c6291ac2c501d61792919c0b3063516ce91385b2a463184c8494f89852a3e22917c2e31401489e05a859ca41b105490a4fc1a41a3b4a707d2271c1d3e2614b80329c573f0471582031f1141e683c8022a45b3b4c8c4d189114211fc5c9501b8bde406a546ca8d14d539ce1698e72a4570dac27d85169da73b4c5ce5229831a0c6a913c20903fa37c2912ce1f1f7e080c7c252238982405c01980ff0879263e171898ea4432c248e9c2e314e93bf65b482e914ed231646282e917e1389e23c8aa8918b2d9c5ab847916b922fe77e812d1c4d22f645e88c509a622fa827d04f23a5231e46384c51185383e7b68d391c1d487e14c833e82130144084521d812a338a90cc6072431486e25e87ae95e7038c07285e492f32bcc2ae8978a4330a5c1605217830e0c6a908d2111eda081c70743d789860f5a90ac4b7094d484e20e84a8931b0b8c4c6497985c625e2908c205041e37c244ed1651701222e44e888aa41f12f431a489996ae11bc5ab847d11314836507847d10f148261089208a41708d402f52098726159a903c3390719481627a856298df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c4033802b002e01d403987b30f8a32d403f8abb022236bc6c28db51b8636fc24e83eb066a01ec1ce814987660ee41b68dbc80f7097c24e82df0df21bdc0ef86b90d321a04686814900f6003c3a14217819244aa088c7c5196a01fc28f8071004e01d403981111b36375470682df04be085c373913d21b2316c56d8de702b2056c8f98daa842f01dc93e8e3a8223180c28f80770056005c03a807307d611440888dd11c120b7c12f821706fe0cc4717836f0f2a27148608826842f01cc03b8dd100ea38240388d970dce44f486c8c5b15b6378c0ac872f0735044628f807100e61cf437390d9042e04446c382df01ba343210bc73d0dd61acc821845107d605f403a80731b96037424e8d1f0ce60bfc27041118a3e1cf489483eb02fa019c039825f00fa44c40648dd280ff147c03b807100ce01d40398d911c4a37347028dbb1c5201f60bb80dd066a0f94228849d150a1cf41d186e70dd643646a690431a1a051c1ce8119042e086403e807f02211f166b587c50fc61fd43ccc0170052076c03a807305f220343e687990f451f8e00b802903b601d4039884310161ee43f1879983921e623e2c0170052076c3e287c18f821e823e2c07500e2377c057820b112a38423e0c2e10f451ece3f08841002e01d40148073100e1edc0ed81c91bbe1e666e382df1bb11a2e3e0868b100a34ec3e2868b015e01c400b80750052076c147824b0f6637647008c4904161e62402ccc310811f063e08d3b10a201dc03a8e031c3620142af8e20900b1f0469d8d8d10811f063d688930f821f1616587928ce701d40398dcb1b6a383439e86731a191f0603a89410f8201cc6e58dcf0a3e0a7c1578db501ba2a1470647c1815e005c0148da70a86163414781db0f6701c403a824b0f8a1ecc2ac883f0f8208543fd47b38f66498410a87a08f8b1f1442782151009373e05b83169b4f00a487d49418052369c87d807500ee38240398dd10a3e02bc0338df70a8609740d6858d1c7605ec1f586df040a250470a4da780ee01c46cb80c91c71224e42088931b1b1634661ccc310a9224e01490fb0a85207e6c68dd9046a38023d6c7ad1126207a6cac0b7215d224e301862100e202bc00b80750052369c6b581db1bc23654449824a9b2b01c46ca80751c0e08cc74887990416384a6d3c51f0f2600a40f98df5002e426c03a8e070402369c89f8e189b4f01d470381ad00e6373c0388d95016e08cc3a18da68f5b4a543d6854f0f491eb600b802925261eb294cc8410a9e1eda94bce370a4a37d294ac7b1002e00a4949c1f51bea080484dc1db1bc138ce03a8e0700ee38cc71b855f10a2426c4224bf98af62fe2948cb7307a94a3e2b78514a51b15b43d7527589823392813d0271a0d20c61ec83d5069a0e4c41843a5874a129a596c571165941ee2b8836720f5233612880d3013122362f488cc90ff0d44683485d90fe223407d885c9da733043dd4c5181b205fc08c490182b2477a466c24303ad18c631888cd08fa11fc09985e70bd63144169890103322e4a480c631119a11f42f5890101ea2992480c5eb1235233609985e70bd6233493a8ed2919b240446652758bce0664921c2d318a118c631885e7115918c623585eb0c6246224e5c9cb028518c631884eea15b42b428449018bce11f407c80f71201489e12b81eaa3bf03240a183b71add443606691daa20b06c41cf4939a4861d5a466c5e70bd62a2445c80f51271231e49c80f9120122f645e88c71199425e067909689470e5c25150319a4e11a2803c5fd23bd3fe60c19082842308448824ff7811a094a4c0c5eb13013e5659790688dcb13d41cb8d070e721b9488647e780361f9a7c7c5710a2d3dd625f836108753dc691380329cff163489a46a59cfe1a946f44e7f9cfe080c0ff8f4c9cff3cdc1048f7482833e3c7ca8f71028239fa7cdc0cb041e169c93a4d778bd618a46bb4d7d898e35f2501ca0313ae07244a64f99a47e0cec0114f8d8bde321a640ccd1097212145a8c051087515962bd85648d4f17d43e446a18d4e45d435086bf16a130c607080e5095130be2608440985b0fb48184a3b818a018a4e8c6450b2927269208644938f12fc22149c58916187a4e1c9c11f323fdc2959006938327047c685231f35270629385251ff115462a88c2f138a27442a589c88b5b32042d64551985a271c4e18551138127de6188a3b038a27da618c1c9038e27524e3c54d0aae271a616c5550ab615746164c2fa51a30c42a98c2ea51b153c2ac8c3499e333c4060528b80760182944cac302054a1e0fc81f5056606e2942c02d02054a0e01b8082a503037408c527f81ba051a8f7c1bd044d09d68f78274a4fb0cd41f2837aa4f700dc03052798bea17cc5645277803249da84bc25b212e314a93bc02f06d9487e018802f243d43c6036825521e149d612a827aa2df15c428a4c93836e07ca637c18522dd1d860738c6e801b003400986de84e715f4649855304e61d8231dc56d0499160625884a8899f1604267863aa4e7037c093418d831a04a2938c4b3181949be1ee83fca4db1814243861ea4d713e48d68eb92102014c8ae81f103a949a627f83850a89499e2ef84a8a4cb18a425b87ae826b04d421550a58af642943ea52578b521fbc28450b18af6321c90283b50b5142661f0818121311e2e377878a9fbb13d437486f324ae) (ReplayFast.packedGroup 6 0x1e7e06685e70bd632ec396867505a631cc3cf4371819a17a42f385eb00a60dc41d98cbb0e5a19d416981090f3f1b4c368812d07fa32c41ed83028f37179c1698c768f2f0a043cb479985a634d23cbc5e705a634f23c9c04902151e36028810a8e530a04394473d8502090c394c5e721951be61da926e8def19cc14085e705a617a48148ce7005e00642f5836f1a6a32b46a346f592e634c2369c5e705a6325a352c0cd08022ca4030468b96da0ff2339c2810bce490a317c031003a18ba32bc01106f116762ce8f511f0a07fc70f459d8b3a081c1008ddc8b3b3cbc1068df089c3218c49a80f911f9114e9089224863b21a48908902850f08041038dea80ff34fc03f8dad04063ac203fc07f040a367a087c6a5063a043c14386a5063a043c6ed43a385f62bd21cdc95d129e265218ec6a5041608341008dee850f08146eb421796c20b8458141419842294a088c0af00e201d4147824e803f0fe42754017803e207400b855d0f4901f63fc87f7072e200a00fc0b7015e007c76981a280cf01c403a8872803f007c76987c1002e156c3ec82e91019007e76980b7015e06742b484bd0bd2412c05b80af033a005c30a8348802f32dc00f802b004e005c0148d2900ce02bc05b807d034501fe103820f1d5101f66b5879319e5019e00f80b90056019c923838880f715cc815406788a6066403f401f80f6009405b8cb70bce044400f8dfd19c1007e0a0801f022202bc143820d041e01dc0388067002e01d4014807303aa01f47a18f491e2e3d1c73b8f3b03ea0ac415683e5066a031428f8edb1e8a0dec0bb825f0cad050608887c0803f007c08882cc80fb02bc00b8029050e0754087401f803e02dc05c80af19e2044403b807100ce009c03a80731a7633cc310860519da04ac2ce8141040e3d8c7c18ee31efa39f478d8f7b1f0e148c03e4141816e0c743d1879f0f721e843d587a905ee4242088cd6b0f2633cc135410f840e083c1068f2c80ff1e5c17887e080f701ec03f8373021e00a40fa807f0172165c40d8141022237fa0a0c075042e01dc4e0807100e6149429181411e39085e10b85250a463d9a10bcfbb0a4e3daa088c5271c6d01fe03f807b0bd202dc03b81111ad6055c6fe411180fe043c10b8453021e2124428802903ea01d466088070f8e08540884217815e0a3c6b583a2821f01fc03d80af021e085c1478d6b196d085e03d8017005246b40ea807b00fe043c6608453198213e47ae86110bd202e405b802b0c420ab491f8dfc821f01c403a810f0ad246b41278cc4821f01d410b810f10a21edc42a88070f8e09c410a8e00821f005c0148d6b03aa0e6c3df407f80f601fc05c80b7003e02bc6788d330a86180c304810f0b31044670385271bd901fe135807b0172114c8fd860100fe16740888e3288a71f84174881087471e6c42a439b80e201d410cc81f043236241168d8e843308c41198dda822302e42ce802903ee4a5c2938110842f01c403a8571049d05262eb9014821f201c7698cb880f7085c0a4807b0f5a086494c85270c6e0a7c038801700ea00a40398d3b03ea076c6eb8ded1b92362c0d58233021e37cc18686d30e85043e31b82af021e36ca10cc849100235ac10c4217829201ec05b8217109221344008d6b0636203c17c8017005207d43d881db1be608046ef4217829201ec3d68527042e153c3db80b7005235ac18d81f50f721e843cc8df2842f02dc014884110861fec6b5831b101a0be40fa8df2829301ec3d68149042e044210cc2e1101d044601481f7017202dc03a80731bda3724088859b063e37cc76982df0fe21f9417d880a822300a40fb80771bee01d40888dff0a4621120a4c149042f149c40d4149805207dc05b80270292048c6d94149805207dc31b810f9bf601cc6e4817700ee37dc19a83e508a21274270872922520de203fc02903ee02dc013807f0c02182c424812b105a149c6d984511bf501fe01481f7016e0c7c03f87eb108a214c401852705fe37ca03fccb5005207dc05c80750b3a01fc08781110a4e1fa442682ff100104466f6855f1bfd043e702855f1c5901fe01481f700ee38946df8df713820a843f4407b816e1a2c03d807f0c220c7a03fc68b00fe043c03d8d950221043e05c8d5280ff086403f810f00f60bd434587ad016e05242ef8469063e085c6b5831a842f147c03b807100ce01d40398859106e2144416844b08a6114471d8d9b1baa38341f283350abe0e5c0bb8e43104614cc3ee8dfb107a097410b878c8293151403d868b0291086603d82f50d1601dc0398795043212bc67c85d50bbe10542a28d950c422164416883d104a1e5c61287e0843301dc03984b1095a17542ef8545029336543de41118c42201203fc07b00ee01d4039807f1b9638246da8e0d093a052203fc07f00f602dc0138111024601dc1578e1a82231a2c03d81490f5a02dc0138111072e08640958611055e188442842198432052605b8027024601dc0398611055e0ae47ae85df095e188441b41118f5a0cd41f2807b0d16147c088833507ca147c05b802700e6086409581490d5e46dc1bd4219866a0f9428f80b700e611141bf86ed21520c7c0a4c29f0572300c6e4849d1bf501fe28f87ad00ee01cc6d78dc31b7e12741f5833500fe04461ce89050de901fe03b8dbf00e236140158017029101ee34587ad00ee)) (q (ReplayFast.packedGroup 6 0x14f40738e4902f201ac07580e9019600bc0568e6118d2319c1f58e590a6e349a0ecc1d90a7b099472e43e98452393a0ecce6501ce39240bc82bd1c9a01ac06581d90dbe02b489886b322520fa4222853d1946396229ec44501ce39240bc845d1cc2397c31c8c9b1cb90fa60738e4900d6032c0bc82bd1c9a1b7c8ca90a9005e0fa4295838d1cb10fa615e8e4d005a01741148e4f18060a7c09441d980ba076430786110251076628f8e6501ce39240bc82f5057a393407580e9019600640168c6918ce179427c82291c9e06b416f83e90e8608ac36f86f703b2392c0e38e610c8618e45a243e980d6032c06b86b7227a1a64863814b07da0fa424c8e5920aa396a15ec73d05790c7e29a853d0bc90af601681f281971f1c01681f30f8e0af473282670195047636d811c857b1f1c06b802d0f6e0fd41f98e591cc2396c18f81f7053e0af4723845121fe1b6e8228142857b00b43e3831f03ee31a463380eb057a0ae472a92530db50c7e3db85930a3e0fcc72d8e6107ea39643e380d7005a01741148e4f04be395418f8cc9053e2a1472347b78f8e0084013802d00ba03041148e4f04be39543db87a88a7314cc29c47c79c9a097486f8e4e8f470174092474b8542394c49f8e548e9305fc73046db84be393a355c3e304ce44c2346c20323190c36036822d2291017672e87a300b907b636883fa80bb397413281ed00ba39340ba8183030e360c7248e5500d6098c137920084cb03346c141ed9b06147c0f68e5900ba39340ba80bf04ca0e2c5b983391cb6395c037803d04de1362132c05d1c9a098c0c38e5483db07b4132426f840e398a0f6ce5d07be01747268183030e360c7248e611caa0334228813a823718cc2db405d830a0172065c7291ca9017608d8e651c8e360c02e80ca8237391c0f681f324a20a7c72c8e530306061c7248c631cc2395408d90fe83db360c73081af1c9600ec0db8e4f00da07b40ba81871caa097c72e80cd07c2136208dc6870d1e44f48db811b034e06bc0db8e4b1c9e1d0c115822d194a394208dc1f524a2147c72c83eb0fc1032e0c38e551cc2060c72486ab03ea07cc08d851f053e399434983ef04ce1a343a5826f0d6a032c18646ab830e39540c18e4903da06dc4378e4e83db360c3558e471ca61f1c0f646ab8db60a7c6c186ab00ba39940f68183035e329c6318e6124a2147c72c90ff08a20fac84446db83e606bc0f68d828d57398c6c1817518d2319c106820f1cc2392c7298e51210a0ac415682a9053e0acc7238e55030632947248c63046e1a4c72786870d1a0b7c86c826f1a1a052c6908e5b09324774732411b83ea494472c81f3053e147c0ba8e6107d61cf472384510fc2411408d41ed9c960834731405d9cc61b7c0f6805d1c9907b6292820703da09960c28e4683db09940ba8183030e39247308e5500d60a840f687fd0d561abc06591cb0db60c363a48e5080bb061c72a8e610c72394c2bb830d0c8e01744d547e188a20df2186c1871caa099c730863907de060c724806b02ea02b434091cb0db61f842c4851f03f232bc14f830d1c9d1f862cf90371ca2169472e47dd992601b4727474b81ba01ac0ba874a8fb30a7c0f9430587ea0c123e6c0d51ca11f1e15890848f8b035418141ef87ea165a007c17d054202a4898915f22ea003c0f740a98012002c05447c183de42d468f47bf8b4a423a3dece470f730ae472a47b79b06398c061803b041a018c33380d50d82394412a822d04ee169c72e47b38f4639723d8c1231c8d04ae222845102551eb60bf817b1c8e28b4724466da19e1ca433f866d1cb21eae28f837c8f53394c8d08e4a8f4b149c73147a387c239823d0c33f18b91e7e72982b11c8d1e6e2988d8304121e6601d8784825704ac7234797830e37f23c2c0cd00c5033e06785a708011cf61588e528e530ab472946f780da2a8a37ac3df1cb91bc60678e5c8dbf0f8c72e45a38b46149410286c300da002c7278785045642aa361c2570dbe45240d381ad0456089c72746bf8d7e1b0c3788c528d871b0c378c20f1b051b0e35f825b0b4a033c78146bf8a46096c2d280cf07be1afc35d86c322521bc4368837d0b1210042658e608da71034818469788fa11fc5fa467388b6115c2f2463185c627ea317c62f046608b4736462f9cce08c476d43ff863a22ea1b8c61308c50a0e141837111d203e4471437181ea03dc4ef428390f6216c07d8876829b12dc0a64261990a3b0a11cc2391d920ee472e423987760ed472d40558ce6179c14082d306e208e403886f70bce17ac14182810e521b4c6878055196209840d081a30c6205640b181871a823334698849105be111434b42618b3e04b469e80cd04c10156687807100aa0c0c0c283db033a04940ac8163127234f4666831b019a036c37a426189c6350c1f082610cbe1c0431783b307fd09866a1817f01b201b4342871715c61b5c12f825d04c2497469b8d311a960fd4648472982d61e4a317c5e90bd6476c1b48d3486e30a043cd837105060a04115873702b2179c2f582d3020e18bc36943718f2e03341b8803b0bce0a0c140822b05a61e6c39480830cde45a4031820d1a8d1ca62f382d30bd605640ce81070da604b40c28cb08c5f056c83a8ccc86e31cf4140879b0f2e1cf439482370c5e17a465f86f705060a04115859f06e21e7c1dd85e70f31) (ReplayFast.packedGroup 6 0xe7c725800900020a7c0098e47016a099472880a90cbe1a145488445157e396487f8e608153360c104805d8006030c031405780061f34010806d1c9e000c29880030186360c02b86670d82398c10785a705b609da02bc0571b0500860098e4702fa000c0618d830e2e197c13280211ca2395c02bca3f1cc500860098e4702fa360c00180c3016202bc0068c6918ce09947288e5305520acc0108e4b0076082426c4021835e1e82007c29f0026391c72a817d0006030c05a8d830a6203547288203001e008472b8abf1cb2015c000800b12a61a32010c03d0226136432f800b21ba07a2007c0030026391c72a80c3001a017422286130276003c724851f02a241f425b8d008027000c06a814b00263964730845d1cbe360c72880cb1c9a02a43828e5d07c2139401040138296111408e865f219e39440658e4d04ae360c10190dd001a39741ef8379002607a414f8322823b003402e81231ca2032c726814b088a0a7c73082571b06080c00183eb0a621e140ec800715421aba02cc0030186360c02c8e5c8197003402e873d024501663e180010f09000e02c80cb0296016400180cb8e92391a001ce5d0f66032c72c80031c9a0af46c1845d1cbe398427280a90e0a008202cc7b30196396402c82bd0006393412b8d8304061bc402e811d1c9e04ac72b803d09b201bc72d83f118fd04ae0658e590672047472780750196396402c805d018239743d980cb1cb2360c15e80031c9a080c37883f507e2399472d85a500de04ac1c6851f0d8504ae6c182bd0de2000c7268257019639641f88e5b0406398464f86bb1cba0fd473285a504f60c8402e84450256395411086370635088622282bd0006393412b86f11b061ecc0658e5907e2396c03786810db2080c72e83f51cca16948a4822b1cc204747278c6918ce326c72f845708b647ba095c2bd0006393412b86f11b061ecc0658e5907e2396c03786810db2080c7308c9f0d7639741fa8e650b4a09ec190863909be138c692411d9cba1ecc0658e59057a000c72682571b06080c378805d00da06b437b8ca92262147c35c86b522d2044c72b833916e6349c72d8e650abe169484b82210b0e0c8417c877f1ca9044e01e878481db0a7c006805d02261ec2065ce5d057a000c72682571b06080c37883df0f4a194a02bc717226213643e1865f22ea0014032811503d1000e72e8057057a09a46c1805d1cc6005c10780c105ba03b472c86bf1cca04ac1f981f71cc2396c14f80cb0f3e114408e8143000609ba16ecd831cc60af42d3820f04d20b7472c853b0b6a269a16ec51f07b6360c15e85a7041e1bc402e86bf1cca0fcc72d88d90dda44a43608705019e138c0d183211f3609f472782db8456088a15ec2651ca109be8db86690f09099602e8c6918ce4004729420b86720d0472b86f91cb5052e00687a282730f7c3b6412b9cca0fcc72d8e61066a01bc0d3826507b6003402e81e1035e06dc7258e4f04aa08b409c830d232a44c447f85a70d7244a462a837906f61584095844f089a11444c48e4705ba1ee209cc0cb0f5903b672885a70de20fd41f88e651cb607d40d781b71c96393c10586bc819705fc0c087bc8153080c12b86f1001a01748b4917500ca076463e829f024500860678e62801b02a472c86f51cc200b40068e4d0fb2003472680211c8e05fc0548e5908a2032c06b853d22be01b4076400d801a39440108e4702fe02a472c84510196035c02e853d0272457c14f874a827300b403683e8801b360c37880211c8e05fc0548e5908a2032c10187a5027200341bf40eda34a393a054c0ed1c9a008472380a91ca60a8472a83270042391c05482a11caa0a7c02e831681db052c054c0211c8e032c06b802f01520f6c1f88e611cb639740bf806f04ca457c222838d015239840108e4707b605fc72e826501ae032c1f88e5b00de457c34086d1232a1ad41fa8e650a3e398c2d0840109961622054ce5d1cc20994017838b0a3e0e2420c84450042391c06580d718d2319c0bf83e122be01ac0548e491c9a03b418f41d984061a3400281e8829700b43ec40ad84de360a010c0e71c920764013802100ba02b40608531029639943e28e510b4a0f8c16d80c3057a39340738e4900d61b0c1828e59015a00bc41c43058296399416d80270042017405680c1057a393406580c3185a360a0a5c2db004e008402e80ad0182030c0a58e55057a39340738e4900d603ac065802f005a39840bd86b71cb60f9c64f91950d7642a41148e4f0dee1a7c28f829f0b2e0c5c2cf832120c609ec72840ad815a0b6e15e8e4d029639546c182031ca624dc72840ada1be393c0738e4901d602b472c83f107ea39842578e5b1cca12742af89b8815b0af4726853d21be393c1ed80e71c9201ac06580d7060a39941f98e611cb605ec056869905b63432182c3db01ce3924065852b0dee07660bd8e608297039c72480d7005a0764359869902960fcc36d8e6082971acc34c81d90a7a039c72482bd1c9a03ac074802d18d2319c182851f0a6e396473186df07d205e406580d7005e0b7c37b814b07ca12648bc8e5a8dbf081c6c14305805e076429e80e71c9201ac0658179057a393418291950d72035c01682291c9e06b44b982f30e851b6e72d8d0d05be0fa235bd179075612d425443059cc20fac1f38e591cb6328418246b383b2))) (q (q (ReplayFast.packedGroup 6 0xa3606a83290519200e24484ee90033f543c6851a8097012c0ed47ff886e041a3fec53b156e273a3acc06b0eb11fee22486c28ff3301461447f1898e13145d647eb876a158a3f4c54d0be2409a3f2c2ef22fd1f8e2a88fe8843f3fb410f8f848fc327b448982e511d51efe1f187be8fbb01b412a91308fb311148b88bc308ea22b2063c589018d1f361a8910302551f1e8b88baa8f8b0fcc1d447c387e60eaa1d1c3a316151ef60c389468f6f1edc53747b99242155446d47b78aaa257a1ffcda502623a6a18ec31d07fe24ec07a8a8a821700bc00e810a8f6726442ad8b5e8f63103460847ad8f5a231c07b80f515111eb645c886701f622223d4c28f049514de48b8a7484c7105429b84a684bf098c12f8f628a6f105429b8c0c8f4b1054938860b0efe289c3bbd0f508d1173e2eb85cf0bba178c92947298bd61dda2c3c5f70b0d05e60168728828b05e40a245cb840632720ecc5cb03b114ee1ef884a81db183c07641ef8a7607ba3d1c4bf22cd0ec686b83b0874b12c41d247a1818a49ea31dc2810c751e7e01b8a3a8f3b183c934479b825e497a2d9c56d0b651dfe25987fe83d305ac0f4415582c205523b6c60b12d91dae2068c808e97189c2e885d90b2a15141fa85988e9315b47954743852e48d239ec56d0e191ca600c921488ab17e422a46f98982419a37bc29522890d0e19c834308811bd65d08bbb09962eba378c67707a91bb60688f308dbf013c83746db8206041c0288b748d8705dc94040078486001a35fc23125051af6026833b078a0db235dc1810c7232ca0ecc5d30bc217640ec46b9820203fc6b145a389e6153423785a28d6f0d4423c8f948d6b196c0db46b3890e1382357c56d13011a860fa8ca709fa145a34fc1150cb11a363138980883315b414084190b6519fe3018d33210a35222d1c5a320b519c62f991968cdb12d48a3465985fe0a4c32c46538afa331c84f462f990618622dac677060d16be27990068b4742fc28445898b1230d42c18c3a8b1315ec2be8c32818f30e461f8579187901060fe81a9046a031c02086a08b0f13dc2c1852e8ac3413c8e88b928a7b12fc21d42b3886e0aca143c2870c5e39aa29bca2708c114c606a81a28a57276c17189f88a17154c8f044e1881a2c5421d805106da0ce422f44df8ebe1c8c803445b87be0ff2226c0f9144910660eb81db0ada46e21f4c47d11510f96171898a873f0b8c4c2437f960e0dee1718a7286c716bc31a4341815a140c8308d18861b49044a343058c120b762c9864085b738c41db8e2e857b33dc78042b380a2430c1b7428780f218bc76c82351dd909ee06480371ade236213bca6d04df298c1a88a6484cb138413280f701f62212132c8b301ea2a0a04ec0d1013909762bd91e4844f1824322422185ee0bfc5b4420d8f0a0f7c515420b809e012c0b940e581ca43320f5c56d1aed0556070815483d303440f3c049013107664bb838c836f0fe42d4417d8e761b14684850a8297052c7d38f6103fe39120a5c2871bfe083479c413b8ada46aa095c3510a1104761b18f3281db13fc1c2853e81a73f4c7da82df1e45032e2b9825281630c444a340ad805e0074081400380063a2473d822d1d0902ae0cf80d5065902a670e80a91d3204cc6dc40a9826204bc6d140a38baa178c161405d8312428202cc2810659015e2a584f324ad00ee12e86f6804315c428d4013898245f2007c5c716f100361728a4e801715cc90e400987c2060438b400781a6012c04d902b11a100161f080c9076e12740a3869d0d32077c338839d000e0212001c0031f5e08cc7a64003846a08c47a040018002000c06a8e5104b2395412a8e4f04b6399412b8e4d0156004c72380051cb2002432f911d0cd9002600180d51ca2000412c8e5504ae39343cd87a8800b000412c8e5504aa393c12d8e6504ae3934394867e80031ecc0028e4d0002394c156876a800b000472983271b06001472581a90006030c00080ad0012197c86e81e9053e002c0f580131c8e003c62781e702ee3922005c0051c9606a405680090cbe43740f48e530002000c06180ed0e2e0c9c0054009800a392c6c1803b015a0172002c0ad000602c46c1800d0a62008432f81131cae0014854800900da01bc72791051cb5002600180131c8e030c68e8e60800b02b400180131c8e002429880210cbe001438080d51ca2030c0f581e90a3e03b408a80591cc639642d185a70416349c73240059b0600143c240218002004c72380091ca60c9c0568003018600346348c6721ba002c38b80ed02ee07a434f8e49034e393c64a822702ca08fc31a400b80d6002c7248f1503d100260008009064e394a004c0ad0002004c723800f0e9202b40048002801f004c72380030186360c03580a31c923c545144009818644046c1400180061f3400180c31b06004c7238e5502fa002489891750e2e197c0008e4d05420762000c0011b06003c01d90851c95003e00080131c8e39540be80030186002438b865f210a02a47254009800239540098e47000602c4006806d00de002c7278e5b0012392c0d8839f1cae0084007865f21ba015c8428e4c80af0a840f440219b06080c0f98e4c801f000c6c181130a61002600080131c8e39546c1820900123934150879c80131f74000ce55001e393401080571cae00340368e4f036e01bc72d80030162) (ReplayFast.packedGroup 6 0xd4e4fc82ef148904f609e85e7002a189c03d8353077b0b8c87243538c4e179c03d834f921a0b661788a44827b1b8c40e813c85af2c042ab8b06827b40fc00a813d23a6005481f813d05c629a417382e305ca005420389db11e615cc04a819915ca29aa09ecb0915fa101c52282ef05e227e44868573012a2b940cc8afe80bb15cc04a8250802b113c371801500ba0b64549836906a6341409e83bd176a13d4300899d06a2179c3138acb069e2ecc16b854f03ca35c4201873924c61b847c590070abe494c7b243bd86a21c3c1de8d6b15a50ef620382d717a247ac2b682e514350d4e5d88b011792101c1cb8d131a0a2f1c56784f706a50b6626682d914b50d4e14985fd0e4e1d3c8de42d9802a0b6489d434fa3d615b429e42d9827a16ac38789e885af13cc14985fd222e171209ecafd0e1e2c1200ac44f00ba0fa416b8d13099200545c88bb9176613cc2a685f10d6e2ebc0cc891d0f9a229200ac4c905b22e745cb854d0be200541729133141d00563e78b9909ea0e5c40b8815064215dc2c88741240a264c1a783530e9e1d4c38c87230df63114296852f03521b94204840b171e005418691b7050a0de442683eb077a128c09e87471f8d0b66203856317b62f5427a82d90b4615dc290869b22662b5c50f829320ee334a2d1c4f5072e48143a78d0515ae0a4c2fe872685b313d420383511a0e0b6439c85ed0c1a19541498ad68ac7159c20383510b461d048eb82d90aee11bc306860b0ac62e922d1c35117a213cc2f885a3215a2e9c14980b115a5159e2ad854d1345158e1a884f30be2168c85682930eae2b22264cbb1172a2f242648bc70b1a1b62264c397080e2f3427b85f10ac615dc34d8acf05261a543798567042a13222b1c3970ac61d3c682872705262b3a36cc2e5099344cc50b42d787d216ac1f4805d0db21324689835105c22d9c5b18b610fd2153444c82d70e830e5c41446d989260fa602e8b0115f22bf45848b0507d2344c58143e986a2168c2a68afb0c160b6202ec44f00ba0fa436c8fce8dcb1c9c1498d05158d1b6602e86d90dca1c3c35183e88e3747045c9470f872e0d446aa846b14a61c3c37991b524091b9602e83e905c629c236cc05d051e0fa65828b0115f22bf458383e9094315644bd43e986a20e5c8da882880bb113c02e86e285b30e5c1a883e880bb0b647e7836900ba0b6414782e3103a0d4430486e514e10fa68d7882885b32c145808afd160e2c241cb8351080e155c41491d70aee1f1a02ec5510e360fa41a8805d176e2f645ef8bd3072e168c4148ba905af15dc3ab405d86a201745dc8a5d176501761a882d9080e01745e88bd523ae11e41738bbd0332248202ec40706a218dc41e82d71e4e128402e8f0485b30b641708b5b05c22d8c1cb86d887d32ec45e48bcd17962f1c1cb83e90fbd1c6e5828b0115fa2c1c581839706a21b662bc882889431d0437f87390e36101c52984a1085211240bf879b0d1e1b6464d8ff08ffb00b48ec47d9a24a42ca3e3caf908de1d5c57d42d789e635c416b873885b30b845b042d785b20b5c32a8fef0be217f41888ad68ebf2c045848aa515fe17d435b46e395f21a8e1718a648c930b941708a0a899b133457b45ab85c22d6a29ec2e5142514ce4168b00899b0b845aa44c985c22d5a249c2e116bd113e57b835785c6298a15ccb01051f0b8c536426d973a47f45e642018fb21f1a0f1c4930c1630345168d00839f027c4bd41cd8962044e23584ee81e7060c0b0819c80870d6c29e403b808601a41f089cf07760324337866b0cea44a435186e3026e1b74368811300761ff409c8331089e219c1fd83fd06ae1314266854b09e60e7438b857f039e16ac3ae875f0e761c2c3918c45188614bc0d4864903c603cc0e641cf8afe167c28f825704b2095429787450e16310c63681cf1e163ffc78941cf839e08046578fa084033ffc8d28f96839f3edc7b48f1f057228b201dc7cf0226273c33a86d10cd61b7433786e30d4603241dd83e100860d3403c8f071ff6005c1fd83fd0b42169c7fe8fc301aa0614060820107e63e441e88ff5039e28341998c651eae0d5c26482370a96156401d8fb882270eec06489cf0cde45a433a86d110e619ac0bf806907c21c5c1f08e3507fa044c2cf826d1fb640dc7e1420187c20d347fd83fd0b42169c7fe8fc301aa167c147828b065618947d2881d0a6645ba0e7c1a90a0e08040e7479786521e5a439c4510ff921be06a828e90d3037c09242db85b6364a3c4d1f10f111b2e36590d290cf0cc41aa4863a35e06da42dcf5b1c7e07fc7cf46cf83ca154c36747cd88fa03dc3e648599d5236840ff8ea090ab03dc74b485389662caa428d1e71d6d213e6d981fd1b610a1e0ff8ee0843308647418131050d21361ef8378909315c44c040cb812a032a422c0a100c1210e21b8108908312e4277483f841237e241ec4f30a96142241cc051237d20de4d48bd50a9e2f32416c2e5142d209e57b83f9160d146630f85d30a31209626084428fd71fac2d441af89fa06bc28b4823876e1cb240fc2e313f9207640e92031f462f2a40ecbdf1f4615644d4481b85c6299a1f6c3ed06f920362aa880c810f0f741db83fb16da021a408cfb31ee1203e22584491f8920365a482e31539202e8d2824e900f18a42f28805883a106c01942bd99ee0af473883bb1e11)) (q (ReplayFast.packedGroup 6 0xe567478fe107723f62014d03f00520dee82883271a75084e447803b85c62202014d03f002a13042f5803b03360dec0cc8029081a10bc10085d5032a191432087bb064e15342c987e283bb000c295402989c2005481f803b06f603fc0cc8101098217ac0cd83b30c4e18d40ac89d30052183430586090f7649cc24a8201002615449038f111e5239047fd8e9506b60f0c03580dd018a00dc0199005010a069c1094029802a40fc01d837b03ba00a4682839508c500a600a903f00760dec0ee85eb032a03fc01441dd8c4e00542f5903f00760dec08084c1033607744e9819509c2066431a84950402004c1e184ad1a0a42ac32286410f760a342a68e830b26287c5088a13142a154493c84e889c3005481f803b06f613042f5819b12a900a63058d050c8a00a4189839086f7189c26085eb0c6a261c0cc84e1185e0dec1e683c30c1605cc9068195031e424c63085e520c2030416ec60b05b9138631384c10bd618d40cc840f0826110c1e68ef71049110e849817286f713043f9403b8c4e005426085eb0c6a00ec2ba43458dca257a14cc4c1166a10f422184130822424c370403b8df20054384810100761754306860b0c1249cc24a8201002615448048f110fce0dec80281e91d2a0edc44f8b7f022a2b1201dc0150e1208ac37c903f068a1034208842f086208040f48299032a19142a6864122b6164c2a88ff320123a5401d900c868b005438486f9207e130437984e1207e341481f818f032a005407f85eb072200a214cc7f505c61f42014c62708d231d41a286730b4600a414c46f38c4e125468286f28e131be400a84c10e12175430587f28e13005437c870f166a125426087088e1f1be400a84c10e1e1c66220923d10491c3e00a84c10e1e05cc93b90928e1f189c81f80150bd602441b68d03243d1c26906875707e640e237dc2e30a5d1be60cc903e89d3131427446f3898217ac21e843b0202487c1b646e583962542370c83906d9113e227897a8dbf28b463742d785ae2c2236cc2f1120d1a4607d86908d730bbc50e430d8eda0c32351c2f1123119b633682f10d2b0bcc4ed466d8fca23ca324c7cf100d17f63e788048bdb1f3c40845c58f9e1b7a2ddc7cf0d7103963e780e48b731f3c8fb430d8f9e0c322d7c7cf22ed16ae3e78ae68b471f3c4e445638f9e492a2a6c7cf248114f63e7907e89431f3c3a844938f9e342a244c7cf2445102e3e78f8886f71f3c37c43578f9e3242182c7cf23910a3e3e78ad8832f1f3c0cb40c18f9e0302019c7cf006509de3e79016839b24941788a7482271d1480340fb81f603dc4404015802a0d5a02aca6f05e2248200ac6270226015400a81cd23d2066414791c2839b00540e6811300aa12dc313928d0c9101560e683bd04ee044c02a830484ef09dc1abc3bd039909de81f8113002a12dc13b84150c16344c682814f029a048c6804277839a0fa400a8113207e07340cc846d091a12dc1b4856d2096357c171827683c734ac2d4411383c6044c00a8627096a14b4182c3e9039909b61718a6a831b0abc0c641e38226078c13681cd002a0ef4147c41520a20c4c6828601029e0a3c906426d822609b48e1428f82461dda136c1e30226073400a826d03320b9c48d426d8ac611ac14783570962200c40d86010c8a0bd468290f70e121b34205829305c6336444041e3839a14f42498113039a005488a857703c60b845ab8b5516ba0d445b184f523c614243f781b683c7158c235848905c22d5c5aa8b5906a210145b191e3225d044e0e6811323a5066e2b9904a822707341bd8113094207340cd903f0b46341417186a303c617d451841e38aae185c1de83e90ee62cbc1a68cd68337005408984b50fa640fc0cd830503c5044e08986a30399044e1b481130a9a2e2c5ef826d17860fe440e8ff08a9b044c25081cd0a9a2e245e090bb103a13222a6c54d0b470b8c5f8454d85c61532089c4a1002a158c235811317122f7c47d881d0a41158e25884ee8227005425081cd05c629d425881130a9b298c2ab87d88a7b0b845b243058f9e182418289c88927124c0e644a1851e073600a8627039a128433684a1039a40fc4bd801515f22c0457b853d148a07242a6854f1aaa2c0c2c68757091d15361a8897b0a1e1ce43708d050a9a2a922afc1c912f504ae2df812a8a9b445468985770b5e2c0a29ec4b109de344c235848916062c1457d840523ae153c4bd44a1839a2be458080150c4e2c1c2508af7096a2914296852f85de27e2296c5730f5d1286250852d15fe14bc23d888e8a5f0d44597875d236a06da296c4b1100613bc57d846b080a25ec582855923ad07360e6852d148a0bbc4fc805505e22432296c0151602073481f8b0915f22bdc29684b11a26078e68281e309dd14b657f922f0992156c4bd44c986a21adc2dc85bb19d214220e6cb091602005458382d7099207342968d05154914b625a8af90fea189c2fa8a450c320bbc3b989f90e7615cc1788635121a02542968aff15ca16fc667897a8a5b1f3c2e385cd074a066c4e441cd89922c2416b8af9002a2bdc6828b0916021d7c55285f5039a14868929068899b11f43ec413d8392153c6ac40158946005409e8055077a005409e834f00ab189c03d8055019643443e544c98b162baa09ec13d09470fa41a9444f85c6257a205c2e314610fa617282e313b5) (q (ReplayFast.packedGroup 6 0xf92290c7b707ab0bc43dc4277815225c42aa8ad0807740fc1ea82770152185401d85210ae21c9a290c3d521da130413b85eb0152185400b803b0a4215c48d186f32426412c09d803322f605e41718aff160a2c1c57b8b0b0e0e2bf2393c5eb0c2a12e4391c635059e08ba35cc0d1049d19262b989ac8c371ae4249459194820b8c55a452189f21482249c9eb05ca29521eac3d50b2215d427c83d504ee45ec7c781c10152186c2ae89710bea124c438461b89f23e3c0e08ad50bea124c4554591973615744cd427787aa09da26ac61511890f563a285750c2a39fc1ea43118c2a00ea170c35d251d04165798104815302a426a831105c1135687c80a885c313542c8861b05c2256c2ae8a548c3725742ae8a5e8b230ba44bc455f8b2216c226ac0a90aea39fc3db80a91a0a02a42ba8e7f05d21352290c361251d124e07c847d0a410f964f382e514a10f0e17782e31409074e85d8bf708fe22da054c7b104f215d43d883c3015212e41f281d30ae209de8bd87470aba1ae20e9c57509f2184400b92130de614548ae840b06c207c420781d304ed0f9625c85750bd2005c309840d090a1dac13c8f75182213e41af84930b5e45340118723055a157a1e1c7b104f20f0c2ae87b10aea0f942b88a730aba1ec45cd88ab17c2287423e80f90bde071429043e58f620f0c2ae8a730aea13e43d883c30aba2e6c4558be108fa03e42f783e48a43186c3b9870b0d8a298414e43e58c361dcc3858515069a10aa1e1c7b1078645ea054c7b1015209e219ec0b305150ade1f2896684f318547d2880d134d02a62ba84f90c22005c25185712346145413c80a924260d848ae82770c52074e1d78740815309e42ba84f9094615c428a86110f6217a430a846d091a19440e9835d21860ce419f8fa91a660aa415b85770152228c457889f114e22ac1fc875483a7185413c848d08da15d425185710ca213e47c781d30a2a468c30885e9002e4574019836b081616bc579864901d61ecc169832b0c6a0f2c4054279894615d427c8f8f03a615c48d187b1002e0cf420692130066047c1b885e909f23e3c0e980170ae2484c20685af092614541b083af0046468c019811f0816184421b80ef164a061c1c3883b0b3209e42a0433d894615d427c8f8f03a615c428a91a30bd2185400b8497245a0cf4328835d0a4109de27c836704ed1bce00c83670eda484c2f480170a2a177c2ec85d30de5090e2b485e90e4e0a6412187c707e63be23e3c28120f23bfa121c29905021c9c2f48eb9235a163c1ae8eff048648fa1d8c3b100451ece05488bd1fcd1ec63a2861507aa15d23bbd109049d135626a89908edb005c28e85170ebf0d9c2d541b38bc206cc28b43d58692242a121c5690c5a462c18d837307aa090c85e445f8276075219ec61106d60cf424b838508bd0c5630683150c891d5e464847911611d4e25886348ea3103423446e18ff2304a0a6c4150299159e2b386e11341162e2c5874785c60bbc4a6458b92b60b944a445758b1615d43a2c13b0945103e2f58629081e17921d8c157076109de2f582770b5d1d0e2f182b708d11d0601182ad045d162e2c587b280970934025824e8b170b842c545358bbe14d423447278ad616c2384c76b0e111c8e2f5871b045e16ba38dcb510879046e06a811b09dd1c562f784c720bd1c3e3b584850e130db43d846f38b8a11022dec5bd181211fc46145bd88e647d22bac6151039157e3a585408a6f0b8c5a242c18e860b02187c30f0181148620585ec88cf105c2dc44618e362df2209c09106d90d3e1678fe885af00ec91042998ad616da0e7c4850f6100ee01d857505ce0d3c01dd03f05321be416b81cf04da11fc447847f007509b61368afe839f0e8c83887710f06104c0e782ff04da41b47e781eb0945073e1d18b01160a13d42f781ce88272a9420981eb08ab0b944f94413959a41c43b88783159635f41728577226627ca16bc6f91f820a6481f86db07460b5c17f901b0aee0b94171913313b50b5e37c86db074617d457f8af920e21dec3889197168e132c57e8afb096e303420a82d724190ef61488a448747005464742f78dea131c2698ba285af125c516846708c20e145b94299a44243b436d8015207e0a641718a7714da29cc29b82d70332460453542d785fe148214cc4a30db60bdc00a8b01160e291458582d7074611ac1de8299012a104a1d1c78f0ef61c443b88715160e17d41d18afd077a103c5838c2f069a157c64443a3960e0e8c1dec0f10abe16f21d1cb4715fe334457d8455111d0bde9108015207e0bdc1de82e314ee29b45398a310a6e0bfc1d18521a03229c21d1c19917e10bde251903f002a2c0457c8b07154a291458582d70bf60bc43c7890d0ee60bdc3a68521165e2bdc1a683d707262c142bd920485ef0664917422185ee2ae417b822115d50bde1d182f715551b9646d82f112bd00a617789f2802b1b941f480290dca005431386af0779073e0e78a448dcb0d3c01480150c4e1abc1a946e18aaa2f1a36dca310c870b8c55242d9920e0bc4518402980520b9c16c459393a2190a014c0290aeb0ef4486454d98621b6a274c1850251104e2608b35087a104c22144e1838a071c53644ad821e113a1e1c2e312f50ee681d832720a10e561ca83b9076e0ed474543b99fae0eec74642db85b636641da83bb1b2d) (ReplayFast.packedGroup 6 0x17a404485691a8a46b40af803b09260a4417782e3078627fc87789fc8927057c0dbc2ef110d057e2fa815f011240fc0db8199116906de538815f0bea00ec17981b7092622541f28609001a0b643e487790cb6218a0dbca71036e18643bc861b08aa196c5fc919b13c90bce81f819901110b664ee82e5148d06de4ee8a7b17f229f20afc0890c2a14840aed03f161a1d24251400d801a2792044c90b01120574586815f0d2a257c14091ad03ee1854458415f921602240ae82f1235a2c340fb86150fca0a0445888da82bb057c178815d14e5057e491815d85b205741788089123605742fa82e305de0bc40af88e50bd215c43a9891d0cba217a0afc5f502ba06dc178808911be24a40af88f6836f057401d85f50c320bc43bc86ef036e237449682ef0a16239c49582e78ae235220dbc03b0bea18643bd8711036e0b9c35141b782ba17d4178866d02bf00ec2b885ad07f2247a0aec03b0bea18643bc865b14e21b640ae86e5112a057c47a88f911fa06dc8cd85771a22240a0afca71007617d430c86d902ba1b9444a803b0c320224179861517e229bc27c815f069a00844ed415f8ef61c443b9870b0dfa10ac0af871d14f22a5c275471d8f8e0f02372c77b0e221a8c4b082e788f2007a0aec15d11e60bcc173851d0ae2275a0aec6d90bea23cc1a68a6300761864179877305ce29c438e870b0bd2275c2b8875314d2101c810815d08511b660448a648af328e45208a33147a29c42bc8a368d4722b44b142a585ea0a92044c615121619b4044863b19261b9414088b0811322cc36c88b30d4600ec2fa866d0ae222cc372808912220bc449183f90b5922ce51880890dca242c33686150bea22cc45ac571007629cc3e385ad8b5a09a41268c93021d22ce31d8281192622c61678d38915b0bc447040898bd219b42b88c1d0ea6469c2ec80230042421c55e80890cfa094a455c22910e517961d685e480e32e7c23e88ae800701d400b8071000522a61388f4a8f5301d403880af0f51000e001810f24c1228e0a98df503fa384a3efc62711691ad60da89b68d4f082c8ce44098076102435386b5112a28148088b108d6b281c8088b128d4f1a9c59c43d58c160f5490646a7912a2cea033c56d00cd18be2fa86a70c5e1de450086b513f51e1e5568aa70f0e1f7c559489f913e2c6a2bcc4f70af1227e58e8b1f112a2aa235bc97f13061adc4be48998c4e494a2bcc579072e0fe4358440995662abc55387b715611016202892f081224c244ac6a72232142a089c54f09ea496408947df872e1f7a202c407080a24f2338c4c50ce118be138862e91270c4c0a8485583ca045442a4891980e11dc465488f87e619021ead0f507a922263f3833f0a05039601980e501be118a442ca5317c91e1e7138aae85b7449c2c192590f0d0af611c82db025a0af243dc8cf11a615ec46a420188d625bc10045fd99f217f42544873919a09323a9c6290ea521c6301914090a3323460d483fa33e11a2409c53504c10e9e0a683a724190e5603b8071072a204a41ed14317251c2624281cf06721c221ecc62d0c5218ac0118f9907b120ee2ca87ef1fd920e640e83ac8b733b442dc8e40906f43d43bf482da1c200bc1d744fb89f6349a3fac7f51399119e339854484c33d3c2338032847308e41308ec0903f36740fe8d9e90373c3c0968ece902f2f7c5c583f91785205626084c306d120468b68584874f0e9c06047f380a60db23f7c7f30fdd14967c081311dc5148e29185250a4e3f7a291cf7b0a463e1a406c80d1ac237941018f4a901b3dcc41f8f34820b0144082436f80a20dba405cf5b1f96082471f4807900e080c42848079d5a04b477546f58cee055a119cf2f1cfa08cc7b142a19fa23bec1508f8287b30f644c942f785ee1bd43f88bc48fdb1fb43ea4805807200dc00047f39f621fca3fcc56f13591fd64d9839713791fce84a8be08ca7132c32947ef9f562f7226fc4df036d1fa639d874d1a0e471490247e3802a29da3ecc48d1f0108762df8428825704ac10e47d380ea01c412847b189ea321c3d887d48fa313dc2c19006860b15c491b406780ce0c147fb80c08f9f13d485647cd85fe4062393c4c30e4d1f1e54b8a6a8f7f040407f85aa8737253c1cd81c713b11ee684c85a88f6f15e40db469181f61a4447947b3802a2e7a3d8c1c1069a0f5a3a1c6270d5d14d62e985348baf175c3a144c988f213222b3c567106d194e2fb86528d7f031435f4179805e05e23d1c015179d0b8627d82e08eef10443d1443582da10d4083404184ae0102359c6050d651db612d87be8ca71564329427b876e09ea002c17b00090f5e02e920907ad11be3b6846f15f51db64488477162d1d5e049805107b117962f2833f086249122dcc12d1e2110563148cbd082a16e23aad0a700451d1e3a389df05ca29223a3c2ef103d1a5634a88e305ca23ba370cbfd0dc11aee2b687770c751a5e0ca830c8aab1a5c3ab4455a216295a1f7c45513e20bbc51743d5829a10540a7911a84ef0fbc35d403b807609e401d87b704ee00ec30a83d509821552290d275069109de01d8279007614843a387b704ee463a3a3c03b0c2a12f42aac7270acd09de01d86150aea1c9c25b8745133e155401d8277134a267427b8aee8e8b0b8c58143d580760f523a0c7770499148601d85208e4f33941a446f38786))))) (q (q (q (ReplayFast.packedGroup 6 0xbc417189148043070c130822b0642007c3c787730e760afc12e829b04d60084152827f0f1e1de432d87730e7604ac1fc919b12ca0b8c0e4850f02fa0d34078882510a611ac38a8b3080431e3c3b9873b00420b8c4c1909d167509ae5a182a30f1e1de432d82e304d50a961718b0685470b8c587429b83320afa12ec2bf04c215b4140825d0d5e07ac75f802305ea407212ec25d057e070c0cc878f0ee61cec2f7812b05360a8a095c78f0ee617bc09582e30d6e423458e425d84c2070c15f801f054a09741cf42a584c20afc0e181990c760a0400f86150aaa0e7c8d282a4857f43ac0e142a385c61ada13fc27f05370b8c0e487d5162509fe3c787710f061de432d85ef136226bc3d38c0122c21dd42bd87b882571cec095425d850218ec12e86ae8387070c53b425da34a204409f41e3912211cc23f88c0838700ec13f826104561e3c3b987790e761d3432d82bf05ba29c468387d5008e070c210825d14f229ec3ba857b098e078c902425d8f1e1dcc39d8d070e9a13d43bc865b0535070e3c787730e761f543b887830ef2196c3a685ef0546258453c8a7b0386133c3ba825d0af630048b081810b520b5492a42dd8332345215fc26104fe0afc538429b853629ca15fc78f0ef215b41408d1b1fb90a8e43f82a3233629fa152c49710190a8e54d84c9150d0a6e2bd87ea84ff007c536426b966e466c5a04269864a092a130c45504d20984135858b01520bbc3c787730e760b8c0e487d5140d09ae130826913b6162c054878f0ee61cec3eb8a7084d3007c2994261803e0c42095c351025509361a887b284230b3c196401f803e40fa043c0c9010d080602488aa837f2eb423b88ae81df177c3df8c2e803f03bc23581bf0c2a066400f803b0bd24624260879122e208043098b1506ce0d7c07f840b0b561792077c01f1a0a06fc01d80ef098208442b885e91c45057626080190202110a077c615037e0d240ae8269007617a410885710a3a0d348c881990e1a01e46a280ef191d057e44d8a7081df215c3b986fd0e1603bc8ff815e842318540df834902ba09a401d861b08aa47fc0dbc1b714e106fe0ae866d0ae209fc28e8abd037e09420e9c185057d05c613080330bc60e14234415d82ba128a0b4c5e916a6145a006c7790cb6003430d415d8ae209348d18228811317a43a9401f8112185400f81690ae213042f48722803f007c044803b05e605740b483050b220b9c2bc82e30f0e2ac20b4c3ef003f007c227415f94e2057c1718b1282bf167c1e09163177d03be0e987e5077e0f040778397113a3062077d1631855003600682e305de454c1e18a070f6e27ea006ca71001a0b643db83e4803f17d4044803b02be007c17980ef02d208442b891a70c321dc4366817084230bbc8a9847f10f105a607782f30112007c249815f0bea00ec30b87710d9a05a42b891a702e30a8c42441698bea185c3bc865b05de186c4439153112a05a432e863082d317d430b87790cb613ac51187cd13f503be044801f01de11ac59a81611f2503be00f80890c520bcc249815f007621242fa86170ef2196c177861b05c6281c4fd8a01081218bc8cd85771a222822010c2e31679007e0af85f5011217a423c85710a42469c00f80210f921dc436682a3241e3eb2010c493003e022481f819903a5007e23c849302be05a401084f9003e0b8c44f401f807617d430b877302be0a4423c8169004213c43b384f90bd215c429091a701121dc436682a301de483c2038171003e2fac44a8be8803f17d401d86170ef61c4400f4171982e225460a416981de148404484790ae217a40af91a7007617d430b87710d9a0a8c907849302e2022481f8169069a03bc29084790ae22bb401d85f50c2e1dcc385905b14a608445f38beb1042182c44a8be905ba168a108c34d007617d430b87730e16294c0b480ef0a42022423c85710bd2057c8d387710d9a0a8c90787790cb608443048863175d08460af834d007617d430b8521011211e42b885e9234e1dc436682a3241e03bc8d181f7042105a60778521011211e42b885e902be469c01d85f50c2e1dc436682a3241e124c0b442118bea185c3bc86ef0ee61c2c2158a5304222fa42858bea842317d430b877b0e220a6c79b81e5003e30520b4c03b0ae205a40b8c4610b5905a61a6803b0c2e1dcc3a6870b0ae2109452985bf02d22fac5f791ff042215920b4c34d0076185c3b9870b14a615c42d69165175d03be044903f08f215c42f4815f0a42469c01d85f50c2e1dc436682a3241e1dcc385849305221b9482586d9069a00842ef85e10ba613f427c870d04d605a40b886a301de0a942c946e5807617d430b877305221b941a6802109e213e438e87668dcb00ec2fa86170ee61c2c37287e48e3b00ec2fa86170ef21bbc42f840717f61c745f2485f984e308c3e88c1e8fcb22145f646e5807617d430b87730e161b9438e8a53176d1c765fb8bf323821c52151c02305ea0a8c117916d152a04fa36cc2e30db11b966138a5317f51b665998a53163d1a8e2b884fd0b560244386452188f20c14044447982be00ec17986a305c60bbc8a989fd08f21482351c4930c351a5617189fe8a4317d444388950c2e1de432d85210c62454c32ec3c30c12218a290c5f50c2e18c43bc865b22a613ae8cd84548927022430a8521161a124c3a4903e8927) (ReplayFast.packedGroup 6 0x62e20582c680f71764005857105c23e3c03d88d106e604fc32783ad0b4e0dfa03dc6290bb2174431383b120aa45e41f985b10a7e1fbc112400b812a15c4671807b034a17a40c5800b10121f2c10d914e834b15c42f48d45034901ee2f482e70016349404a85e900f63a1c1ec418b8016025426185710bd21c9c94687df24ca436c170802322f2090c692400b8016130c2b8818b02d1002e03b800a8317130c2f4819b0ae2063c0c587cb050218d41958563054a17442ec83ad044a055c31083f10a7e08120c5c095098615c411b85e9043618d207dc0fb1695050628686ff0439046e0a0906c81f70b8c54f405b8bf215ec8aa400181f613bc25e805b10820004083834a800313bc258911f00020fcc4c9400180b6046c01d8000823713bc319838300b60fd408d8eb909f6145208dc4ef023612f488f826b197e03040c9890a8003447c42084ef097a12c402d826b015e03ec1c1859f09c6041c0008ec504723b2c7668dad03163b1c5c08b8707322bc4352438381f6447c27784bd00b609ac05784b11082167c271924900a61f141b5800106720d2c01d8ec71d963b346d6818b07be0edc352847d16f90d2e01d8ed081f7210427784bd01f612f448784bd0d210b7616e80fb91e603ec53242dd8d22246c07a88a080b7016c27784bd05da04ec3f0405b89de18cc2db861f0c4a181c02d415382a620320c5c037007e36b2047c573097617342e384a90c8a062c16e808f20ae0354127431988ea403a110c01b250901b603688d6840b00ec06341e180421fd201ac031006a0dfc2ec85d10c4e07cc3a582250a823ec201ac22f075a00c40f98585006a25ec0f0834a806b00c41d681f30b0a18a42ec85d10c4e2dbc54a822902ae19f401a80a520aa19ec11082df0a8a149c1408319042a28620f0c5d90ba20784102879d0a8a1bd409f434b954a25ec0f28b02861f438c53842f98bd20b9e313914e8587130435942b788f60efa13fc4f90c0642148ae42618fde052a12eca6705c62bea0dfc1bf039e01c2116c6190f1e17c45eb42079032296208bc0d9022d07f64028060811315a42d88a8107e635d404483a883c726344b44197971a2b1417f8af6817338ac05c820f040e3dba05cce11040a37ca05bc74514dd02be0689108808306a402081fd244d028e282857505361844033408d80a601343864067811a15b403384e7098217ac051861d0ee61cec057834d24761102057c50f1a0e0704538802105d207244cb40a38e8615b426085eb08d646c44128b150bb60d3490785bd1f1a078a046c4e70a0a075c01082ea80cf019c218829b0a0a139c81f80ff020217ac116858f0119019e273829b0982141430a80670876176c05180210d5e075a051c4c10876104420685db01fe04042f582d3058207c42449041015e02dc68b80150145019e273829b0a0a1854033822d05a6065c01580b91a260ada0cbc505085e0a6c033861509ce08b41698101045e03fc2f586f7006616ec29f80ed0706065c009422d84fe0082033c5eb0536040407f842f09ce141430a858f011a0b4c2c6858f085e040426085eb0a0a0adc01884ff054608a413080b32466019c1168869070a0d2c4c989d304b908b62c68505058617741b18fb51ea23efc7e982e712ae08b417c8a0284c300ac2c78101032e004c27f8031070a09844c9834a856f10bc1ca80ff020217ac2dd840b006616bc0f8923f24521c4a046c021197e075c15b82a3083248fc046830e89cf0eb4394434586ce0d121e9c3d30dc2302a239c47320250f3e33b9207079d11862f48460899f13248fc8c6489930f741da873e87d71a14867845107d6195c36b44b78ffa06d222ac77d0d4d0f4e3708850850f3f2c4078ef5088e3bc20a9c28702a60f4c0fe88a3089636ca1e9cde1089636c20a9c1530412080c6b2413182660f4c0988e96850f11542258edb050e36da24fc127239e0064017834889273acc705812d1ddd0ffe45f83ff026604bc6dd424d802a1e8c1268b8c88ff01fc23f8493025e04cc6db82051b65124e4038df9040a385a23fc5b9025e04cc6e24479a05a10fa230c56f204511564518f4688570af4562899912322df45c2885516fd10a60f281151d2d0b062ea82c0884b3dec1f58f82882f105c234440986520f0a1f2c57109fa074428d43c38d721d021e0c629096a14b21dfcb470e6241aa1cdc61307350e9e308926a83b307649038514874b139c61b909e81df1d7c07743658a2a145c02985ec86bb0d741b2840a873f335c005834d0726127a1b3c1c9038e276a0e9c1d306cd0bce179886b039221da1cdc29724550d1e1a383ae86cf48648c242c18bbe178c160434990660db421f431b970a0d445cb42f5837a21ca179c1cb10d90b9e282839a84c3098429e40a38636028a16ec4bb24620e9406042d5892e48b46a042bf9a56481215bc2a30b890a9685b800a854700c4845429b8a0a0c4213fd13303ad0806100870c84ef0d44214426b8042242a126c5050499098601583a684bb12dc2fe41c3a18a1e5a021c411008505f6133827682bf0a0435d4007911a001a095c4b30a9a2cd2078cf250c810086010801f00290086130802101e2155c2ad813b056d03c600f82610042070c09d839f0aba2d0a010c1c3003e00840788537131e0724171815f167e13d473a847f112d03c60cc80210386)) (q (ReplayFast.packedGroup 6 0x60c78d806b030e3ddc0ba904903420f7c0028cfd19fe37c4066812d1d5607a44aa89b50766066c02c8f6d0eda09647c391310b3644a43d5404580123dec1ef8005010e33f467f815902d6058c0b78eab1e36036c6f880cd025a04cc7718f81030a01140d1808301023de41988f8301363ddc0678379088a04a416081d308821242067c06b0dce44a486c86ab028e3e1c24e828f07e63df204dc185007226fc04d844508a6083204dc129024a34140a782f6810705ec7c14081864237c40668cfd19fe18d402680870eb60f347978cab189a0904031cf6d1a7243c47b14045800a37c406681631e3605bc0048f7b07be021c67e8cff1f0618d40bd80451ef201343ad83cd189a026c1a58f6d048245a43ee8f62808b00140b18f1b02d63aac6f88f8302f6138c0968ee3030a00e400480db00d63dec02280631efa1274267406399fe00140b78cfd0c6a37c4066816b1d56058c78d80db02b200247bd83df07921f6c22a8f631a7225cc0e18f76808b0cc406683df00c613640fd8c5f0cd20ed454c86d1051e3df420083f30afe3e1a004c00519fa33fc6f88009008a3aac0f489550ae6020402491b2810314941e38955009205ac0f48301060d01166f880091ef204b40998ee31f02061422e80d119aa00bc3b08f1b19fa04a467f82c10cee0e3412e8f7d18ae3e0c2578015093a2eec26584ce8013001467e8cff06720024755812d02663b8c7c0818508ba04a43b082c10cee3f347c18f1b095e3df424e8f85015218845dc40099afe07a2002ccfd19fe00247bc80051dc6011405f8df10a4a04b4755843701020ce41b79047071613e45798842810339f40228f83000a3b8c0048f791be214940968eab086e061c7bb8081019201a467e8cff1f0a020c083816d031e0d8c4374045800a01142928df081073e1c29185a102f9011604080051dc639f4064808719fa33fc6f8812d1d56070c7bb8083033a03cc0ac8044810700247bc80051dc637c40968eab086e014404181990219020e04080051dc633f40438df1025a3aac0e18f771cfa032467f819f02b20584022cc4b1e3603747c183e112e63d8c11d90aa800b020c6f880051ef649347558e7d0ec23c6c0ad8185024a009c074803f0252021c7c280a9008a3df405d85230a86303c5ea4045876e09ec022855302c90016041924d1d5639f43b08f1b02b6061409280d70cee3e0c0028f7c8107061404183911d56033c22e8f81026637c2067ce7d030a020c1c88eab007e28b478d815b010203a422280c91ef6033c8ef8f7c819f06141c88eab145a3c6c0ad812301ae00b40678f7712e60352067c1850246009c19483570e66182c44740bb87e60c0a041ce7d00123de4040808301760564755803f088a03240348cfd1be204cc7c0845d08b23dec7c1842523be3df403b833b019e070c7bb818b0302097c0298717046631c2067c61319fa33fc92940bb9d5606148418ceb19a21eb40548f84816737c401b8051088a0cec19c8f7d1ef62404829408380123de41cd80811cfa33f47c280170152020c19d8f7d019e04241db862306b62e2a041c0510386062a040c08102b239f46f880371eda020c7978d39017646643c240838102056473e80091ef237c401b8f6d0192014c173866122961afc0418f63045646a2040cf6d01660202067c0df108502067c28df11eda39f4064921105ce236c33386690d821b447c183e1019e0ff4271808103420c8413e416581921a2c0424045806e1e14330914b019202140fd815922ad002673e83bb069a33f411b8009038608e2004c0e91be20eec064806919fa33fc0e18f77048608ac4e7867522961b4439f83fd09c6167c4378009210605d40c290c71dc6149412f812d04763aac21a8634801308ac4e7866b1eee33f467f818f0ac6002412f826704763e1c31a8c4b07e605947558f831efa011478d40099eee03240348008848703a41dd80c9010e0b7c0ac88350cea1b4412142df99fa070c7bb80e90776032404382430e061c04368914b106a0b7c14580c900d233f467f833d1f0e099c004c0091f050cf61b1833589da000216fccfd03863ddc6f8806919fe420c7fc8175030a0cf478d86810a4a056c1338eab1f0e10d41b1424387fa167c14542399eee01cc03a80771e363d8c1e882df0fed08de6f88f6d1cfa08dc1dd866f04861cb211bcf6d070637c211accd51dc503a61f08f8281ab08a47b140d181d2117466a40c387ba3df2059c5a71f09021e7bf80b501663e0c1f0828f01aa37c473e8f6d010e3dfc0618f8505ce169c6354087810e03447bd80b3016a3dfc1478e7d07660edc87a8f7c81a302cc05a8f7f1f060a3c73e82351efa0e5405980b5051e39f406a8f6d01a202cc05a828f1cfa37c406a8f6d0e5a0e0c33742359efe03547b680b3016a0a3c73e8df107c20cd41db80d1104619bc33591290dba050c262839c81a308ac11a8238810f3e0c0688e7d01aa08dc0438f7c846f37c401b80d51eda3dfc1f080c307320fec0fd87031a72452c396822b046208da1cccf7f016a0e561d983bb22d63de21c1d16905cd0d2e6f88d390f323cba173c5cb0f3d0b1e0998eaa810f37c401b8f6d1efe0f841db808703f608ac11882371a710a9633b8f7c8487348c115823984623cbc11bcae11ec5087604a8830843717a48a742058b2a3fb20d2c6391ebd) (ReplayFast.packedGroup 6 0xf8403086a50cbe1994356805f0e4a433c1f084e51efa00141f883f31ef63e1c22385a107da14a42be884d090615fc30c84db066e1d64252405f9f0237c400280071d5600e4030865f0d0a1e6c7718077010e0c0a022c9cb00c100fe002808500d2014c6f8803f1eda114c02f822b012d00fe04d822b1be202140348053000e3aac02280db1e3601cc06c8ee301ae018c7bf80c9007e0014043809d0f420edc8b48f7d094206c47c18f6307c202ec1468f871eee0604036406980c601a404dcdf1000a1cda04bc23123523d8a034c22b010e0a2c03440459be23dfc06480071d5600fc03c800503fa011439b40859efe00147bc89451be1018e0318f810b3e3dfc0038eab007e00147c184e507c21a946f840639efe001c755803f000a37c44a28f790f42027432f83b71efa004433b8f7b1f0600141f58ee319aa039c0314081800e3aac002844508ba314477140699be23cbc0028f6d1a72482a008c445000e3aac002801108ba3e0c771817f01662b8a008cf7f1be203247bd80071d5600fc22280051a5e018434c866122963e0c0088f1b02f6056c636808509320ecc8a64011888a3dec0648005000e3aac01f806107be197c8678379002201a4771818900ee021c04083f3018102067bd83df088a00140038eab007e0324030865f219e0df42918f8480d30014697904300cb1b5c7c140638192001c7558f1b02b6036c01f80051be21cdc03080458cc21a0c07e403d802e021c20085a10ed23e1a01bd10d16521322003c03d006e01147bc80071dc6037c7bf809b00c637c4034808080c7073c92640079efe37c400380e11e36018c7bd80451ef2001467e8cff014e44341f1865f1f0e1a144dd84450d85001e7c180651e36001c7c0803d09c6001422487fb0d1e410c36a8665090210846f88037000a1e84040c7931cf901960228007006e05545ba810680c73dfc0228f7907be029c6f84045808a10e401b80810f1901167bf80651ef600dc002808700c61c148b480451efa030c04b8e7c81870f140f3406380ca3dec03180c307be00f42718df1019a0fec1d99244818700dc0854045800e3e0489480450285018e0618f7b000e018a061c431000e211a032cdf11efe019473e8339000e00dc03483b3076e3df41f8903304c60e22034c0050f4219a436880c5007a138c07483fa80cb00dc0028f7f1be20334034870522d24a2c0328f2f11a2114a040c0071f02001406b80df01c23b8c78d8177018639f404081190d1e1b446f88069806e3dfc04381e7007a138c06680688187037c77180e11e3605dc06b80071f02001404081190167410c33280978f4237c2003c037007a33f467f8007012e02cc7bc8051086e0ce43c68765248a038c25d856f0de24a4427c8f4e81673dfc6f880e9014d025e01e8087006e079c25d8097000e02cc24284370b6902ce01b8106800f00f46f884e31ef63dfc1ef80cd014e3de421b80b307660fec00387048167029c7bc80cd006e00f42718005010e2af49228e7d06761e847be8669076e07b2053c037007a138c002809b221a2ca439f4037806e05ac73e40a1a21a37c2034c3b3078a030c1fd40379be200dc0508f7902b200f400281610322066478d80691dc649349278f7f016602741d983b7075e3df2034c0dd02ee37c40628069000a3dfc0678685014e04641ef83dd088a0a947bd40cf9be2001432f87a0814f05dc0028685026e1c5c3498adb05fa0a7c18b8f76814305640028df1128a3dfa04ec7a1018a250a003cdf1000a021c67f9169000d026e04383b30776079c73e40078f42019473e84530b3a1d6c003403d807a0014043809b1ef202746f8848f088a3dfc886865f219e1a1429d8f7b08ba3b8c3618f1b02c235e204ecf81007a48b43118f81007a158204dc09b007a042204dc09b1ef6001406f80e11dc63c6c04e84450d86410c6f880051a5e3dfa04ec03d01be3b8c04d8f7b013a123c7c0409d8896097204dc051007a33f467f876506720dac1d9809d1e36026c3c6802d01c6037c77180a109f23d3c579860308da1f62050c339000a2dcc1c6838b0ede3df422283db1f061b0c24e86871a9a0e8411487b4813b00f4028876506720dac2b7807301c216ac400809b807a01443b2833906d615bc67e8cff205502062248f8280b301647c0403d807a3e047bf8059000a229a031cf81008a097202cc4e51f0501162238f82807b3dfc01e83b3008900f67bf84371ef2108400288a71be200f4886865f0cc21a14354886706aa0d647bd8011066614147be80150cee22bc222845d1f06134408c8ee2808b10dc7bc83bb03d239f2002c0051efd002624b84c10e3100166f88009008a00140438059033e13b425d8f8103ce0b1a02cc045000a33fc0c3818501363b8c0d0812d065a26d47554009808a00247bd83df000a021c02c84e3013606740318df101420204043804500b2026c0ce80630142029c1908cff19fa001411586350efa091c7b68d3904ea0d2a04dc0091ef606147718f8308a201146f88525025a3aac083848504b9018e02c84e3008a00247bd83df000a064c6f880cd00c602064aa809d22463aac1d98019009a04b41fd8f791dc61c141988125225211141bc406399fe33f40028df1019a0c840048f7b07be1df431a8f2f0482091c031405980123dec0438045033e06147718f8308a2))) (q (q (ReplayFast.packedGroup 6 0x447c5358475078211142f3819b0a5a2a346bd4037a23e00da099c4bb01fa111483981d7158619e42b7812702630f3c230865109ae112c325403f9d463c8418e4037807e00dc0998131089e03f42228561028a050c0a382dd1d45051e0e282831d6e08246d441458c4a0cac33c9073203e0514227403f806e04cc098844f20e600fc30f8603203e050c0a2c2dd00fd050e19586248283111471f8da91b8222f408a8058826f084c16e88071b5100fe2b983c1006e04cc0988b4d089e03f4839861f0c0600fc43081370a9e099201fc6030c02113c07e844520e605040e481f907a600fa0a0c0fd088a3a9475188bd08e211d458c4137888a218402c8865039217fc14884f50faa0bc439c84050ca900de09981310c4a130c0a280370782025419584432052032a01bc2130c4a113c098814520e603f4099844509d204dc01b81d701f22c6423a86511dba47a408a832b13ea22a456f4037838a07242268036826f075c22281370ac23a8a099c131020e050c26180fd088a113c2b086510a5a0504099414581fa11142b081188287041c6398ac3001640a20a0c1c50a5504e622780fd088a1894839832b209207cc1c48152826312fc83980fd088a13a40988213022a135c29686fa826303f4839813902620fba09cc21308ea2b3209bc1c90a6504ce312907302b2113c193832b02d605847a9880d1e9639e478c8c93028a3cfa098c6510c9104be124876280c3075c74e8ea3022a018208cc6510435045e1bf827113b5032647987e314ca032453440db8656036a070c1f901c1016642e8059121203e4476410d93aa275c17f89ee821707241a8829d0d8e1b24374814081b7036c40640fd9aae097207bc2e3164503d617f8a4481e70e3401881f681e3152c1bf40e9842611dc12e40e794ea03d449240db81c204c406d812f109d038e779812d1c2d038642c881f0412080c74f40db8262356a06bca7100761f5206ac4bd09dd0346165822e819f18a48748d5c819b12f459640c981ee0ada062c5f308e5030e0bb927e8177183c0b840b38aa6137a053c629006a471a050c27f05c242042b8921300790276054878e81370b2c0dd409789ee336a047cd3b040902261668cf2810f17a46b6400980120682042c0f90d96359a041cf371ea233d49434081a07e00342588629165a02040cc8083010e129c04280bf07e60544323802d00321bb419482292052092a042c199010a021e258808f0335021625880810106129c1d5802f03260542041c5d5083a224c32240818962160425580f1083640943e14079850a16da036cd05121501ae2c187d10f1618f2034cb770a2d00062b485e9000213b4034806d0c6a412c90b806a80db01a42b480010b6e13b42f483290c6a01ae044802280d315a400085b10b6e13b403485e900da41940cc863511a201ac8f6406d80f62cb2000c569000216c2035d0c500460fcc7cc40698ad216c419a816880cb148c10f4063a24e1e2c2c3406193ee25644a581cb12e900de179803680bf130c2b9821c80b303dc07a8a34808b29c401d8c86800b0794002403f9d4a3abc0ff8daa807b3a046a4867f00a620aa01cca2d239e12a201bc87d1106071443a4011897612f4135400d833219b2003c5f10076003430c40059f06004401c8f791be200fc00280070102410c3328068800f004401c8f79000e3aac0028f811642108c45040119efe00447be80391ef20ccc6f88005019a443401b83b51ae6197c28286dd002a31943f88f82807300fc19c8039088a0e247c1915b240e00447be800519fa33fc031803d0ec213a4160805f1e3500f67c18df11efe03347c383db0a3e00447be806f000a3b8c0bf803d1eda169412d817d19962dec7bb8637053e456201ecf831dc605fc6f880cd1f0e02fc0088f7d00de001c7558005007a197c8b486850d56045c7bb829f191500f66f880cd000e3aac0028e0e80733dfc7c280071d5637c401c803f00223df400283dd019a018412e86690da20114771818508ba016401e4045800a37c40038eab00720334030865f0d0a2b8c0bf8f82807f00fc7bd80111efa001c75580051efe37c401c80cd008900fe222803f00223df40028cd50ec203ac78d8f8300bf12bc24e88a4807f3b8c7bd80111efa001c75580051be200e402f803f0285017e92d8ee2807f1bac8db90430cd2211457140119efe017c042800500223de46f8910d0cd21b4432f90cf22d2033402f803f1cfa04e40328ee319aa1d840c280191e3601ac04183df00ee021c89880c107e63e1c036857f04b63d8c22d8f6d07663262032c05f00c600140088f791be2443432f868500c9018e0038eab01ae036411a405f80223de4002805f0cbe028202fc44500223de402f90cf0d0a14ec7bd80811f0500fe01f807900223de402f80051be203140318f830102410c33291da80c737c422280111ef2001c0028f7b03fa197c8678425109500fe0038eab00c61d847718f83000e3aac06c80111ef200147bf803f010b19dc7bd403f87be1b5c228868f236e212a008c05f000e3aac00280851cfa004433b8f7b1efe00fc064815b1e3637c40fe865f0ec23b8c1f58f82810b013404383c5013232ac19d8cff06d6212435e405f80be3e0a034d10d1efd017e7bf83931be2033402f40639e36056c01f405f9f023df40038eab1be200e40028f7f09ca) (ReplayFast.packedGroup 6 0xae0258017081a00ac316843b08ba176411783ad05623d742b3402b805a047c309840d0bd600ac0278102805700ac100402d823e01dc016898100f708bc8518022805b073c02580090c2617ac03d8095068e13742e4802d075901ee0908613081a17ac128825324a608bc195853080ef04042608121023e012c0048613081a17ac314840f082a129c7c990fd02ce06f4128407584d60bb2027c4bf0ead012e025884921d9012e00b804b00f618a42b88add075d012e1178023064e0b4a013c027020500ae00d82f4802f121c309861e801301d414a8017012600ac243876b0bc241ec2b6808d00ee1cf402780090502012a03bc0490116024400485cf02bd01d614a8017012601d4026807680eb0a5400b8093010600ac24385e120f615443b5840d013618cc89b807502ba05340fa84ad00b214c204dc295002e024c0468076812710342b98093023a013c3864083802e01dc026807502ba20dc2eb814880eb0a5400b807700a600ac243807480ef005c14a802b090e103403e8077088101f626090ec8057103438d86330982023459086890401005e14b8295002e00cc0158cd10df202b2039c551107500ae0158073034215c42ee864900fa0b0c169407d837600ac039856d002e34942b8840d0bd601f490b8599010615447e98fed1fd618e477e4083852a0a5c076803280fb0a5c14a85e10bba184c32086450b2e0aec05d4073805617744c081a0805717743248295005601cc4c085cf03b621ca039c017052a0a5c019863300fa040c03983431cdd01f62b6807d0056026c2ee8649010609140108099903a0182041c017052a06542ee818f00fa0a5c01985e10c2610342f5832d057603041c0841680fb026c0158295052e005c01985dd0c920aa419582a30042043c0f1404b852a1774309840d0bd6494c025402b8ae2005c14b8295242600ca00bc5dd0c9200ac8b9879519c20ca41958016805700ac2ee864919a2073c25c8b2d164d01de027810100eb09ac0e6407382420ad415580aa80c3205c7f2405980420a0440b832b1fc9010e8b98032805b141c15c4027803200bc013802d0c261ffc0724017802e01dc03a807301a601f47f1403f8152187201bc29d0e8e03e410940298cf200a401c8043006e113c07e803f088a15841b482b906fe15647f9883d049a194c18d403f8c3e174c01c803701fa1114839821300c2407c01f85710a2a4164084812700b1018631280fd088a00dc1098039089e41cc28c90592322042409381f701b500fe01c80fd088a41cc80f8ac3024e31cc02c4029807200dc01485690c3e2d342e980691aea464422f402981fa111483984e90052113c83985e70c3e04ec2ea82b9146229bc0eb803f0a9e079404140298072010c22780fd20e604ec0eb84450ac2084c15c83671dba0454014403980c202bc8398625089e00dc04c861f0ba6180c01c87e703ee0cac08740399aaa151c2ca87ef0071026603084c1013240b421d851317fd026604c8061015f40b46964099854600dc3f94061813202bc0298037105e02bc21680990c3e1744070843d0c6641cc301901f025603f422280bf1586049c03040bf8c3e180c07e844503b2355402190730276084c1bf82f700b204a405f859b1a9e3ec418c8bbc81c31cbc21c85130f5d02be04c861f08f217542e9905d0e5d026610980af0c4a113c07e844520e6038421f91cf0132036a070c221015a03f4222907324e6010c09c40afa0e6026407e8445015e03848e7849f087a18cc5a640afa0e600dc31280af064a029c33c80991aaa113c2f380ad08722c9c31a85110a8e165413040e1889e189406d8212815f12b483980998cf207e2021c841033203f4222907309d219e401b80fd088a41cc0218677071e03cc903838d016a007404c8213020e1114215404380aa18940838037089e41cc02182dd065602bc0704043820e00dc8398043232207dc030c21300b31894227832b08fd010e3128107089e41cc10980590c4a041c22780fd20e6407c021842906562b1c238813680b307e406d404380b209940f281151dd63b9c7728e6915e23ba201cc1f9029500de83980fd088a00e425d84e9006e19e42b78130806f189401b888120e603f4222803909d20cac22781430266179c01f84dd1dfe28c408a81171db500fe27089da807303f401b888114d611d42229073008618a425a8039007e04648f48a7100c235540a18037110203f483980e313ae275434f89ee81c7050c0eb80fd006e220423a81430c4a00dc440844f20e60cac4aa880d19260862030c6250286075c01b8881089e03f4839806101b60c9c19583b901c6324c1ff8493021a08541388a54807f189402184b520e603f422280390c5200dc4408a6b08ea050c227812b020e1ebc8a3832720920ee42b7859903ae018401f8283038e2182021c14301fa00dc4408a6b08ea010c08c81d701fa18944408a6b08ea113c222832b07722a34405404381fa189401b888114d611d40a1844f20e6010c110872b065607cc406404381fa189401b888114d611d40a1844f088a41cc0a281410086271c195904907720e241b08a8d050e075c71f82091eb505160c6812720a200b45618a8d03e6216a0a1c03701fa111483983c1223e050c26184bf09d2050608380fd110229ac23a844520e60ee4546881b0281050e07e80371102)) (q (ReplayFast.packedGroup 6 0x2a43c78b6b008b02a43c780b100e2187201fc0f514ed00be15c811f0536084c07580df005e006416e8349090e039a013c82715fd0046013803f0a0a0054008804d14ee29c404e85ef0ee601141a68345009e09ac051826e809f1d3427a829907ae0a044784011804e00fc00880a9009e012c2828015045a1dcc53b8a6514e229bc266858314c615ac3f4404f8a0a0054054822d0ee21e0c3b9874d0e76013453b8a7114de341c893910f069a0e4c0e7877f04ba134c534404d804e012e0e4844e804f141400a80a90096009c026403f8a0a005405481c1007e012c026c773045900fe0e080278c22141400a80a900961dcc04e803f01d201c40df806719a21dac013404b8e76035c3ea90e280073a4400140498a3e0dd414f867b019e48fc33e8585055e04fc26b8257158202f43e081a7035a08a40524043952e29ca00dc16f045e1d8c946801a80830d440e4810b0b82170c28690bf04ed00e61f28228806706ec2438029059900c61778694805b0b8c57e402b8c1e34ca012c4b506ed008e040922c804303a430e401b8bd60b5200bc009081a130400d926d004633446178173012a005c307802105a21b7c117846910920ce40184021898217ac012802100361304011818f002e183c0b98095081a30bc004803124ee0d0c0918750804b49b40124017a4da002416784c10bd600849368017045e1abc0394023a4da0024015898100360024206802d086e00b431485d1006620fc0118cd7105900ce2e480bd0c5205641ba845d20aa19ec26b830901861a7432781df18c900b631485d1230e008c8cf84628037058400d402b8ae20b5a012c009059d006e00d802f004a07ac8494025881a30bc00d8339236233440048a2d004a21c43a8402599a2006c3bb84c1081a30bc1af834d1882002400b82b906fe0c445f18589102e015c07d401b801240fc00d80250982310400b9111042100962068c2f0982310466880090bd60a04012836d103a44dc02c4025859e00861178d68803740fc2608c410bd615cc005801b0502013200dc40d15d2025400585732376032a00bc009002e121c01c8c78802f10343058627207e192400b85eb002a15c432288990811005e00480170c4e21241884017802e1d0c2608933001217ac043819b102e20741678fe4802f189c32489330c1610342f58899002e15c400a40178f7a420c1e140098bd6103430980090096006c010801700920a8c35a402180fa00842f58613003610340da804b226e076a010c021081a18a42ec8613045e151415682b10ea900863168629081a0e141c39055247e0084220822f0f020ec2010c01b009648fc314905506ea009414f844500420acc22e84d70cf60fdc117866301b201bc156817f07ce0ec42c28157047a3b5409f910722bd0086206861308c6047c016401b8096005c004840d0bd6006c668802b008600846178ed70882214c316826b006604ec04c40338dee184c1a3826b00661d2440e881700b2400c08781e0806714e415891330d36207440b80508043010c015801b19a2012c00b8009081a17ac02081f100660084027853922661a6c40e881700a20ac47f240519d9a38f4786900b025a21ea027c749107100ce015804103e2010c004801b0096005c20685eb097e15cc08e87770fa600cc08f8051009e0ab435e8023102501461178648808300ac021851f0096005c00d8cd10bd61e7402084bf0ae604ec026404f8832013641c8634808300841b6804d0b66207440b80591f3a3d647e480411d25010e02580170012006c668840d008618ac31985730ada337c220843d09e20d3423582d3103a3f9440b861d0ee61cec28482b88087006c668804309820682021c0170bd639ca018c413185d00ae01586490096005c024402b8036005c206802b008615b48d580308087012c00b8009008601262b383ac8087184c2f5888919bd00c661780748057006c668804b002e0024309840d0bd615441d68cdf111200543f78c2f0b2a402c13588168037184c20685eb005618ac00d81b903ea0024015862b0ada15cc0258017081a17ac62c870f103a0ae422780310042205c53a81c91eb100c601585730ada012c20680090c5617ac62c870f002e207466f87a90b760b4c13580608037006c015856d0c5617ac01880430a8648e4227859d2002043a021c04b002900c6025801500960024015862b19be184c00b85730ada006c1a086330062058493340318bd60d1c018802105a601ca018c59501f6031c03289c302960784169401b8bd610343098009009600ac3158cdf006215cc0f4801a806325dc0dc831f0a05006e20686130012005c025802b0c5615cc66f87090c6617ac4bb8b270876117400d82c5059200c428081bd0716092c05a832b1e7900c6018804301fe01d200dc5eb12ee006c08080490a0609ac18f82c505920bb4018c22904d100ae01580090062337c2f58d51207900c6015804f053e111426e85c909ae011c0288031065e1c348178549017a347c06e86870c9a06a40d582890b0901462068051045e18a4309840d08d21b4c82a80232226055c09f405189ae08bc3148613053e111428f846920aa008c15691830b0a055c05e81a9027e095c3e0404f881a10dc1b8402b8fa6012c0048613081a17ac08f802b086e0144016833f06da00cc0de805d004d00b6314918700f5) (q (ReplayFast.packedGroup 6 0x26040118b8717022e0c5318b7d09ee131c2038789213d008e001802908d6004428f87ef06fe004c0118bb5177e131c8b183a480470dfc27b8023175e02cc227402389ee1c1c04b8a6b16321d3c20391f080432d8c5ad8b5d0e0e2d52004c0090025007e003926500050076008851f00321fbc1bf8013000e000c2f38ad3002e2b1400e921b159a1c1c6a28aca803b2dc405340198026001c0019265003a2b2c00c84c709a62b3412e84bd1005006600180070946499400e8acb002600642c1844f00020ae42a784f30bee33ec16d83970cfa47a4562401d802600642c180030a3e128c22780010572153c00381f924ca0794089806b0b0a018c1408b5b2436131c5ae40198006147c251844f00020ae400381f924ca2b4c5da81e50b0a1abc5cc8407027a29c200bc37f0026128c00582b901e2017a009cc8f002340fc1bd8002801f0c9403f400d94b2081c139400985f61b3c2274007a07e000c0148007001a15c42b98a71170e0ae4227800f09162e640048212801f000c3158633001a4a341bf85710572001c2b9844f0ab229c40e48b870456179c5df82e307f20bc47ac8e3d047e09143be8fbd1f923a4c12a8c7b0d7d003600381b6801303e402040078c6618ac001800d000e0dfc94683e8800f00343198007002a021c1f44007801a001c227800f05ca15641718a7713b628c42b982930011003e00686330c560ae459683e8801b113c00686330c56003c1bf855905722cb4251400f800618cc315928d0945003600380030c6618ac006837f0002451c94682b9089e075c1a2800f19e6084c1958de9021e088c0088ea7025a3b7c2748323145a00648ce802e802307a40ee400f8006001c006837f089e18cc315928d0002075c15c83451ea2003c2f38011064a0d8c7aa81a51ec100460fc810e801f000c0008015001e1f8a006c6330c5600345968352801f0bbc510400d801a0054585400d948a003415c862b0c662cb4297400d800e2a94227800d0af615cc1b387d50e761d748e689f8801b113c1de80098bf618cc0018009001a13d42bd802910521ac4137848b0f8d00365318393072e29a4253877f080609bc3e740098bf613d42bd859f0c66072484e90a50fda25ac39c82f107261954201849b094e247444e8199175d001e6b580038006001c8764003a442000c14d80090ee61cec282801500761f8c5ee804b0fa9001e006800324420a6c00487730e7600ec18787d51a0e011c1a685ef0ef2196c3a684a30f62298c13790b1002e001c1bf80130bb61aba006c00324420c3c27a85ef013e113a001c30f21da488400684a3057200ec005903f000604ec1bf8c8f0f1e1de432d9193004e0b8c0218a6a801b1be4876400780121dcc39d8d07069a1dc43c187790cb61d3421081cf04ba0034003837e801b341c2bd919300b60afa003c0110425000e00a8003000e189c06690ec800f00341948006801b005400180870ae2003400f830b04a60f2c01c400d802a000c0e88087001a05bc1148cdc801b001c001801503a215c41898229049e412414740078c8a005400185d322de0054001813b0c12182c68280870c2a09e401084330919000e00a804d001a000a002c4f9005620ac28a40038cda341400a801f158633140e08007000a03bc001800e800b001400a801f00762b0c00385e90c8a311c00e84c104161a9c02b842f081a0086074805c803b001400a801f158633140e080070bd2189c0078697096e0144677400f8076462430e87730ef2196c007802106fd003e362803705220fba003c66d033219b401d860b002a001c02c860d0c12001417c83ef0de61cd43a3800f14e20b6400e82e5149619c4526401d93c627841cb80c4801f00ec01882e305220bbc2038d81140d001e30486f3002a19b417c8006800b005400280810c2a003c01282f9060a063c011803b02f231cc00e8491024a0184027804480c3009401d80050c2a008c04082f9003a124402ec615069d009600280810c2a125c00281070c2a009402e8ebd059e02a4768405d800a0b72012c0812311003e2f48627004a007a002c627000a1fe400f4005a27212cc0438627000a2cd45ba851313024a22002c6150c4e003c429851313020012007c6150102003c17c8495003b34141ea400fa27212cc0439288800b02041b087a5092900061b98061194a15a40008373003a003c6b5806100061b6c227862119e607e4002860509d201745eb8bbd09960a82007c029064a188438f85d3001e10cc28a401d80c2000c1b9856908ca3a440338607181e187c0d98065003a01b477c8049888a17a427c8545009219ca036c5e905621a840d782ad0a6a48fc1b2406580ce01841d3806480cf0224032c37300c244d40018b4e803b0074840921305c24752030c13b207d017607b8a8e80070bac02c800100ba470c02c805d00060004236848d069e00ec85c405d8ad21eec03c830c80070c5417585690abe000c03c80c080070174662800280bb15a40d78e7f03e9000e682800280b315a4346866c80af189c8a84051a1022b0c20f404f85c611bc00487730d8a070438580370426170c2138746809b0be433640458b722202010ca6b10c60b62004c00901520082004c0450012128a022c0a90c3a011426a804d0152187423580d500d90136054878f008a1874026847d11150136054878f1516) (ReplayFast.packedGroup 5 0x43b437c800b00060004068903e80030004003898121d90006136800500020e8a002c6e3001a00140168005001e000c33c821308d603e41df4005a06a002c0018d6b14b1000600480b7000633cc0018679000e000c6a4800b00223a040298d6b0002003430385e7091e004c0d982a9000a04441ae401380a613e400981f105620ab40ea811106ca176c3aa40139a661e741c38048802313e430385e70c4e355469d848f0022119c1568226802334ec1539050801b001c00185e71a8a43b2005c003207e00a4235800f0c06003400385e700220ae436d8e811a9213e4034867f069a028493684571056002c53b8a6b14ca00fc08d8a690c520f048a8400b800640fc00780110572001c6a48e8103820d3436d8213005211ac0428003001e004415c80071a92028493682ef09f201a4740867f1056283c0058a42802343b4001903f0052004c243844f002207242828007002e006c3d78015098600642db82810df5006e01a84dd014e44b466b81d6802f40fc390903f0006001c00887af002a130c00b83250b6e006622781c906fe156417180271eb1005600185e7000e35143d784c3002e141415183af0029005e0018cf3001d0056001903f0052004c243850503ae40a463980070f5e20541098003207e001c3d784c3089e00342f3832b064e04bc1918cdd19260af40cb80b88027000c81f8011042600a400680070bce097424780131a8a260417b866280270034826864305e20454493865912190046109903f000600a40068a7714d628c4008848704ba1a7c52240118006003481f8a6b146200445328a77005211ac00385e7007e004c6a28a69023609bc1cf84a2802728c4006803f05ba041c8798eba802329dc28282130006113c003803f0026032400890e6802717ec001802908d6001c2f38d4514d2131c31f4011800600a45328505042611ac16e8107019212d41b4826f026a3b14107832b1d690036004800d042e000c044800d801a004c0018029000e0044346848e8027000c00a800701423522008c00900a900360078003002a0004003867f222a33cc0f7800c801f002405b400d8006180400a8033089e189c00385e7007a3a0427c82f9020a089c16e800e801343b400680090946001c008903f0502066400d90d48023000c165903e801b002428f80110026000c1bf87ef089e154c00c82cb001a0ba400480030a3e004c00885950fde0dfc227855300320b2c00382252436179c5b180171a8a008200cc08f00050026008851f003216543f78225000e000c8648003000e486c00e801906fe004c00f80090042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33617 : (runProg 6 (evenMask 217) (s33617,get4 s33617 0) p33617).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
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
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h28 h30 h36 h64 h68 h76 h80 h84 h87 h90 h93 h100 h104 h111 h116 h117 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s33617 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4404 u93 93),(R Z7831 u111 111),(R u1 Z4 1)⟩,⟨Z974,(R Z5228 u93 93),Z974,Z974⟩,⟨(R Z2055 u36 36),(R Z5792 u117 117),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z3045 121),(R Z6818 u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z267,(R (R (R (R Z4787 u36 36) u76 76) u90 90) u100 100),Z267,Z267⟩,⟨Z1223,(R Z5376 u90 90),Z1223,Z1223⟩,⟨(R Z2264 u36 36),Z6080,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3390,Z6976,Z3390,Z3390⟩⟩,⟨⟨Z484,(R Z4950 u90 90),Z484,Z484⟩,⟨Z1568,(R (R (R Z5526 u36 36) u93 93) u100 100),Z1568,Z1568⟩,⟨(R u121 Z2548 121),Z6416,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3689,Z7266,Z3689,Z3689⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5107 u84 84) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1802,(R (R Z5655 u36 36) u100 100),Z1802,Z1802⟩,⟨Z2833,(R Z6712 u116 116),Z2833,Z2833⟩,⟨Z3875,(R Z7593 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4524,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1049,(R (R Z5257 u36 36) u100 100),Z1049,Z1049⟩,⟨Z2136,Z5831,Z2136,Z2136⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z6847 u28 28) u68 68),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4839 u36 36) u76 76) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1358,(R (R Z5414 u90 90) u117 117),Z1358,Z1358⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6152 u104 104),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3489,Z7084,Z3489,Z3489⟩⟩,⟨⟨Z538,(R (R Z4997 u36 36) u100 100),Z538,Z538⟩,⟨Z1606,(R Z5551 u93 93),Z1606,Z1606⟩,⟨Z2618,(R Z6496 u28 28),Z2618,Z2618⟩,⟨Z3738,(R Z7358 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R (R Z5132 u36 36) u84 84) u100 100),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1895,(R (R Z5672 u36 36) u100 100),Z1895,Z1895⟩,⟨Z2884,(R Z6737 u68 68),Z2884,Z2884⟩,⟨(R (R Z4136 u84 84) u93 93),Z7629,(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4688,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1112,(R Z5324 u90 90),Z1112,Z1112⟩,⟨Z2187,(R Z5956 u68 68),Z2187,Z2187⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R Z6879 u68 68) u116 116),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4872 u76 76) u117 117),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1389,(R Z5439 u117 117),Z1389,Z1389⟩,⟨(R u126 Z2393 126),(R Z6228 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3550,Z7146,Z3550,Z3550⟩⟩,⟨⟨Z615,Z5048,Z615,Z615⟩,⟨(R u65 Z1698 65),(R (R Z5573 u93 93) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2661 u116 116),(R Z6554 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3782,(R Z7510 u116 116),Z3782,Z3782⟩⟩,⟨⟨Z864,(R Z5178 u84 84),Z864,Z864⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5690 u36 36) u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),(R Z6760 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4232,(R Z7703 u116 116),Z4232,Z4232⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),(R Z4745 u76 76),(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨(R u7 Z1145 7),(R Z5350 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2237 u111 111),(R (R Z6020 u68 68) u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3352,(R Z6898 u111 111),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z418 65),(R Z4914 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5480,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2427,Z6352,Z2427,Z2427⟩,⟨Z3633,Z7216,Z3633,Z3633⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z5077 u84 84) u90 90),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1755,(R (R Z5593 u36 36) u100 100),Z1755,Z1755⟩,⟨Z2738,(R Z6620 u111 111),Z2738,Z2738⟩,⟨Z3829,(R Z7566 u116 116),Z3829,Z3829⟩⟩,⟨⟨Z917,(R Z5199 u90 90),Z917,Z917⟩,⟨(R u7 Z1986 7),(R (R Z5706 u36 36) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),(R Z6799 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4308 u90 90),(R (R Z7754 u28 28) u104 104),(R Z4308 u90 90),(R Z4308 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4418 u93 93),(R (R Z7844 u104 104) u116 116),(R u1 Z12 1)⟩,⟨Z982,(R Z5234 u93 93),Z982,Z982⟩,⟨(R u57 Z2095 57),Z5801,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3055 121),(R Z6823 u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z271,(R (R Z4797 u76 76) u90 90),Z271,Z271⟩,⟨(R (R Z1230 u84 84) u87 87),(R Z5380 u90 90),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2274,Z6100,Z2274,Z2274⟩,⟨Z3425,(R Z6990 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4956,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1577,(R (R (R Z5530 u36 36) u93 93) u100 100),Z1577,Z1577⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6440 u111 111),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3707,(R Z7278 u104 104),Z3707,Z3707⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1813 u100 100),(R (R Z5660 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2850,(R Z6717 u68 68),Z2850,Z2850⟩,⟨Z3883,(R Z7603 u116 116),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4596,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z5289,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5842,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6853 u68 68) u111 111),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4843 u36 36) u76 76) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1369,(R Z5421 u93 93),Z1369,Z1369⟩,⟨(R Z2344 u111 111),Z6180,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3501,Z7096,Z3501,Z3501⟩⟩,⟨⟨(R Z544 u76 76),Z5002,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u80 Z1640 80),(R Z5558 u93 93),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2630,(R Z6516 u104 104),Z2630,Z2630⟩,⟨Z3753,(R Z7393 u116 116),Z3753,Z3753⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5136 u36 36) u84 84) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1919,(R (R Z5677 u36 36) u100 100),Z1919,Z1919⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6744 u68 68),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨(R Z4156 u84 84),Z7637,(R Z4156 u84 84),(R Z4156 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4704,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1121,(R (R Z5330 u90 90) u93 93),Z1121,Z1121⟩,⟨Z2196,(R Z5976 u68 68),Z2196,Z2196⟩,⟨Z3317,Z6885,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z338 7),(R Z4883 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1393,(R (R Z5445 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2405,Z6248,Z2405,Z2405⟩,⟨Z3569,(R Z7158 u104 104),Z3569,Z3569⟩⟩,⟨⟨Z623,(R (R Z5057 u84 84) u90 90),Z623,Z623⟩,⟨(R u65 Z1704 65),(R Z5578 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2665,(R (R Z6564 u28 28) u116 116),Z2665,Z2665⟩,⟨Z3789,Z7516,Z3789,Z3789⟩⟩,⟨⟨Z879,(R Z5185 u84 84),Z879,Z879⟩,⟨Z1960,(R (R (R Z5694 u36 36) u100 100) u117 117),Z1960,Z1960⟩,⟨(R u121 Z2950 121),(R Z6766 u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4256 u90 90),(R (R Z7725 u104 104) u116 116),(R Z4256 u90 90),(R Z4256 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4750 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,(R (R (R Z5355 u36 36) u90 90) u100 100),Z1182,Z1182⟩,⟨(R Z2241 u111 111),Z6032,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3359,Z6904,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z427 65),Z4927,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5505 u117 117),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6364 u28 28),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3645,(R Z7222 u104 104),Z3645,Z3645⟩⟩,⟨⟨Z687,(R (R Z5086 u84 84) u90 90),Z687,Z687⟩,⟨(R Z1759 u100 100),(R (R Z5597 u36 36) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u126 Z2809 126),(R Z6644 u111 111),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3837,Z7574,Z3837,Z3837⟩⟩,⟨⟨(R Z938 u3 3),(R (R Z5204 u90 90) u117 117),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u7 Z1993 7),Z5727,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6804 u68 68) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4352,(R (R Z7764 u28 28) u116 116),Z4352,Z4352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4464,(R (R Z7852 u111 111) u116 116),(R u1 Z16 1)⟩,⟨Z1023,(R (R Z5249 u36 36) u100 100),Z1023,Z1023⟩,⟨(R u121 Z2117 121),Z5815,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3059 121),(R Z6830 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z290,(R (R Z4816 u76 76) u93 93),Z290,Z290⟩,⟨(R u57 Z1239 57),(R Z5387 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2291 u76 76),Z6120,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3439,(R Z6997 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z496,(R Z4972 u93 93),Z496,Z496⟩,⟨Z1586,(R Z5537 u93 93),Z1586,Z1586⟩,⟨Z2592,(R Z6456 u28 28),Z2592,Z2592⟩,⟨Z3713,(R Z7288 u116 116),Z3713,Z3713⟩⟩,⟨⟨(R u80 Z788 80),(R (R (R Z5115 u36 36) u84 84) u100 100),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1817,(R (R Z5664 u36 36) u100 100),Z1817,Z1817⟩,⟨Z2859,(R Z6722 u68 68),Z2859,Z2859⟩,⟨(R (R (R Z4004 u36 36) u76 76) u100 100),Z7614,(R (R (R Z4004 u36 36) u76 76) u100 100),(R (R (R Z4004 u36 36) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4620,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,(R (R (R Z5315 u36 36) u90 90) u100 100),Z1079,Z1079⟩,⟨Z2171,Z5860,Z2171,Z2171⟩,⟨(R u126 Z3205 126),(R (R Z6858 u68 68) u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4862 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1375,(R Z5426 u93 93),Z1375,Z1375⟩,⟨(R u126 Z2377 126),(R Z6194 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3517,(R Z7105 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z555,Z5013,Z555,Z555⟩,⟨(R u1 Z1663 1),(R (R Z5562 u93 93) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2651,(R Z6534 u28 28),Z2651,Z2651⟩,⟨Z3759,Z7492,Z3759,Z3759⟩⟩,⟨⟨(R u65 Z843 65),(R Z5145 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1923 u117 117),(R (R Z5681 u36 36) u100 100),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6750 u68 68),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,⟨(R Z4172 u84 84),(R Z7643 u28 28),(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4716 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1127 u94 94),(R (R Z5335 u90 90) u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2207,(R (R Z5990 u28 28) u68 68),Z2207,Z2207⟩,⟨Z3322,Z6890,Z3322,Z3322⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4900 u76 76) u117 117),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5449 u36 36) u100 100),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2411,Z6260,Z2411,Z2411⟩,⟨Z3579,(R Z7168 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z5061 u36 36) u84 84) u100 100),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1729,(R (R Z5583 u93 93) u117 117),Z1729,Z1729⟩,⟨Z2671,Z6576,Z2671,Z2671⟩,⟨Z3806,(R (R Z7529 u28 28) u116 116),Z3806,Z3806⟩⟩,⟨⟨Z897,(R Z5190 u84 84),Z897,Z897⟩,⟨(R Z1972 u104 104),(R (R (R Z5698 u36 36) u100 100) u117 117),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2954 121),(R Z6773 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R (R Z4268 u36 36) u90 90) u100 100),(R (R Z7738 u28 28) u111 111),(R (R (R Z4268 u36 36) u90 90) u100 100),(R (R (R Z4268 u36 36) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R (R Z4756 u36 36) u76 76) u84 84) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1195,(R (R (R (R Z5359 u36 36) u90 90) u100 100) u117 117),Z1195,Z1195⟩,⟨Z2246,Z6052,Z2246,Z2246⟩,⟨Z3376,Z6911,Z3376,Z3376⟩⟩,⟨⟨Z440,(R Z4939 u90 90),Z440,Z440⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5513 u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2507,(R Z6384 u104 104),Z2507,Z2507⟩,⟨Z3661,Z7241,Z3661,Z3661⟩⟩,⟨⟨Z696,(R (R (R Z5090 u36 36) u84 84) u100 100),Z696,Z696⟩,⟨Z1763,Z5631,Z1763,Z1763⟩,⟨(R u126 Z2816 126),(R Z6668 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3858,Z7581,Z3858,Z3858⟩⟩,⟨⟨Z958,(R Z5208 u93 93),Z958,Z958⟩,⟨(R u71 Z2016 71),Z5759,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),(R (R Z6808 u28 28) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4372 u93 93),(R (R Z7810 u104 104) u116 116),(R Z4372 u93 93),(R Z4372 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4488 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1041,(R (R Z5253 u36 36) u100 100),Z1041,Z1041⟩,⟨(R u121 Z2125 121),Z5820,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z6837 u68 68) u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z295,(R Z4829 u76 76),Z295,Z295⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5399 u90 90) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2295,(R Z6132 u28 28),Z2295,Z2295⟩,⟨Z3446,(R Z7043 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z515 u3 3),(R (R Z4991 u36 36) u100 100),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R (R Z1601 u87 87) u93 93),(R Z5544 u93 93),(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨(R Z2610 u116 116),(R Z6476 u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3732,Z7316,Z3732,Z3732⟩⟩,⟨⟨(R u80 Z800 80),(R (R (R Z5127 u36 36) u84 84) u100 100),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1885,(R (R (R Z5668 u36 36) u100 100) u117 117),Z1885,Z1885⟩,⟨(R (R Z2875 u87 87) u117 117),(R (R Z6726 u68 68) u104 104),(R (R Z2875 u87 87) u117 117),(R (R Z2875 u87 87) u117 117)⟩,⟨(R Z4124 u84 84),(R Z7621 u116 116),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4646,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1105,(R Z5320 u90 90),Z1105,Z1105⟩,⟨Z2180,Z5868,Z2180,Z2180⟩,⟨Z3231,(R (R Z6869 u68 68) u104 104),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z326 71),(R Z4866 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1384,(R (R Z5431 u36 36) u100 100),Z1384,Z1384⟩,⟨(R u126 Z2386 126),Z6208,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3524,(R Z7126 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z603,Z5019,Z603,Z603⟩,⟨(R u65 Z1689 65),(R Z5567 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2657,(R Z6544 u28 28),Z2657,Z2657⟩,⟨Z3775,Z7500,Z3775,Z3775⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5168 u84 84) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1931,(R (R Z5685 u36 36) u100 100),Z1931,Z1931⟩,⟨(R u57 Z2939 57),(R (R Z6754 u28 28) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4188 u84 84),Z7669,(R Z4188 u84 84),(R Z4188 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4732,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5340 u36 36) u90 90) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2219,(R Z6004 u68 68),Z2219,Z2219⟩,⟨Z3333,Z6894,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4907 u84 84) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u30 Z1453 30),(R (R Z5453 u36 36) u100 100),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2418,(R Z6276 u104 104),Z2418,Z2418⟩,⟨Z3611,Z7203,Z3611,Z3611⟩⟩,⟨⟨Z652,(R (R Z5073 u84 84) u90 90),Z652,Z652⟩,⟨(R Z1738 u36 36),(R (R Z5589 u36 36) u100 100),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2679,(R Z6596 u116 116),Z2679,Z2679⟩,⟨Z3824,(R (R Z7559 u104 104) u116 116),Z3824,Z3824⟩⟩,⟨⟨(R Z913 u84 84),(R Z5195 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1976 u104 104),(R (R (R Z5702 u36 36) u100 100) u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2958 121),(R Z6794 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4292 u90 90),(R (R Z7743 u28 28) u104 104),(R Z4292 u90 90),(R Z4292 u90 90)⟩⟩⟩,⟨⟨⟨Z247,(R (R (R Z4772 u36 36) u76 76) u100 100),Z247,Z247⟩,⟨Z1206,(R Z5366 u90 90),Z1206,Z1206⟩,⟨Z2254,(R Z6064 u28 28),Z2254,Z2254⟩,⟨Z3384,Z6955,Z3384,Z3384⟩⟩,⟨⟨Z456,(R Z4945 u90 90),Z456,Z456⟩,⟨Z1557,(R (R (R Z5522 u36 36) u93 93) u100 100),Z1557,Z1557⟩,⟨(R u121 Z2535 121),Z6404,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3668,(R Z7253 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5102 u84 84) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1787 u3 3) u36 36),(R Z5649 u117 117),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨Z2826,(R Z6688 u104 104),Z2826,Z2826⟩,⟨Z3862,(R Z7589 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R (R Z5223 u36 36) u93 93) u100 100),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z2044,Z5772,Z2044,Z2044⟩,⟨(R u57 Z3030 57),(R Z6814 u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4392 u93 93),Z7822,(R Z4392 u93 93),(R Z4392 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4408 u93 93) u117 117),(R (R Z7835 u104 104) u116 116),(R u1 Z5 1)⟩,⟨Z976,(R Z5229 u93 93),Z976,Z976⟩,⟨Z2083,Z5795,Z2083,Z2083⟩,⟨(R u121 Z3046 121),(R (R Z6819 u28 28) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z268,(R (R Z4793 u76 76) u90 90),Z268,Z268⟩,⟨Z1224,(R Z5377 u90 90),Z1224,Z1224⟩,⟨(R Z2267 u36 36),(R Z6084 u104 104),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3413,Z6978,Z3413,Z3413⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4951 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1569,(R (R (R Z5527 u36 36) u93 93) u100 100),Z1569,Z1569⟩,⟨(R Z2556 u117 117),Z6424,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3690,(R Z7267 u104 104),Z3690,Z3690⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5108 u84 84) u93 93),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1803,(R (R Z5656 u36 36) u100 100),Z1803,Z1803⟩,⟨Z2836,(R Z6713 u68 68),Z2836,Z2836⟩,⟨Z3880,(R (R Z7594 u28 28) u111 111),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4548,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1070 u87 87) u93 93),Z5267,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2151,(R Z5832 u117 117),Z2151,Z2151⟩,⟨(R Z3120 u128 128),(R Z6849 u68 68),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4840 u36 36) u76 76) u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1363 u28 28),(R Z5418 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6160 u111 111),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3491,Z7091,Z3491,Z3491⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4999 u36 36) u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u30 Z1608 30),(R Z5554 u93 93),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2619,Z6500,Z2619,Z2619⟩,⟨Z3739,(R (R Z7360 u28 28) u116 116),Z3739,Z3739⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R (R Z5133 u36 36) u84 84) u100 100),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1897,(R (R Z5673 u36 36) u100 100),Z1897,Z1897⟩,⟨Z2885,(R (R Z6738 u28 28) u68 68),Z2885,Z2885⟩,⟨(R Z4140 u84 84),(R (R Z7630 u111 111) u116 116),(R Z4140 u84 84),(R Z4140 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4692,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,(R (R Z5327 u90 90) u93 93),Z1114,Z1114⟩,⟨Z2188,(R Z5960 u68 68),Z2188,Z2188⟩,⟨(R Z3259 u128 128),(R (R Z6882 u68 68) u111 111),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z334,(R Z4875 u76 76),Z334,Z334⟩,⟨Z1390,Z5442,Z1390,Z1390⟩,⟨(R u126 Z2394 126),Z6232,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3551,(R Z7147 u104 104),Z3551,Z3551⟩⟩,⟨⟨Z618,Z5050,Z618,Z618⟩,⟨(R u65 Z1700 65),(R Z5574 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2662 u116 116),(R (R Z6558 u28 28) u111 111),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3784,(R Z7512 u28 28),Z3784,Z3784⟩⟩,⟨⟨Z868,(R Z5180 u84 84),Z868,Z868⟩,⟨Z1956,(R (R Z5691 u36 36) u100 100),Z1956,Z1956⟩,⟨(R u57 Z2947 57),(R (R Z6761 u68 68) u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4240 u117 117),Z7714,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),(R Z4746 u76 76),(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨(R u7 Z1146 7),(R (R (R Z5352 u36 36) u90 90) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2238 u111 111),(R (R Z6024 u68 68) u116 116),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3353,(R Z6899 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z421 65),(R Z4921 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5481,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2454,Z6356,Z2454,Z2454⟩,⟨Z3635,(R Z7217 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z5081 u84 84) u90 90),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1756,(R (R (R Z5594 u36 36) u100 100) u117 117),Z1756,Z1756⟩,⟨(R (R Z2740 u54 54) u61 61),Z6628,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3830,(R Z7568 u28 28),Z3830,Z3830⟩⟩,⟨⟨Z924,(R Z5200 u90 90),Z924,Z924⟩,⟨(R u7 Z1987 7),(R (R Z5707 u36 36) u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),(R Z6800 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4312 u90 90),(R (R Z7757 u28 28) u116 116),(R Z4312 u90 90),(R Z4312 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4420 u93 93),(R (R Z7848 u104 104) u116 116),(R u1 Z13 1)⟩,⟨Z983,(R (R Z5235 u36 36) u100 100),Z983,Z983⟩,⟨(R u57 Z2102 57),Z5806,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3056 121),(R Z6825 u68 68),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z285,(R (R Z4798 u76 76) u90 90),Z285,Z285⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5381 u90 90),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2280,Z6104,Z2280,Z2280⟩,⟨Z3427,(R Z6993 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z491 u90 90),(R Z4966 u93 93),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1578,(R (R (R Z5531 u36 36) u93 93) u100 100),Z1578,Z1578⟩,⟨(R (R Z2582 u54 54) u58 58),Z6448,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3708,Z7279,Z3708,Z3708⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5112 u84 84) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1814 u100 100),(R (R Z5661 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2851,(R Z6718 u68 68),Z2851,Z2851⟩,⟨Z3884,Z7606,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4603,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,Z5295,Z1076,Z1076⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5847 u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3197 126),(R (R Z6854 u68 68) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4846 u36 36) u76 76) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1370,(R Z5422 u93 93),Z1370,Z1370⟩,⟨(R Z2345 u111 111),Z6184,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3503,(R Z7097 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z545,Z5007,Z545,Z545⟩,⟨(R u80 Z1649 80),(R Z5559 u93 93),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2632,(R Z6524 u111 111),Z2632,Z2632⟩,⟨Z3754,Z7489,Z3754,Z3754⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5137 u36 36) u84 84) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1920 u117 117),(R (R Z5678 u36 36) u100 100),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z6745 u68 68) u111 111),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R Z4160 u84 84),(R Z7638 u104 104),(R Z4160 u84 84),(R Z4160 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4707,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1123 u94 94),(R (R Z5331 u90 90) u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2198,(R Z5980 u68 68),Z2198,Z2198⟩,⟨Z3318,Z6887,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4885 u76 76) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1427,(R (R Z5446 u36 36) u100 100),Z1427,Z1427⟩,⟨Z2407,Z6252,Z2407,Z2407⟩,⟨Z3570,(R Z7161 u116 116),Z3570,Z3570⟩⟩,⟨⟨Z625,(R Z5058 u84 84),Z625,Z625⟩,⟨Z1706,(R Z5579 u93 93),Z1706,Z1706⟩,⟨Z2667,(R Z6566 u28 28),Z2667,Z2667⟩,⟨Z3801,Z7518,Z3801,Z3801⟩⟩,⟨⟨Z882,(R (R Z5187 u84 84) u117 117),Z882,Z882⟩,⟨Z1968,(R (R Z5695 u36 36) u100 100),Z1968,Z1968⟩,⟨(R u121 Z2951 121),(R Z6767 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4260 u90 90) u93 93),(R Z7727 u111 111),(R (R Z4260 u90 90) u93 93),(R (R Z4260 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4751 u76 76) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1183,(R (R (R Z5356 u36 36) u90 90) u100 100),Z1183,Z1183⟩,⟨Z2242,Z6036,Z2242,Z2242⟩,⟨Z3372,Z6905,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z428 65),Z4935,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R (R Z5509 u36 36) u93 93) u100 100),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6368,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3647,Z7223,Z3647,Z3647⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z5087 u84 84) u90 90),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1760 u100 100),Z5616,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 Z2812 126),Z6652,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3839,Z7577,Z3839,Z3839⟩⟩,⟨⟨(R Z940 u3 3),(R Z5205 u90 90),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u7 Z1995 7),(R Z5728 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6805 u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4356 u117 117),(R (R (R Z7766 u28 28) u111 111) u116 116),(R Z4356 u117 117),(R Z4356 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4472 u36 36) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1027,(R (R Z5250 u36 36) u100 100),Z1027,Z1027⟩,⟨(R u121 Z2119 121),Z5817,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3060 121),(R Z6832 u68 68),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z292,(R (R Z4818 u76 76) u93 93),Z292,Z292⟩,⟨(R u57 Z1248 57),(R Z5389 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6124,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3441,(R (R Z7029 u104 104) u116 116),Z3441,Z3441⟩⟩,⟨⟨Z499,(R Z4977 u93 93),Z499,Z499⟩,⟨Z1589,(R (R Z5538 u93 93) u117 117),Z1589,Z1589⟩,⟨Z2605,Z6460,Z2605,Z2605⟩,⟨Z3715,Z7289,Z3715,Z3715⟩⟩,⟨⟨(R u80 Z794 80),(R Z5119 u84 84),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1871,(R (R Z5665 u36 36) u100 100),Z1871,Z1871⟩,⟨Z2868,(R Z6723 u68 68),Z2868,Z2868⟩,⟨(R Z4060 u90 90),(R Z7615 u111 111),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4630,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,(R Z5316 u90 90),Z1082,Z1082⟩,⟨Z2173,(R Z5864 u117 117),Z2173,Z2173⟩,⟨(R u126 Z3207 126),(R Z6863 u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4863 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1376,(R (R Z5427 u93 93) u117 117),Z1376,Z1376⟩,⟨(R u126 Z2380 126),(R Z6196 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3519,Z7114,Z3519,Z3519⟩⟩,⟨⟨Z561,Z5015,Z561,Z561⟩,⟨(R u1 Z1666 1),(R Z5563 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2652,(R Z6536 u28 28),Z2652,Z2652⟩,⟨Z3760,Z7494,Z3760,Z3760⟩⟩,⟨⟨(R u65 Z845 65),(R Z5146 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,(R (R Z5682 u36 36) u100 100),Z1924,Z1924⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6751 u68 68),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,⟨(R (R Z4176 u84 84) u117 117),(R Z7648 u28 28),(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4720 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1128 u94 94),(R (R (R Z5336 u90 90) u93 93) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2209,(R (R Z5992 u28 28) u68 68),Z2209,Z2209⟩,⟨Z3326,(R Z6891 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z363 71),(R Z4901 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5450 u36 36) u100 100) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2413,Z6264,Z2413,Z2413⟩,⟨Z3608,Z7179,Z3608,Z3608⟩⟩,⟨⟨(R Z649 u93 93),(R Z5064 u84 84),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1731,(R Z5585 u93 93),Z1731,Z1731⟩,⟨Z2673,Z6580,Z2673,Z2673⟩,⟨Z3808,Z7535,Z3808,Z3808⟩⟩,⟨⟨Z909,(R Z5191 u84 84),Z909,Z909⟩,⟨(R Z1973 u104 104),(R (R Z5699 u36 36) u100 100),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2955 121),(R (R Z6774 u68 68) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4272 u90 90),(R (R Z7739 u28 28) u116 116),(R Z4272 u90 90),(R Z4272 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4760 u76 76) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1200,(R (R (R Z5360 u36 36) u90 90) u100 100),Z1200,Z1200⟩,⟨Z2248,Z6056,Z2248,Z2248⟩,⟨Z3378,(R Z6912 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z450,(R (R (R Z4940 u36 36) u90 90) u100 100),Z450,Z450⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5518 u93 93),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u57 Z2509 57),(R Z6392 u111 111),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3663,Z7244,Z3663,Z3663⟩⟩,⟨⟨(R Z703 u94 94),(R Z5091 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1764 u100 100),(R Z5643 u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 Z2818 126),Z6672,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3859,Z7584,Z3859,Z3859⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z5210 u36 36) u100 100),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u71 Z2019 71),Z5765,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),(R Z6809 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R (R Z4374 u36 36) u93 93) u100 100),(R Z7813 u116 116),(R (R (R Z4374 u36 36) u93 93) u100 100),(R (R (R Z4374 u36 36) u93 93) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4496 u36 36) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1044,(R (R (R Z5254 u36 36) u100 100) u117 117),Z1044,Z1044⟩,⟨(R u121 Z2126 121),Z5827,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6842 u28 28) u68 68),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z296,(R (R Z4834 u76 76) u117 117),Z296,Z296⟩,⟨(R u30 Z1305 30),(R Z5400 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2306,Z6136,Z2306,Z2306⟩,⟨Z3447,Z7044,Z3447,Z3447⟩⟩,⟨⟨(R Z518 u3 3),(R (R Z4992 u36 36) u100 100),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R (R Z1603 u87 87) u93 93),(R Z5546 u93 93),(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,⟨Z2611,(R Z6484 u111 111),Z2611,Z2611⟩,⟨Z3733,(R Z7322 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u80 Z804 80),(R (R (R Z5128 u36 36) u84 84) u100 100),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1888,(R (R Z5669 u36 36) u100 100),Z1888,Z1888⟩,⟨(R Z2876 u87 87),(R (R Z6728 u68 68) u111 111),(R Z2876 u87 87),(R Z2876 u87 87)⟩,⟨(R (R Z4128 u84 84) u90 90),Z7622,(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4648,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1106,(R Z5321 u90 90),Z1106,Z1106⟩,⟨Z2183,(R Z5869 u117 117),Z2183,Z2183⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6871 u68 68) u111 111),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4867 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1386,Z5432,Z1386,Z1386⟩,⟨(R u126 Z2388 126),Z6212,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3545,(R Z7128 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z606,Z5020,Z606,Z606⟩,⟨(R u65 Z1692 65),(R (R Z5568 u93 93) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,(R Z6548 u28 28),Z2658,Z2658⟩,⟨Z3776,Z7501,Z3776,Z3776⟩⟩,⟨⟨(R u65 Z853 65),(R Z5169 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1937,(R (R Z5686 u36 36) u100 100),Z1937,Z1937⟩,⟨(R u57 Z2940 57),(R Z6755 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4192 u90 90),Z7672,(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨Z155,(R Z4734 u76 76),Z155,Z155⟩,⟨(R u7 Z1139 7),(R Z5342 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2223,(R Z6008 u68 68),Z2223,Z2223⟩,⟨Z3335,Z6895,Z3335,Z3335⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4909 u36 36) u84 84) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1455 30),Z5456,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2422,(R Z6284 u111 111),Z2422,Z2422⟩,⟨Z3613,Z7204,Z3613,Z3613⟩⟩,⟨⟨Z657,(R (R (R Z5074 u84 84) u90 90) u93 93),Z657,Z657⟩,⟨Z1743,(R (R Z5590 u36 36) u100 100),Z1743,Z1743⟩,⟨Z2681,Z6600,Z2681,Z2681⟩,⟨Z3825,(R Z7561 u111 111),Z3825,Z3825⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5196 u36 36) u90 90) u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1977,(R (R (R Z5703 u36 36) u100 100) u117 117),Z1977,Z1977⟩,⟨(R u121 Z2959 121),(R Z6795 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4295 u90 90),(R Z7750 u28 28),(R Z4295 u90 90),(R Z4295 u90 90)⟩⟩⟩,⟨⟨⟨Z261,(R Z4774 u76 76),Z261,Z261⟩,⟨Z1207,(R Z5370 u90 90),Z1207,Z1207⟩,⟨Z2255,Z6068,Z2255,Z2255⟩,⟨Z3385,(R Z6957 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z459,(R Z4946 u90 90),Z459,Z459⟩,⟨Z1560,(R (R (R Z5523 u36 36) u93 93) u100 100),Z1560,Z1560⟩,⟨(R u121 Z2541 121),Z6408,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3670,(R (R Z7254 u28 28) u111 111),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z5103 u36 36) u84 84) u93 93) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1788 u3 3) u36 36),Z5651,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2827,(R Z6692 u111 111),Z2827,Z2827⟩,⟨Z3863,(R Z7590 u28 28),Z3863,Z3863⟩⟩,⟨⟨(R Z969 u87 87),(R Z5224 u93 93),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z2052 u36 36),Z5787,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z3031 57),(R (R Z6815 u68 68) u111 111),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4400 u93 93),(R Z7828 u116 116),(R Z4400 u93 93),(R Z4400 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4412 u93 93),(R Z7838 u116 116),(R u1 Z6 1)⟩,⟨Z977,(R Z5230 u93 93),Z977,Z977⟩,⟨(R u57 Z2086 57),Z5796,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3047 121),(R Z6820 u68 68),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z269,(R (R Z4794 u76 76) u90 90),Z269,Z269⟩,⟨Z1228,(R (R Z5378 u90 90) u117 117),Z1228,Z1228⟩,⟨Z2269,(R Z6092 u111 111),Z2269,Z2269⟩,⟨Z3422,(R Z6980 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R Z488 u76 76),Z4953,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1571,(R (R (R (R Z5528 u36 36) u93 93) u100 100) u117 117),Z1571,Z1571⟩,⟨Z2560,Z6428,Z2560,Z2560⟩,⟨Z3691,(R Z7270 u116 116),Z3691,Z3691⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5109 u84 84) u93 93),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1805,(R (R Z5658 u36 36) u100 100),Z1805,Z1805⟩,⟨Z2842,(R Z6714 u68 68),Z2842,Z2842⟩,⟨Z3881,(R (R Z7595 u28 28) u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4584,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z5271,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5834 u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6850 u68 68),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4841 u36 36) u76 76) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1364 u28 28),(R (R (R Z5419 u36 36) u93 93) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6168,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3498,(R Z7092 u111 111),Z3498,Z3498⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z5000 u36 36) u100 100),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1637,(R (R Z5555 u93 93) u117 117),Z1637,Z1637⟩,⟨Z2620,Z6508,Z2620,Z2620⟩,⟨Z3750,(R Z7367 u111 111),Z3750,Z3750⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R (R (R Z5134 u36 36) u84 84) u100 100) u117 117),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1899,(R (R Z5675 u36 36) u100 100),Z1899,Z1899⟩,⟨Z2888,(R Z6739 u68 68),Z2888,Z2888⟩,⟨(R (R (R Z4144 u36 36) u84 84) u100 100),(R Z7631 u111 111),(R (R (R Z4144 u36 36) u84 84) u100 100),(R (R (R Z4144 u36 36) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4696 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1115,(R (R (R (R Z5328 u36 36) u90 90) u93 93) u100 100),Z1115,Z1115⟩,⟨Z2189,(R Z5964 u68 68),Z2189,Z2189⟩,⟨(R (R Z3260 u111 111) u128 128),(R (R Z6883 u68 68) u116 116),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4876 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1391,(R (R Z5443 u36 36) u100 100),Z1391,Z1391⟩,⟨Z2402,Z6240,Z2402,Z2402⟩,⟨Z3564,(R Z7150 u116 116),Z3564,Z3564⟩⟩,⟨⟨Z620,(R Z5053 u117 117),Z620,Z620⟩,⟨(R u65 Z1701 65),(R Z5576 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2663 u116 116),(R (R Z6560 u28 28) u111 111),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3786,Z7513,Z3786,Z3786⟩⟩,⟨⟨Z875,(R Z5181 u84 84),Z875,Z875⟩,⟨Z1957,(R (R Z5692 u36 36) u100 100),Z1957,Z1957⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6762 u68 68) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4244,(R Z7715 u111 111),Z4244,Z4244⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u36 36),(R (R Z4747 u76 76) u117 117),(R (R Z166 u3 3) u36 36),(R (R Z166 u3 3) u36 36)⟩,⟨(R u7 Z1148 7),(R (R (R Z5353 u36 36) u90 90) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2239,(R Z6028 u68 68),Z2239,Z2239⟩,⟨Z3355,Z6900,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z422 65),(R Z4923 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5487,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2459,Z6360,Z2459,Z2459⟩,⟨Z3642,Z7219,Z3642,Z3642⟩⟩,⟨⟨(R u80 Z682 80),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1757,(R (R Z5595 u36 36) u100 100),Z1757,Z1757⟩,⟨(R (R Z2741 u54 54) u61 61),Z6632,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3833,Z7570,Z3833,Z3833⟩⟩,⟨⟨Z926,(R Z5201 u90 90),Z926,Z926⟩,⟨(R u7 Z1990 7),Z5714,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2964 121),(R Z6802 u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4316 u93 93),(R (R (R Z7761 u28 28) u104 104) u116 116),(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4448,(R (R Z7849 u111 111) u116 116),(R u1 Z14 1)⟩,⟨Z986,(R (R Z5247 u36 36) u100 100),Z986,Z986⟩,⟨(R u121 Z2112 121),Z5810,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3057 121),(R (R Z6826 u68 68) u111 111),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z287,(R Z4803 u76 76),Z287,Z287⟩,⟨(R Z1232 u87 87),(R Z5382 u90 90),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R Z2289 u100 100),Z6108,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3428,(R Z6995 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4967 u36 36) u93 93) u100 100),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1579,(R Z5534 u93 93),Z1579,Z1579⟩,⟨(R (R Z2585 u54 54) u58 58),Z6452,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3710,(R (R Z7285 u104 104) u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5113 u84 84) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1815 u100 100),(R (R Z5662 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2856,(R Z6719 u68 68),Z2856,Z2856⟩,⟨Z3885,Z7612,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4616,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,Z5311,Z1077,Z1077⟩,⟨Z2164,Z5854,Z2164,Z2164⟩,⟨(R u126 Z3198 126),(R Z6855 u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R (R Z4847 u36 36) u76 76) u100 100),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1372,(R Z5423 u93 93),Z1372,Z1372⟩,⟨Z2346,Z6188,Z2346,Z2346⟩,⟨Z3505,Z7103,Z3505,Z3505⟩⟩,⟨⟨Z548,(R Z5008 u117 117),Z548,Z548⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5560 u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2634,(R Z6528 u116 116),Z2634,Z2634⟩,⟨Z3756,Z7490,Z3756,Z3756⟩⟩,⟨⟨(R u1 Z823 1),(R Z5140 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1921 u117 117),(R (R Z5679 u36 36) u100 100),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z6746 u68 68) u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨(R Z4168 u84 84),Z7639,(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4708,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1124 u94 94),(R (R Z5332 u90 90) u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2200,(R Z5984 u68 68),Z2200,Z2200⟩,⟨Z3319,Z6888,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z341 7),(R Z4888 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5447 u36 36) u100 100),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2408,(R Z6254 u28 28),Z2408,Z2408⟩,⟨Z3572,(R (R Z7165 u104 104) u116 116),Z3572,Z3572⟩⟩,⟨⟨Z629,(R (R Z5059 u84 84) u93 93),Z629,Z629⟩,⟨Z1712,(R Z5580 u93 93),Z1712,Z1712⟩,⟨Z2668,(R Z6568 u28 28),Z2668,Z2668⟩,⟨Z3803,(R Z7520 u116 116),Z3803,Z3803⟩⟩,⟨⟨Z885,(R (R Z5188 u84 84) u117 117),Z885,Z885⟩,⟨Z1969,(R (R Z5696 u36 36) u100 100),Z1969,Z1969⟩,⟨(R u121 Z2952 121),(R Z6770 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4264 u90 90),(R Z7735 u28 28),(R Z4264 u90 90),(R Z4264 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1189,(R (R (R Z5357 u36 36) u90 90) u100 100),Z1189,Z1189⟩,⟨Z2243,Z6040,Z2243,Z2243⟩,⟨Z3373,Z6906,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z430 65),(R Z4937 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5511 u93 93),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u80 Z2493 80),Z6376,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3649,Z7227,Z3649,Z3649⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z5088 u84 84) u93 93),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R Z1761 u100 100),(R Z5621 u117 117),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 Z2813 126),(R Z6656 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3840,(R Z7578 u28 28),Z3840,Z3840⟩⟩,⟨⟨(R Z942 u3 3),(R Z5206 u90 90),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u7 Z1996 7),Z5729,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,(R Z6806 u68 68),Z3018,Z3018⟩,⟨Z4360,(R (R Z7768 u28 28) u116 116),Z4360,Z4360⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z4475 u36 36) u100 100),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1032,(R (R Z5251 u36 36) u100 100),Z1032,Z1032⟩,⟨(R u121 Z2121 121),Z5818,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3071,(R Z6833 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z293,(R (R (R Z4822 u76 76) u93 93) u117 117),Z293,Z293⟩,⟨(R u121 Z1276 121),(R (R Z5393 u90 90) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6128,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3443,(R Z7032 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z503,(R Z4978 u93 93),Z503,Z503⟩,⟨Z1598,(R Z5541 u93 93),Z1598,Z1598⟩,⟨(R Z2607 u116 116),Z6468,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3716,Z7308,Z3716,Z3716⟩⟩,⟨⟨(R u80 Z798 80),(R Z5121 u84 84),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1876,(R (R Z5666 u36 36) u100 100),Z1876,Z1876⟩,⟨(R (R Z2873 u87 87) u117 117),(R Z6724 u68 68),(R (R Z2873 u87 87) u117 117),(R (R Z2873 u87 87) u117 117)⟩,⟨(R Z4068 u93 93),Z7617,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨Z35,Z4640,Z35,Z35⟩,⟨Z1088,(R Z5317 u90 90),Z1088,Z1088⟩,⟨Z2175,Z5866,Z2175,Z2175⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6865 u68 68),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4864 u76 76) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1379,(R Z5428 u93 93),Z1379,Z1379⟩,⟨(R u126 Z2382 126),Z6200,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3521,Z7120,Z3521,Z3521⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z5016,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u1 Z1672 1),(R Z5565 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2655,(R Z6538 u28 28),Z2655,Z2655⟩,⟨Z3762,Z7497,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z847 65),(R Z5157 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1925,(R (R (R Z5683 u36 36) u100 100) u117 117),Z1925,Z1925⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6752 u68 68),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨(R Z4180 u84 84),(R (R Z7650 u28 28) u116 116),(R Z4180 u84 84),(R Z4180 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4724,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5337 u90 90) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2212,(R Z5996 u68 68),Z2212,Z2212⟩,⟨Z3327,Z6892,Z3327,Z3327⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4903 u76 76),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u30 Z1449 30),(R (R Z5451 u36 36) u100 100),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2415,Z6268,Z2415,Z2415⟩,⟨Z3609,(R Z7185 u111 111),Z3609,Z3609⟩⟩,⟨⟨(R Z650 u93 93),(R Z5065 u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1734 u36 36),(R (R Z5587 u36 36) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2675,(R Z6584 u104 104),Z2675,Z2675⟩,⟨Z3818,(R Z7537 u116 116),Z3818,Z3818⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5193 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1974 u104 104),(R (R Z5700 u36 36) u100 100),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2956 121),(R (R Z6776 u68 68) u111 111),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4284 u90 90),(R Z7740 u28 28),(R Z4284 u90 90),(R Z4284 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4762 u76 76) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1203,(R (R (R Z5361 u36 36) u90 90) u100 100),Z1203,Z1203⟩,⟨Z2249,Z6060,Z2249,Z2249⟩,⟨Z3380,Z6918,Z3380,Z3380⟩⟩,⟨⟨Z452,(R Z4941 u90 90),Z452,Z452⟩,⟨Z1553,(R Z5520 u93 93),Z1553,Z1553⟩,⟨(R u57 Z2512 57),(R Z6396 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3665,(R Z7245 u111 111),Z3665,Z3665⟩⟩,⟨⟨Z705,(R Z5096 u84 84),Z705,Z705⟩,⟨Z1765,Z5644,Z1765,Z1765⟩,⟨(R Z2821 u117 117),(R (R Z6680 u104 104) u111 111),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3860,(R Z7586 u116 116),Z3860,Z3860⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z5212,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u71 Z2022 71),Z5768,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3022 57),(R Z6811 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R (R Z4376 u36 36) u93 93) u100 100),Z7819,(R (R (R Z4376 u36 36) u93 93) u100 100),(R (R (R Z4376 u36 36) u93 93) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4504 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,(R (R Z5255 u36 36) u100 100),Z1046,Z1046⟩,⟨(R u121 Z2128 121),(R Z5828 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z6844 u28 28) u68 68),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z297,(R Z4837 u76 76),Z297,Z297⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5409 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2310,Z6144,Z2310,Z2310⟩,⟨Z3449,Z7049,Z3449,Z3449⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z4994 u36 36) u100 100),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R Z1604 u87 87),(R (R Z5547 u93 93) u117 117),(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R Z2612 u116 116),(R Z6488 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3735,Z7325,Z3735,Z3735⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R (R Z5130 u36 36) u84 84) u100 100),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1893,(R (R Z5670 u36 36) u100 100),Z1893,Z1893⟩,⟨(R (R Z2877 u87 87) u117 117),(R Z6734 u68 68),(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,⟨(R Z4131 u84 84),(R (R Z7625 u104 104) u116 116),(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4668,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1108,(R Z5322 u90 90),Z1108,Z1108⟩,⟨Z2185,(R Z5871 u117 117),Z2185,Z2185⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R (R Z6876 u68 68) u104 104) u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4868 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1387,Z5435,Z1387,Z1387⟩,⟨(R u126 Z2390 126),(R Z6216 u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3546,(R Z7133 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z609,Z5021,Z609,Z609⟩,⟨(R u65 Z1694 65),(R Z5569 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,(R (R Z6550 u28 28) u104 104),Z2659,Z2659⟩,⟨Z3778,Z7503,Z3778,Z3778⟩⟩,⟨⟨(R u65 Z854 65),(R Z5170 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5688 u36 36) u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2941 57),(R Z6756 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4200 u93 93),(R (R Z7680 u104 104) u116 116),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨Z158,(R Z4736 u76 76),Z158,Z158⟩,⟨(R u7 Z1141 7),(R (R Z5348 u90 90) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2224,(R (R Z6012 u68 68) u104 104),Z2224,Z2224⟩,⟨Z3337,(R Z6896 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z398 1),(R Z4910 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1458,Z5463,Z1458,Z1458⟩,⟨Z2423,(R Z6288 u116 116),Z2423,Z2423⟩,⟨Z3620,Z7211,Z3620,Z3620⟩⟩,⟨⟨(R u30 Z658 30),(R (R Z5075 u84 84) u90 90),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1744,(R (R Z5591 u36 36) u100 100),Z1744,Z1744⟩,⟨Z2684,Z6604,Z2684,Z2684⟩,⟨Z3827,Z7563,Z3827,Z3827⟩⟩,⟨⟨(R Z915 u90 90),(R Z5197 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1981 7),(R (R (R Z5704 u36 36) u100 100) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2960 121),(R (R Z6796 u28 28) u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4300 u90 90) u117 117),(R (R Z7752 u28 28) u116 116),(R (R Z4300 u90 90) u117 117),(R (R Z4300 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨Z262,(R Z4778 u76 76),Z262,Z262⟩,⟨Z1208,(R Z5372 u90 90),Z1208,Z1208⟩,⟨Z2258,Z6072,Z2258,Z2258⟩,⟨Z3386,(R Z6961 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z461,(R Z4947 u90 90),Z461,Z461⟩,⟨Z1564,(R (R (R Z5524 u36 36) u93 93) u100 100),Z1564,Z1564⟩,⟨(R u121 Z2542 121),(R Z6410 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3672,Z7261,Z3672,Z3672⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5104 u84 84) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1790 u3 3) u36 36),(R (R Z5653 u36 36) u100 100),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2830,(R (R Z6704 u111 111) u116 116),Z2830,Z2830⟩,⟨Z3866,(R Z7591 u28 28),Z3866,Z3866⟩⟩,⟨⟨Z971,(R Z5225 u93 93),Z971,Z971⟩,⟨(R Z2053 u36 36),Z5790,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z3033 57),(R (R Z6816 u68 68) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4402 u93 93),Z7829,(R Z4402 u93 93),(R Z4402 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4416 u93 93),(R Z7842 u116 116),(R u1 Z7 1)⟩,⟨Z980,(R (R Z5231 u93 93) u117 117),Z980,Z980⟩,⟨(R u57 Z2089 57),(R Z5798 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),(R Z6822 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z270,(R (R (R Z4795 u76 76) u90 90) u117 117),Z270,Z270⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5379 u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2271,(R Z6096 u116 116),Z2271,Z2271⟩,⟨Z3424,Z6988,Z3424,Z3424⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4954 u36 36) u100 100),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1574,(R (R (R Z5529 u36 36) u93 93) u100 100),Z1574,Z1574⟩,⟨Z2576,(R Z6432 u104 104),Z2576,Z2576⟩,⟨Z3696,Z7274,Z3696,Z3696⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5110 u84 84) u93 93),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1808,(R (R (R Z5659 u36 36) u100 100) u117 117),Z1808,Z1808⟩,⟨Z2849,(R Z6715 u68 68),Z2849,Z2849⟩,⟨Z3882,(R Z7596 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4592,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5284,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5836,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6852 u68 68),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4842 u36 36) u76 76) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1368,(R Z5420 u93 93),Z1368,Z1368⟩,⟨(R Z2342 u111 111),Z6172,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3500,(R Z7093 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z5001 u36 36) u100 100),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u80 Z1638 80),(R Z5556 u93 93),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2623,Z6512,Z2623,Z2623⟩,⟨Z3752,(R Z7375 u116 116),Z3752,Z3752⟩⟩,⟨⟨Z811,(R (R (R Z5135 u36 36) u84 84) u100 100),Z811,Z811⟩,⟨Z1908,(R (R (R Z5676 u36 36) u100 100) u117 117),Z1908,Z1908⟩,⟨Z2897,(R Z6742 u68 68),Z2897,Z2897⟩,⟨(R Z4147 u84 84),(R Z7632 u116 116),(R Z4147 u84 84),(R Z4147 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4700,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1118,(R (R Z5329 u90 90) u93 93),Z1118,Z1118⟩,⟨Z2194,(R Z5968 u68 68),Z2194,Z2194⟩,⟨(R (R Z3261 u111 111) u128 128),Z6884,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4882 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1392,(R (R Z5444 u36 36) u100 100),Z1392,Z1392⟩,⟨Z2404,Z6244,Z2404,Z2404⟩,⟨Z3568,(R Z7156 u116 116),Z3568,Z3568⟩⟩,⟨⟨Z621,Z5055,Z621,Z621⟩,⟨(R u65 Z1703 65),(R (R Z5577 u93 93) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2664 u116 116),(R (R Z6562 u28 28) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3787,Z7515,Z3787,Z3787⟩⟩,⟨⟨Z877,(R Z5184 u84 84),Z877,Z877⟩,⟨Z1959,(R (R Z5693 u36 36) u100 100),Z1959,Z1959⟩,⟨(R u121 Z2949 121),(R Z6765 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4248,(R Z7720 u111 111),Z4248,Z4248⟩⟩⟩,⟨⟨⟨Z194,(R Z4749 u76 76),Z194,Z194⟩,⟨(R u7 Z1149 7),(R (R (R Z5354 u36 36) u90 90) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2240 u111 111),Z6030,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3357,Z6903,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z424 65),Z4926,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5502,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6362 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3644,Z7220,Z3644,Z3644⟩⟩,⟨⟨Z683,(R (R Z5085 u84 84) u90 90),Z683,Z683⟩,⟨Z1758,(R (R Z5596 u36 36) u100 100),Z1758,Z1758⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6636 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3835,Z7571,Z3835,Z3835⟩⟩,⟨⟨Z935,(R Z5203 u90 90),Z935,Z935⟩,⟨(R u7 Z1992 7),Z5717,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6803 u68 68) u111 111),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4319,(R (R Z7763 u28 28) u111 111),Z4319,Z4319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4452,(R Z7850 u111 111),(R u1 Z15 1)⟩,⟨Z989,(R (R Z5248 u36 36) u100 100),Z989,Z989⟩,⟨(R u121 Z2115 121),(R Z5813 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3058 121),(R (R Z6829 u28 28) u68 68),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z289,(R (R (R (R Z4814 u36 36) u76 76) u93 93) u100 100),Z289,Z289⟩,⟨(R (R Z1233 u84 84) u87 87),(R Z5385 u90 90),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6116,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3430,(R (R Z6996 u28 28) u104 104),Z3430,Z3430⟩⟩,⟨⟨Z493,(R Z4969 u93 93),Z493,Z493⟩,⟨Z1585,(R Z5536 u93 93),Z1585,Z1585⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6454 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3712,(R Z7287 u111 111),Z3712,Z3712⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z5114 u84 84) u93 93),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R Z1816 u100 100),(R (R Z5663 u36 36) u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2857,(R Z6720 u68 68),Z2857,Z2857⟩,⟨Z3886,(R Z7613 u104 104),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4619,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u30 Z1078 30),(R (R Z5313 u90 90) u93 93),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2166,Z5855,Z2166,Z2166⟩,⟨(R u126 Z3204 126),(R Z6857 u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4848 u36 36) u76 76) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1373,(R Z5424 u93 93),Z1373,Z1373⟩,⟨(R Z2347 u111 111),Z6192,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3506,(R Z7104 u111 111),Z3506,Z3506⟩⟩,⟨⟨Z550,Z5012,Z550,Z550⟩,⟨Z1659,(R Z5561 u93 93),Z1659,Z1659⟩,⟨Z2635,Z6532,Z2635,Z2635⟩,⟨Z3757,(R Z7491 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5144 u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1922 u117 117),(R (R Z5680 u36 36) u100 100),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2908,(R Z6748 u68 68),Z2908,Z2908⟩,⟨(R Z4171 u84 84),(R Z7641 u116 116),(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4712 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1126 u94 94),(R (R Z5333 u90 90) u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2206,(R Z5988 u68 68),Z2206,Z2206⟩,⟨Z3321,Z6889,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4899 u76 76) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5448 u36 36) u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2409,(R Z6256 u28 28),Z2409,Z2409⟩,⟨Z3575,(R Z7167 u111 111),Z3575,Z3575⟩⟩,⟨⟨Z632,(R Z5060 u84 84),Z632,Z632⟩,⟨Z1718,(R (R Z5581 u93 93) u117 117),Z1718,Z1718⟩,⟨Z2670,Z6572,Z2670,Z2670⟩,⟨Z3805,(R Z7527 u28 28),Z3805,Z3805⟩⟩,⟨⟨Z887,(R (R Z5189 u84 84) u117 117),Z887,Z887⟩,⟨(R Z1971 u104 104),(R (R Z5697 u36 36) u100 100),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2953 121),(R Z6772 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R (R Z4266 u36 36) u90 90) u100 100),(R Z7737 u28 28),(R (R (R Z4266 u36 36) u90 90) u100 100),(R (R (R Z4266 u36 36) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4754 u76 76) u84 84) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1193,(R (R (R Z5358 u36 36) u90 90) u100 100),Z1193,Z1193⟩,⟨Z2245,Z6048,Z2245,Z2245⟩,⟨Z3375,Z6909,Z3375,Z3375⟩⟩,⟨⟨Z436,(R (R Z4938 u90 90) u93 93),Z436,Z436⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5512 u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z6380,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3651,Z7234,Z3651,Z3651⟩⟩,⟨⟨(R u80 Z693 80),(R Z5089 u84 84),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1762 u100 100),(R Z5628 u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 Z2815 126),(R Z6664 u111 111),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3854,Z7579,Z3854,Z3854⟩⟩,⟨⟨(R Z943 u3 3),(R Z5207 u90 90),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u7 Z1997 7),Z5731,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3019 57),(R Z6807 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4364,(R Z7774 u116 116),Z4364,Z4364⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4476 u36 36) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1038,(R (R Z5252 u36 36) u100 100),Z1038,Z1038⟩,⟨(R u121 Z2123 121),(R Z5819 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6835 u68 68),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z294,(R (R Z4825 u76 76) u93 93),Z294,Z294⟩,⟨(R u121 Z1277 121),(R Z5396 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6130 u28 28),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3445,Z7040,Z3445,Z3445⟩⟩,⟨⟨(R Z514 u3 3),Z4989,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5542 u93 93),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R Z2608 u116 116),Z6472,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3729,Z7309,Z3729,Z3729⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z5123 u84 84) u117 117),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1879,(R (R Z5667 u36 36) u100 100),Z1879,Z1879⟩,⟨(R (R Z2874 u87 87) u117 117),(R Z6725 u68 68),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨Z4116,Z7619,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4644,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1103,(R Z5319 u90 90),Z1103,Z1103⟩,⟨Z2177,Z5867,Z2177,Z2177⟩,⟨Z3211,(R Z6868 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z324 71),(R Z4865 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1381,(R Z5430 u93 93),Z1381,Z1381⟩,⟨(R u126 Z2384 126),Z6204,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3522,Z7124,Z3522,Z3522⟩⟩,⟨⟨Z599,(R Z5017 u117 117),Z599,Z599⟩,⟨(R u1 Z1674 1),(R Z5566 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2656,(R Z6542 u28 28),Z2656,Z2656⟩,⟨Z3763,(R Z7499 u116 116),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z849 65),(R Z5167 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1928,(R (R Z5684 u36 36) u100 100),Z1928,Z1928⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z6753 u68 68),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,⟨(R Z4184 u84 84),Z7656,(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4728,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5339 u90 90) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2217,(R Z6000 u68 68),Z2217,Z2217⟩,⟨Z3328,Z6893,Z3328,Z3328⟩⟩,⟨⟨Z387,(R Z4904 u84 84),Z387,Z387⟩,⟨(R u30 Z1450 30),(R (R Z5452 u36 36) u100 100),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2417,Z6272,Z2417,Z2417⟩,⟨Z3610,Z7202,Z3610,Z3610⟩⟩,⟨⟨(R Z651 u93 93),(R Z5072 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1735 u36 36),(R (R Z5588 u36 36) u100 100),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2677,(R Z6592 u111 111),Z2677,Z2677⟩,⟨Z3823,Z7548,Z3823,Z3823⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5194 u90 90) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1975,(R (R Z5701 u36 36) u100 100),Z1975,Z1975⟩,⟨(R u121 Z2957 121),(R Z6793 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4288 u90 90),(R Z7742 u28 28),(R Z4288 u90 90),(R Z4288 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4768 u76 76) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1205,(R (R (R Z5362 u36 36) u90 90) u100 100),Z1205,Z1205⟩,⟨Z2252,(R Z6062 u28 28),Z2252,Z2252⟩,⟨Z3382,Z6948,Z3382,Z3382⟩⟩,⟨⟨Z453,(R Z4942 u90 90),Z453,Z453⟩,⟨Z1554,(R (R (R Z5521 u36 36) u93 93) u100 100),Z1554,Z1554⟩,⟨(R u57 Z2518 57),Z6400,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3666,(R Z7251 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u7 Z716 7),(R Z5101 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1779,(R Z5647 u117 117),Z1779,Z1779⟩,⟨Z2825,(R (R Z6684 u104 104) u116 116),Z2825,Z2825⟩,⟨Z3861,(R Z7588 u28 28),Z3861,Z3861⟩⟩,⟨⟨(R Z967 u84 84),Z5216,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2024 u104 104) u111 111),Z5771,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u57 Z3029 57),(R Z6812 u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4380 u93 93),(R Z7821 u116 116),(R Z4380 u93 93),(R Z4380 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4508 u36 36) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1047,(R (R Z5256 u36 36) u100 100),Z1047,Z1047⟩,⟨Z2131,Z5829,Z2131,Z2131⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R (R Z6846 u28 28) u68 68) u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z298,(R (R (R Z4838 u36 36) u76 76) u100 100),Z298,Z298⟩,⟨Z1341,(R Z5410 u90 90),Z1341,Z1341⟩,⟨(R (R Z2316 u46 46) u61 61),Z6148,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3488,Z7082,Z3488,Z3488⟩⟩,⟨⟨Z535,(R (R Z4995 u36 36) u100 100),Z535,Z535⟩,⟨(R (R Z1605 u87 87) u93 93),(R Z5548 u93 93),(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,⟨Z2613,Z6492,Z2613,Z2613⟩,⟨Z3737,Z7339,Z3737,Z3737⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R (R Z5131 u36 36) u84 84) u100 100),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1894,(R (R Z5671 u36 36) u100 100),Z1894,Z1894⟩,⟨Z2878,(R Z6735 u68 68),Z2878,Z2878⟩,⟨(R Z4132 u84 84),(R Z7627 u111 111),(R Z4132 u84 84),(R Z4132 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4680 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1109,(R (R Z5323 u90 90) u117 117),Z1109,Z1109⟩,⟨Z2186,Z5872,Z2186,Z2186⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6878 u68 68) u111 111),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4869 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1388,Z5436,Z1388,Z1388⟩,⟨(R u126 Z2391 126),(R Z6224 u111 111),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3547,Z7141,Z3547,Z3547⟩⟩,⟨⟨Z612,(R Z5047 u117 117),Z612,Z612⟩,⟨(R u65 Z1695 65),(R Z5571 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2660 u116 116),(R (R Z6552 u28 28) u104 104),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3780,Z7508,Z3780,Z3780⟩⟩,⟨⟨(R u65 Z856 65),(R Z5171 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z5689 u36 36) u100 100) u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),(R Z6758 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4204,(R (R Z7695 u28 28) u116 116),Z4204,Z4204⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),(R (R (R Z4739 u36 36) u76 76) u100 100),(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u7 Z1143 7),(R Z5349 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2236 u111 111),(R Z6016 u68 68),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3351,Z6897,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z415 65),(R Z4911 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,Z5470,Z1461,Z1461⟩,⟨Z2426,Z6292,Z2426,Z2426⟩,⟨Z3632,(R Z7213 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u30 Z669 30),(R (R (R (R Z5076 u36 36) u84 84) u90 90) u100 100),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1746,(R (R Z5592 u36 36) u100 100),Z1746,Z1746⟩,⟨Z2735,Z6614,Z2735,Z2735⟩,⟨Z3828,(R (R Z7564 u111 111) u116 116),Z3828,Z3828⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5198 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R (R Z5705 u36 36) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),(R Z6797 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4304 u90 90),(R Z7753 u28 28),(R Z4304 u90 90),(R Z4304 u90 90)⟩⟩⟩,⟨⟨⟨Z265,(R (R Z4784 u76 76) u90 90),Z265,Z265⟩,⟨Z1222,(R Z5375 u90 90),Z1222,Z1222⟩,⟨Z2261,Z6076,Z2261,Z2261⟩,⟨Z3388,Z6964,Z3388,Z3388⟩⟩,⟨⟨Z473,(R (R Z4948 u90 90) u117 117),Z473,Z473⟩,⟨Z1566,(R (R (R Z5525 u36 36) u93 93) u100 100),Z1566,Z1566⟩,⟨(R u121 Z2547 121),(R Z6412 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3677,(R Z7262 u111 111),Z3677,Z3677⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5105 u84 84) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1791 u3 3),(R (R Z5654 u36 36) u100 100),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2832,(R Z6708 u111 111),Z2832,Z2832⟩,⟨Z3868,(R (R Z7592 u28 28) u104 104),Z3868,Z3868⟩⟩,⟨⟨Z973,(R Z5227 u93 93),Z973,Z973⟩,⟨Z2054,Z5791,Z2054,Z2054⟩,⟨(R u57 Z3034 57),(R Z6817 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4403 u93 93),(R (R Z7830 u111 111) u116 116),(R Z4403 u93 93),(R Z4403 u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33617 ok33617)
