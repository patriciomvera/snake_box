import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s23407 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85769960620060) (lf 90117) (lf 90117)) (node (lf 55528357437477) (lf 7231844327605877866504) (lf 55528357437477) (lf 55528357437477)) (lf 5302214727) (lf 3244331)) (node (node (lf 106507) (lf 819749695013699628) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 7674728317161321299980) (lf 1433647) (lf 1433647)) (lf 122610177917086) (lf 3391845)) (node (node (lf 10403094675) (lf 1026940568519524404) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 891813891624452122) (lf 1531963) (lf 1531963)) (lf 1908964) (lf 94561490010123)) (node (node (lf 18143888187405) (lf 105561170034752) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 891820490170613828) (lf 1597507) (lf 1597507)) (lf 210014640521278) (lf 126452897726550))) (node (node (node (lf 1138823) (lf 981879282806915112) (lf 1138823) (lf 1138823)) (node (lf 56628540153895) (lf 882806691161735176) (lf 56628540153895) (lf 56628540153895)) (lf 1712209) (lf 3391803)) (node (node (lf 95118293049477) (lf 864785694508711980) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040583343) (lf 7674584206371291693076) (lf 16040583343) (lf 16040583343)) (lf 15369789635) (lf 3506547)) (node (node (lf 1220741) (lf 8412580088802280210486) (lf 1220741) (lf 1220741)) (node (lf 855786745484361882) (lf 7305766425083811184672) (lf 855786745484361882) (lf 855786745484361882)) (lf 16040911055) (lf 9328721972)) (node (node (lf 6375612447) (lf 1026940568519524424) (lf 6375612447) (lf 6375612447)) (node (lf 15369543875) (lf 999907981276201030) (lf 15369543875) (lf 15369543875)) (lf 3260681) (lf 126451891093515))) (node (node (node (lf 2483134469) (lf 102261024309288) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 6124985642184786214924) (lf 1400875) (lf 1400875)) (lf 1728709) (lf 3162439)) (node (node (lf 1433739) (lf 1026915281094344748) (lf 1433739) (lf 1433739)) (node (lf 12282388627) (lf 7674728321559367811092) (lf 12282388627) (lf 12282388627)) (lf 127558718603460) (lf 3473789)) (node (node (lf 1515671) (lf 1026920778652483638) (lf 1515671) (lf 1515671)) (node (lf 4228309023) (lf 936849888569327652) (lf 4228309023) (lf 4228309023)) (lf 2023651) (lf 1026920777309929483)) (node (node (lf 14966841503) (lf 1035947767908532314) (lf 14966841503) (lf 14966841503)) (lf 126457193447558) (lf 3227925) (lf 774704905868115996))) (node (node (node (lf 73735) (lf 119854821228584) (lf 73735) (lf 73735)) (node (lf 1351139264859291660) (lf 792721504742932492) (lf 1351139264859291660) (lf 1351139264859291660)) (lf 12765561280206010400794) (lf 3342673)) (node (node (lf 9731940489) (lf 105558888153140) (lf 9731940489) (lf 9731940489)) (node (lf 101717107859607) (lf 936845489583292438) (lf 101717107859607) (lf 101717107859607)) (lf 135805324288167) (lf 819740903416971292)) (node (node (lf 120407194837147) (lf 8412697184591615311930) (lf 120407194837147) (lf 120407194837147)) (node (lf 175926223028256) (lf 1071957877524906022) (lf 175926223028256) (lf 175926223028256)) (lf 974935) (lf 105558888153099)) (node (node (lf 2617548835) (lf 7305541231908302716936) (lf 2617548835) (lf 2617548835)) (lf 1794251) (lf 3522845) (lf 8412535038512355262492)))) (node (node (node (node (lf 155659) (lf 981870487116922908) (lf 155659) (lf 155659)) (node (lf 88255274378863047984037892) (lf 828752500516749320) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 7449731143) (lf 3440941)) (node (node (lf 1155211) (lf 8486322023603420708908) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 1044949472155140108) (lf 4228243495) (lf 4228243495)) (lf 122610177917086) (lf 3359079)) (node (node (lf 14161207443) (lf 126450683084852) (lf 14161207443) (lf 14161207443)) (node (lf 1414164371814563866) (lf 127555698114586) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 15973761226) (lf 94567328710700)) (node (node (lf 10478164982626875817996) (lf 981890279936835648) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 13356277955) (lf 127556637818950) (lf 13356277955) (lf 13356277955)) (lf 3195139) (lf 1026940568519524363))) (node (node (node (lf 1335435) (lf 105557411659816) (lf 1335435) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 127555697967112) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 5436416017) (lf 3350935)) (node (node (lf 6346382602072256233604) (lf 1026915279751938092) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105564995961004) (lf 8191102047635353419796) (lf 105564995961004) (lf 105564995961004)) (lf 1859779) (lf 3408249)) (node (node (lf 47832446984211) (lf 1026920777310076982) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953559213) (lf 7674737335355692335136) (lf 12953559213) (lf 12953559213)) (lf 202317522370640) (lf 119852807651339)) (node (node (lf 4228112407) (lf 8053850184) (lf 4228112407) (lf 4228112407)) (node (lf 15369543813) (lf 127557308973136) (lf 15369543813) (lf 15369543813)) (lf 3195149) (lf 85766739132444))) (node (node (node (lf 9463472261) (lf 1026926274868150312) (lf 9463472261) (lf 9463472261)) (node (lf 11745468587) (lf 7010429357724455305228) (lf 11745468587) (lf 11745468587)) (lf 52232641372183) (lf 3293511)) (node (node (lf 1695879) (lf 100060390408244) (lf 1695879) (lf 1695879)) (node (lf 1387172460461703204) (lf 8191246162823429537812) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 1892455) (lf 3383707)) (node (node (lf 12416458889) (lf 864793389479493690) (lf 12416458889) (lf 12416458889)) (node (lf 106115691372703) (lf 828755801064947750) (lf 106115691372703) (lf 106115691372703)) (lf 1859763) (lf 102263641669690)) (node (node (lf 53330676293649) (lf 1035947769116541018) (lf 53330676293649) (lf 53330676293649)) (lf 40136939708425) (lf 3277079) (lf 85766739230748))) (node (node (node (lf 1122439) (lf 126451891093544) (lf 1122439) (lf 1122439)) (node (lf 103915728511147) (lf 7674584201973245181964) (lf 103915728511147) (lf 103915728511147)) (lf 122060489244826) (lf 3359067)) (node (node (lf 11879456905) (lf 1035933474257109044) (lf 11879456905) (lf 11879456905)) (node (lf 105015642841239) (lf 936849887629803542) (lf 105015642841239) (lf 105015642841239)) (lf 131407143297191) (lf 1026906483658555403)) (node (node (lf 120407194820755) (lf 102262635233338) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691389105) (lf 1044949473899970598) (lf 106115691389105) (lf 106115691389105)) (lf 16577781943) (lf 1035933476472012864)) (node (node (lf 12013838499) (lf 828743704423596040) (lf 12013838499) (lf 12013838499)) (lf 14027415693) (lf 3277089) (lf 8043618171436002656284)))) (node (node (node (node (lf 548883) (lf 1035913683048071196) (lf 548883) (lf 548883)) (node (lf 125355869642914) (lf 8191102041038283653128) (lf 125355869642914) (lf 125355869642914)) (lf 14966989007) (lf 3375413)) (node (node (lf 1155085) (lf 837764095133827116) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 7231817312605183361044) (lf 11879702695) (lf 11879702695)) (lf 53332555735073) (lf 3408241)) (node (node (lf 1220629) (lf 126451891093556) (lf 1220629) (lf 1220629)) (node (lf 103916399583387) (lf 8191102054232423186464) (lf 103916399583387) (lf 103916399583387)) (lf 130857051963562) (lf 94566053412875)) (node (node (lf 846764701413228692) (lf 1026926276210622528) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 13624729795) (lf 891817192172601406) (lf 13624729795) (lf 13624729795)) (lf 3350935) (lf 125353386082400))) (node (node (node (lf 1597603) (lf 6442876968) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 1044943974328483848) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 6107619411) (lf 3473729)) (node (node (lf 647215) (lf 1026915279752052780) (lf 647215) (lf 647215)) (node (lf 105564995944592) (lf 891809493175287828) (lf 105564995944592) (lf 105564995944592)) (lf 59930162520101) (lf 3506553)) (node (node (lf 10256777044239291965446) (lf 1026920777310191670) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 35738356244535) (lf 8781587015776552484896) (lf 35738356244535) (lf 35738356244535)) (lf 24696946768) (lf 125353654517812)) (node (node (lf 10805829783) (lf 1026940568519524438) (lf 10805829783) (lf 10805829783)) (node (lf 56629748359235) (lf 1044949475913236548) (lf 56629748359235) (lf 56629748359235)) (lf 3162383) (lf 85769960357916))) (node (node (node (lf 10000375941) (lf 6443040808) (lf 10000375941) (lf 10000375941)) (node (lf 12550791339) (lf 7674512144379207122956) (lf 12550791339) (lf 12550791339)) (lf 12618104422856248672278) (lf 3162443)) (node (node (lf 7600842271574581133446) (lf 1035927976698888244) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1499191) (lf 8781587009179482718228) (lf 1499191) (lf 1499191)) (lf 13208400242012121219110) (lf 3506559)) (node (node (lf 828750302433935496) (lf 102261024423994) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 864796144299327662) (lf 127555161341990) (lf 864796144299327662) (lf 864796144299327662)) (lf 958565) (lf 981886979388424203)) (node (node (lf 10805829789) (lf 1035953266674679908) (lf 10805829789) (lf 10805829789)) (lf 1477220814650114056) (lf 3195163) (lf 1026906483658752028))) (node (node (node (lf 1122313) (lf 94563771777068) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 101166882062348) (lf 97318390243469) (lf 97318390243469)) (lf 6241869853) (lf 3539291)) (node (node (lf 14027202705) (lf 6443040820) (lf 14027202705) (lf 14027202705)) (node (lf 7010591510958326464662) (lf 8191246163922941165590) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 9076843046387410583718) (lf 85771236081692)) (node (node (lf 8043618172539944263818) (lf 105558888218688) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557171377) (lf 7674737340853250474026) (lf 106115557171377) (lf 106115557171377)) (lf 206716307161204) (lf 119855827861576)) (node (node (lf 15235080355) (lf 8191020976244990836744) (lf 15235080355) (lf 15235080355)) (lf 13960298636) (lf 3211559) (lf 864776895194464284)))) (node (node (node (node (lf 1138821) (lf 1035913684256079900) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 891809492369981448) (lf 1368103) (lf 1368103)) (lf 16040714443) (lf 3522869)) (node (node (lf 9887652997285959254020) (lf 8043645201829859950636) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12819226795) (lf 7305631310497920057364) (lf 12819226795) (lf 12819226795)) (lf 1859683) (lf 3506545)) (node (node (lf 1220755) (lf 8412553067204515938358) (lf 1220755) (lf 1220755)) (node (lf 855787295844221098) (lf 936845490254381088) (lf 855787295844221098) (lf 855787295844221098)) (lf 1957999) (lf 102258474123275)) (node (node (lf 1302559) (lf 125351037157448) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 936856486981271620) (lf 1613893) (lf 1613893)) (lf 3383707) (lf 8053850123))) (node (node (node (lf 1409359877) (lf 981884780365135912) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 5534689831825006821388) (lf 22542605918217) (lf 22542605918217)) (lf 1728707) (lf 3178821)) (node (node (lf 1302673) (lf 981879284820557868) (lf 1302673) (lf 1302673)) (node (lf 3557187603) (lf 936849887495585812) (lf 3557187603) (lf 3557187603)) (lf 13134604257418382180388) (lf 3375485)) (node (node (lf 12416458903) (lf 981884782378696758) (lf 12416458903) (lf 12416458903)) (node (lf 4362592287) (lf 891809494249029668) (lf 4362592287) (lf 4362592287)) (lf 811091) (lf 100064618414134)) (node (node (lf 12819095707) (lf 1035953265466703958) (lf 12819095707) (lf 12819095707)) (lf 98531217785703672605851654) (lf 3293455) (lf 7084324429206577840156))) (node (node (node (lf 13221666949) (lf 125351037157416) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 792716007184711692) (lf 24741897609229) (lf 24741897609229)) (lf 52232909840411) (lf 3178833)) (node (node (lf 5435957261) (lf 981886979388424244) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091763) (lf 8191102048734865047574) (lf 105015777091763) (lf 105015777091763)) (lf 135805726957799) (lf 774704906874748956)) (node (node (lf 85231410240267290920763402) (lf 102261024538682) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 860289795624386718) (lf 909828290939273254) (lf 860289795624386718) (lf 860289795624386718)) (lf 8121147495) (lf 1035930177937129530)) (node (node (lf 12953329821) (lf 5903588682303826657288) (lf 12953329821) (lf 12953329821)) (lf 14698537163) (lf 3375389) (lf 7084369465202851627036))) (node (node (node (lf 79791760605864921497911300) (lf 1035922479140732972) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 792728653582860428) (lf 127555161128972) (lf 792728653582860428) (lf 792728653582860428)) (lf 6510338139) (lf 3440993)) (node (node (lf 3422724115) (lf 6443155508) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 828753601236353050) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15638249700) (lf 119855827861544)) (node (node (lf 18143888236565) (lf 1035933474257174592) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197630113) (lf 114361558761552) (lf 141300197630113) (lf 141300197630113)) (lf 2097340) (lf 9060679752)) (node (node (lf 1351717) (lf 7305586267904576503816) (lf 1351717) (lf 1351717)) (lf 5436465227) (lf 3424553) (lf 8486367050803601473564))))) (node (node (node (node (node (lf 155653) (lf 981870486714236956) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 7305631303900850290696) (lf 55528894308389) (lf 55528894308389)) (lf 6375989323) (lf 3260715)) (node (node (lf 221195) (lf 8043600165833586163756) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 8781532961585907662860) (lf 3154468903) (lf 3154468903)) (lf 14967062686) (lf 3424613)) (node (node (lf 14161191059) (lf 1035947767908483124) (lf 14161191059) (lf 14161191059)) (node (lf 34638576050203) (lf 909828290133966874) (lf 34638576050203) (lf 34638576050203)) (lf 16040878251) (lf 819749693805658123)) (node (node (lf 51129505521685) (lf 981890278326222912) (lf 51129505521685) (lf 51129505521685)) (node (lf 4765294659) (lf 936856486444400708) (lf 4765294659) (lf 4765294659)) (lf 2105536) (lf 126450683002891))) (node (node (node (lf 1204359) (lf 94564442800168) (lf 1204359) (lf 1204359)) (node (lf 30239724199971) (lf 891813890416492552) (lf 30239724199971) (lf 30239724199971)) (lf 53331750412361) (lf 3440955)) (node (node (lf 10537246853) (lf 94563771940908) (lf 10537246853) (lf 10537246853)) (node (lf 106114751783085) (lf 828753600833699860) (lf 106114751783085) (lf 106114751783085)) (lf 15369789603) (lf 3539315)) (node (node (lf 10537312389) (lf 100061330079798) (lf 10537312389) (lf 10537312389)) (node (lf 12953559227) (lf 7674701306558673305632) (lf 12953559227) (lf 12953559227)) (lf 16040911023) (lf 9060401204)) (node (node (lf 2080595991) (lf 119854821228616) (lf 2080595991) (lf 2080595991)) (node (lf 15369543875) (lf 127556637884486) (lf 15369543875) (lf 15369543875)) (lf 3293449) (lf 126453166309478))) (node (node (node (lf 4630618117) (lf 102262634922024) (lf 4630618117) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 6272559594774731063308) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1613973) (lf 3211591)) (node (node (lf 1695883) (lf 1035922480349102124) (lf 1695883) (lf 1695883)) (node (lf 12550824099) (lf 8781532965983954173972) (lf 12550824099) (lf 12550824099)) (lf 127558718603428) (lf 3506557)) (node (node (lf 1319061) (lf 1035927977907241014) (lf 1319061) (lf 1319061)) (node (lf 106115691405495) (lf 127555698196516) (lf 106115691405495) (lf 106115691405495)) (lf 2023635) (lf 1035927978913873974)) (node (node (lf 1318945) (lf 119854821277786) (lf 1318945) (lf 1318945)) (lf 126457663250566) (lf 3162391) (lf 819740897712701468))) (node (node (node (lf 188423) (lf 125351037239336) (lf 188423) (lf 188423)) (node (lf 11068532857727317475340) (lf 7231844329804901122060) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 12765570287405265141786) (lf 3359063)) (node (node (lf 11879456909) (lf 981890277923356724) (lf 11879456909) (lf 11879456909)) (node (lf 135802102669479) (lf 127555161210902) (lf 135802102669479) (lf 135802102669479)) (lf 128108608413863) (lf 837755301658050588)) (node (node (lf 102814874558611) (lf 981886981401952314) (lf 102814874558611) (lf 102814874558611)) (node (lf 175926223028256) (lf 7674728331454972461094) (lf 175926223028256) (lf 175926223028256)) (lf 974903) (lf 981890281211904064)) (node (node (lf 2886000675) (lf 7674476113383164837896) (lf 2886000675) (lf 2886000675)) (lf 14698537163) (lf 3178785) (lf 8486322014807327686684)))) (node (node (node (node (lf 286731) (lf 8412697168098940895260) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 792724803009429512) (lf 125905692565667) (lf 125905692565667)) (lf 7449862223) (lf 3457325)) (node (node (lf 1269899) (lf 7084387488397454164012) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 8781587004781436207116) (lf 7449468967) (lf 7449468967)) (lf 53332690051153) (lf 3457383)) (node (node (lf 12013756563) (lf 8053850164) (lf 12013756563) (lf 12013756563)) (node (lf 1414162721943142426) (lf 7674737332057157451802) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 15973761194) (lf 981879285827190828)) (node (node (lf 10478164980977407000588) (lf 1026926274868412480) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13624713411) (lf 936859784979284042) (lf 13624713411) (lf 13624713411)) (lf 3227907) (lf 1035947767908483083))) (node (node (node (lf 1597579) (lf 4832264232) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 1044942874816839688) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12396644407632502259728) (lf 3375425)) (node (node (lf 253969) (lf 94566053642284) (lf 253969) (lf 253969)) (node (lf 97318457409680) (lf 7453250299084138692628) (lf 97318457409680) (lf 97318457409680)) (lf 1859747) (lf 3424633)) (node (node (lf 47832447049751) (lf 1035927976699035702) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559197) (lf 8191246169420499304480) (lf 12953559197) (lf 12953559197)) (lf 24696963180) (lf 119856096297012)) (node (node (lf 6375596055) (lf 1035953265466703944) (lf 6375596055) (lf 6375596055)) (node (lf 15369543813) (lf 127558248497246) (lf 15369543813) (lf 15369543813)) (lf 3244301) (lf 85767678656540))) (node (node (node (lf 10000343173) (lf 105561169854504) (lf 10000343173) (lf 10000343173)) (node (lf 102815948431523) (lf 7231790286609372577804) (lf 102815948431523) (lf 102815948431523)) (lf 65427317907479) (lf 3342663)) (node (node (lf 1433759) (lf 981884780365135924) (lf 1433759) (lf 1433759)) (node (lf 1387172460461703188) (lf 1044943975133790228) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 61029808365639) (lf 3408255)) (node (node (lf 1319049) (lf 8412580091001303466042) (lf 1319049) (lf 1319049)) (node (lf 105015911309487) (lf 101166882275366) (lf 105015911309487) (lf 105015911309487)) (lf 1728691) (lf 102263641784378)) (node (node (lf 10625612834976808796176) (lf 1035953265466703968) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 44535120453641) (lf 3293463) (lf 85767678754844))) (node (node (node (lf 1237127) (lf 837764092583641132) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 828753600296828940) (lf 97318390292621) (lf 97318390292621)) (lf 122060489179290) (lf 3391835)) (node (node (lf 14026940553) (lf 105561169854516) (lf 14026940553) (lf 14026940553)) (node (lf 100617327796375) (lf 999900282413105174) (lf 100617327796375) (lf 100617327796375)) (lf 9076870068535266394310) (lf 1035913683047514123)) (node (node (lf 120409073868947) (lf 8486529196882861523002) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691323553) (lf 891809494651682858) (lf 106115691323553) (lf 106115691323553)) (lf 16577773750) (lf 105561169854475)) (node (node (lf 15235063971) (lf 7231790284410349322248) (lf 15235063971) (lf 15235063971)) (lf 13624713357) (lf 3326241) (lf 837755299040804892)))) (node (node (node (node (lf 548899) (lf 85769960816668) (lf 548899) (lf 548899)) (node (lf 1026915284114751620) (lf 7305676339897124077576) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 16040730831) (lf 3391797)) (node (node (lf 80999653353768227677749252) (lf 8412553061706957799468) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 7305604288900155785236) (lf 12819243183) (lf 12819243183)) (lf 1585320401457348688) (lf 3441009)) (node (node (lf 29139004465171) (lf 837769591081353270) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015911276699) (lf 855780696961564704) (lf 105015911276699) (lf 105015911276699)) (lf 893029) (lf 94567329103916)) (node (node (lf 846764701413228684) (lf 1035933475465379904) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 14161600707) (lf 936853188446388286) (lf 14161600707) (lf 14161600707)) (lf 3449251) (lf 125351037239307))) (node (node (node (lf 7158066364012550996100) (lf 125351036878888) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 1044949471886704648) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 5839151171) (lf 3506497)) (node (node (lf 81605370723245044590002182) (lf 94566053756972) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 936845489449074708) (lf 1466419) (lf 1466419)) (lf 13134604257418382426180) (lf 3539321)) (node (node (lf 84023517546408279781031942) (lf 100063611895862) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362592315) (lf 828753601907441700) (lf 4362592315) (lf 4362592315)) (lf 974947) (lf 8053489675)) (node (node (lf 12819112095) (lf 119854821228630) (lf 12819112095) (lf 12819112095)) (node (lf 47834058006599) (lf 1044957172494745668) (lf 47834058006599) (lf 47834058006599)) (lf 3211535) (lf 774704901304713244))) (node (node (node (lf 11074117765) (lf 125351037042728) (lf 11074117765) (lf 11074117765)) (node (lf 12550758563) (lf 8191020978444014092300) (lf 12550758563) (lf 12550758563)) (lf 12618104419007622332438) (lf 3195211)) (node (node (lf 1187857) (lf 100063611633716) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 792721505414021142) (lf 34638307581975) (lf 34638307581975)) (lf 131407277777123) (lf 3539327)) (node (node (lf 1269787) (lf 1026922976333332538) (lf 1269787) (lf 1269787)) (node (lf 864796144299327646) (lf 855785095410728998) (lf 864796144299327646) (lf 864796144299327646)) (lf 958517) (lf 102261024309259)) (node (node (lf 106113677910173) (lf 101166210785318) (lf 106113677910173) (lf 106113677910173)) (lf 1663051) (lf 3244315) (lf 1035913683047710748))) (node (node (node (lf 40134926016521) (lf 981879282806980652) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915728511117) (lf 855780695619387404) (lf 103915728511117) (lf 103915728511117)) (lf 6510321693) (lf 3318163)) (node (node (lf 1204243) (lf 125351037042740) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 7231844337501482516506) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 9076870068535266164902) (lf 102258474024971)) (node (node (lf 8043618171440365453450) (lf 981890277923422272) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557105825) (lf 107764488994884) (lf 106115557105825) (lf 106115557105825)) (lf 893021) (lf 9060483144)) (node (node (lf 12013887651) (lf 1044916486537379848) (lf 12013887651) (lf 12013887651)) (lf 13557596300) (lf 3227943) (lf 8043645193033766928412)))) (node (node (node (node (lf 1204357) (lf 864785690750451752) (lf 1204357) (lf 1204357)) (node (lf 30239321546787) (lf 936845488643768328) (lf 30239321546787) (lf 30239321546787)) (lf 14966972615) (lf 3359031)) (node (node (lf 95118293082253) (lf 864785692898099244) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452267) (lf 7674566191972782178324) (lf 16040452267) (lf 16040452267)) (lf 6913040483) (lf 3359091)) (node (node (lf 10537312403) (lf 864791188845625398) (lf 10537312403) (lf 10537312403)) (node (lf 855787295844221082) (lf 891813892027105312) (lf 855787295844221082) (lf 855787295844221082)) (lf 909415) (lf 105557411659787)) (node (node (lf 2214846491) (lf 126450683002952) (lf 2214846491) (lf 2214846491)) (node (lf 1459205866317692932) (lf 999906881764573252) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 3178761) (lf 1035953265466703883))) (node (node (node (lf 2483101701) (lf 100062001020968) (lf 2483101701) (lf 2483101701)) (node (lf 162730472685604) (lf 5682263784414951669772) (lf 162730472685604) (lf 162730472685604)) (lf 1728659) (lf 3195205)) (node (node (lf 1433745) (lf 1026915279752134700) (lf 1433745) (lf 1433745)) (node (lf 3959873587) (lf 127555698065428) (lf 3959873587) (lf 3959873587)) (lf 128108474425509) (lf 3391869)) (node (node (lf 1319063) (lf 1026920777310273590) (lf 1319063) (lf 1319063)) (node (lf 34638576148527) (lf 936845490522816548) (lf 34638576148527) (lf 34638576148527)) (lf 811059) (lf 100064886849590)) (node (node (lf 14966579355) (lf 125352379449430) (lf 14966579355) (lf 14966579355)) (lf 98531217821735768159698950) (lf 3326223) (lf 774704902646890524))) (node (node (node (lf 13221798021) (lf 8053768232) (lf 13221798021) (lf 13221798021)) (node (lf 1351104630041640972) (lf 6272586616372495335436) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 12765570287955625001034) (lf 3211601)) (node (node (lf 2214731785) (lf 102261024309300) (lf 2214731785) (lf 2214731785)) (node (lf 101717107957927) (lf 855780696290476054) (lf 101717107957927) (lf 101717107957927)) (lf 131407277777095) (lf 774704900767711243)) (node (node (lf 85232590831888008332066826) (lf 1026922976333447226) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581121) (lf 936849888703545382) (lf 1581121) (lf 1581121)) (lf 8121147479) (lf 102262634921995)) (node (node (lf 106113677893777) (lf 792710509358055432) (lf 106113677893777) (lf 106113677893777)) (lf 1695947) (lf 3391773) (lf 819740898920677404))) (node (node (node (lf 9740205152083120300038) (lf 94566053478444) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 846773498580123788) (lf 891813890684928012) (lf 846773498580123788) (lf 846773498580123788)) (lf 6510338135) (lf 3490145)) (node (node (lf 5570207763) (lf 125351037157428) (lf 5570207763) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 792727003240677402) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15638249700) (lf 9060483112)) (node (node (lf 18143888236557) (lf 105561169920064) (lf 18143888236557) (lf 18143888236557)) (node (lf 7121298999747529801888) (lf 15570763952) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 7449862207) (lf 9329115208)) (node (node (lf 29139809902627) (lf 5903651732698609958920) (lf 29139809902627) (lf 29139809902627)) (lf 5436465223) (lf 3457321) (lf 864776898415689756))))) (node (node (node (node (node (lf 286725) (lf 1026906483659030556) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 7674566185375712411656) (lf 55528894341157) (lf 55528894341157)) (lf 7449731147) (lf 3309867)) (node (node (lf 352267) (lf 819749696624312364) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 7674737324360576057356) (lf 4228243499) (lf 4228243499)) (lf 122610177917086) (lf 3457381)) (node (node (lf 10403111059) (lf 119854821228596) (lf 10403111059) (lf 10403111059)) (node (lf 1414164371814629418) (lf 936849887898239002) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 16040681643) (lf 837764092583575563)) (node (node (lf 51129505521677) (lf 8412697187890150195264) (lf 51129505521677) (lf 51129505521677)) (node (lf 5033730115) (lf 909835988191756358) (lf 5033730115) (lf 5033730115)) (lf 3162371) (lf 8053768203))) (node (node (node (lf 1335431) (lf 1035922479140667432) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 936849886690279432) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5436465225) (lf 3473723)) (node (node (lf 11610988677) (lf 981879282807144492) (lf 11610988677) (lf 11610988677)) (node (lf 106114751766673) (lf 7305658332095684329492) (lf 106114751766673) (lf 106114751766673)) (lf 1892579) (lf 3252619)) (node (node (lf 1237015) (lf 981884780365283382) (lf 1237015) (lf 1237015)) (node (lf 12685107373) (lf 1044939577892519968) (lf 12685107373) (lf 12685107373)) (lf 131407076245678) (lf 5771788299)) (node (node (lf 4228112411) (lf 125351037239368) (lf 4228112411) (lf 4228112411)) (node (lf 1876165) (lf 936859785516154954) (lf 1876165) (lf 1876165)) (lf 3326217) (lf 837755296490520604))) (node (node (node (lf 2483200005) (lf 105558888153128) (lf 2483200005) (lf 2483200005)) (node (lf 10994466657705893576714) (lf 792714907673067532) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 14094467220) (lf 3227975)) (node (node (lf 1302663) (lf 837769590141796404) (lf 1302663) (lf 1302663)) (node (lf 12550824083) (lf 7453376399873705295892) (lf 12550824083) (lf 12550824083)) (lf 125909249589412) (lf 3539325)) (node (node (lf 1220745) (lf 864793387868880954) (lf 1220745) (lf 1220745)) (node (lf 106115691405487) (lf 7674737337554715590692) (lf 106115691405487) (lf 106115691405487)) (lf 2023603) (lf 100063611633675)) (node (node (lf 35736342732817) (lf 8486529214475047567450) (lf 35736342732817) (lf 35736342732817)) (lf 1035941177349128326) (lf 3211543) (lf 837755296490618908))) (node (node (node (lf 319495) (lf 8053850152) (lf 319495) (lf 319495)) (node (lf 1351139264859242508) (lf 7305631306099873546252) (lf 1351139264859242508) (lf 1351139264859242508)) (lf 122610245001371) (lf 3424599)) (node (node (lf 14026940557) (lf 105559559241780) (lf 14026940557) (lf 14026940557)) (node (lf 135802102669463) (lf 1071953478404653078) (lf 135802102669463) (lf 135802102669463)) (lf 131407143526567) (lf 85770967253020)) (node (node (lf 120407060603027) (lf 1026922976333529146) (lf 120407060603027) (lf 120407060603027)) (node (lf 21475368992) (lf 7674737338654227218470) (lf 21475368992) (lf 21475368992)) (lf 7986798679) (lf 105562176749632)) (node (node (lf 11208532131) (lf 5682263782215928414216) (lf 11208532131) (lf 11208532131)) (lf 14698504387) (lf 3211553) (lf 7084387479601361141788)))) (node (node (node (node (lf 548875) (lf 981870488727535644) (lf 548875) (lf 548875)) (node (lf 125905692565637) (lf 828753600028393480) (lf 125905692565637) (lf 125905692565637)) (lf 14027448523) (lf 3506477)) (node (node (lf 1400971) (lf 837764094462738476) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 792716007721582612) (lf 7449600047) (lf 7449600047)) (lf 53332690051105) (lf 3285391)) (node (node (lf 14161240211) (lf 1035953265466703924) (lf 14161240211) (lf 14161240211)) (node (lf 11584834533905444192282) (lf 828753601639006240) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 15973564586) (lf 981879282806915083)) (node (node (lf 86322065875085) (lf 105561170116672) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 127557308907600) (lf 14161584323) (lf 14161584323)) (lf 3285391) (lf 119854821228555))) (node (node (node (lf 1335443) (lf 5771788328) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 7674737322161552801800) (lf 127005875298467) (lf 127005875298467)) (lf 14027440272) (lf 3408193)) (node (node (lf 385041) (lf 981879282807259180) (lf 385041) (lf 385041)) (node (lf 864788446912544912) (lf 855780696156258324) (lf 864788446912544912) (lf 864788446912544912)) (lf 1876069) (lf 3449251)) (node (node (lf 10256632915856606773254) (lf 100063611781174) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12684992669) (lf 8781541979780278698016) (lf 12684992669) (lf 12684992669)) (lf 202317522370640) (lf 9328918580)) (node (node (lf 6375858207) (lf 125352379449416) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 1044943977952362558) (lf 1630279) (lf 1630279)) (lf 3260685) (lf 981870486713860124))) (node (node (node (lf 11074084997) (lf 5771952168) (lf 11074084997) (lf 11074084997)) (node (lf 11611234467) (lf 7305577262904345001996) (lf 11611234467) (lf 11611234467)) (lf 65426780905495) (lf 3408201)) (node (node (lf 1695903) (lf 100062001020980) (lf 1695903) (lf 1695903)) (node (lf 11363716796102272647188) (lf 8781541973183208931348) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 61029808136231) (lf 3441023)) (node (node (lf 1515681) (lf 864793391090106426) (lf 1515681) (lf 1515681)) (node (lf 105015911309471) (lf 891809494383247398) (lf 105015911309471) (lf 105015911309471)) (lf 135255098540210) (lf 102260353220619)) (node (node (lf 10625756950164884652048) (lf 125352379449440) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 44535120437257) (lf 3326231) (lf 981870486713958428))) (node (node (node (lf 1368199) (lf 864785690750517292) (lf 1368199) (lf 1368199)) (node (lf 103915460059301) (lf 7674593209172499939340) (lf 103915460059301) (lf 103915460059301)) (lf 120410617757850) (lf 3440987)) (node (node (lf 11879587985) (lf 5771952180) (lf 11879587985) (lf 11879587985)) (node (lf 135802505322663) (lf 127555698081814) (lf 135802505322663) (lf 135802505322663)) (lf 9076870068535266394278) (lf 85770967646236)) (node (node (lf 6862900449933387776138) (lf 1026922977675739194) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 141300197744817) (lf 127555161374762) (lf 141300197744817) (lf 141300197744817)) (lf 206716307161204) (lf 9060401224)) (node (node (lf 11476983971) (lf 7305577260705321746440) (lf 11476983971) (lf 11476983971)) (lf 14027366541) (lf 3309861) (lf 8412553052910864777244)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486529180390187106332) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 101166882029576) (lf 125355399856260) (lf 125355399856260)) (lf 13893198023) (lf 3424565)) (node (node (lf 9887580933094851559428) (lf 837764096744439852) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16040468655) (lf 7453178241490100633620) (lf 16040468655) (lf 16040468655)) (lf 1585320401457348640) (lf 3457393)) (node (node (lf 10182836931262867980292) (lf 8043618185729653817398) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015911211163) (lf 882802294725836832) (lf 105015911211163) (lf 105015911211163)) (lf 892973) (lf 100059182432267)) (node (node (lf 846763051944411276) (lf 119852807929928) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235342531) (lf 127556101013566) (lf 15235342531) (lf 15235342531)) (lf 3482023) (lf 126450683084811))) (node (node (node (lf 1089541) (lf 8053489704) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652230) (lf 1044957168468213768) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 5839151123) (lf 3522881)) (node (node (lf 1187979) (lf 981879283209945132) (lf 1187979) (lf 1187979)) (node (lf 3691421747) (lf 127555161194516) (lf 3691421747) (lf 3691421747)) (lf 13134604257418382426148) (lf 3187075)) (node (node (lf 100615985488019) (lf 981884780768084022) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362592311) (lf 7453250307880231714852) (lf 4362592311) (lf 4362592311)) (lf 974931) (lf 9329115188)) (node (node (lf 14966595743) (lf 125351037239382) (lf 14966595743) (lf 14966595743)) (node (lf 56630687899719) (lf 1044949476047454278) (lf 56630687899719) (lf 56630687899719)) (lf 3244303) (lf 6715389547731715719196))) (node (node (node (lf 13221601413) (lf 8053653544) (lf 13221601413) (lf 13221601413)) (node (lf 6862972516324592599178) (lf 1044916486805815308) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1794139) (lf 3244363)) (node (node (lf 1140957193) (lf 864793387331960884) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578662) (lf 1044923084546768918) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 128108608643271) (lf 9060483083)) (node (node (lf 32437673631771) (lf 102262635036730) (lf 32437673631771) (lf 32437673631771)) (node (lf 864796144299262110) (lf 882806693175001126) (lf 864796144299262110) (lf 864796144299262110)) (lf 2023543) (lf 102263910301754)) (node (node (lf 12953329823) (lf 5460866824533992112136) (lf 12953329823) (lf 12953329823)) (lf 1486230763019452426) (lf 3277083) (lf 85769960456220))) (node (node (node (lf 9740061023700435124228) (lf 94564442865708) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 103915460010125) (lf 882802293383659532) (lf 103915460010125) (lf 103915460010125)) (lf 1826911) (lf 3375457)) (node (node (lf 1543675923) (lf 8053653556) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 7305631313796454940698) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 9076870067985174806694) (lf 105557411561483)) (node (node (lf 8043618172539877081226) (lf 105559559307328) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115288670369) (lf 108864000622662) (lf 106115288670369) (lf 106115288670369)) (lf 208914994790492) (lf 126452897726536)) (node (node (lf 15235113123) (lf 792716006916276232) (lf 15235113123) (lf 15235113123)) (lf 13960249484) (lf 3260711) (lf 864776896805077020)))) (node (node (node (node (lf 1335429) (lf 94562832187432) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 127555161096200) (lf 30239724216359) (lf 30239724216359)) (lf 16040714439) (lf 3522871)) (node (node (lf 10537279629) (lf 8412580083304722071596) (lf 10537279629) (lf 10537279629)) (node (lf 12819226791) (lf 8781370836397368541204) (lf 12819226791) (lf 12819226791)) (lf 15504023779) (lf 3391859)) (node (node (lf 10537312389) (lf 8043645207327418089526) (lf 10537312389) (lf 10537312389)) (node (lf 855787295844155546) (lf 936849888300892192) (lf 855787295844155546) (lf 855787295844155546)) (lf 7449927727) (lf 105562444922932)) (node (node (lf 2214846487) (lf 8053768264) (lf 2214846487) (lf 2214846487)) (node (lf 11953940559313576148996) (lf 127556503666756) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 3211529) (lf 125352379449355))) (node (node (node (lf 4630585349) (lf 102259413696552) (lf 4630585349) (lf 4630585349)) (node (lf 162730472685576) (lf 5903624713299868942348) (lf 162730472685576) (lf 162730472685576)) (lf 14698569923) (lf 3227973)) (node (node (lf 1695889) (lf 94566053838892) (lf 1695889) (lf 1695889)) (node (lf 12550856883) (lf 7305766418486741418004) (lf 12550856883) (lf 12550856883)) (lf 125909316706469) (lf 3416479)) (node (node (lf 12416376969) (lf 100063611977782) (lf 12416376969) (lf 12416376969)) (node (lf 4228341815) (lf 999895885306118180) (lf 4228341815) (lf 4228341815)) (lf 679987) (lf 100064618528822)) (node (node (lf 12819095703) (lf 126451891093590) (lf 12819095703) (lf 12819095703)) (lf 113263053914246) (lf 3178773) (lf 8043555121041219354652))) (node (node (node (lf 7231862348606289805445) (lf 119853210615848) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351139264859291684) (lf 7231817308207136849932) (lf 1351139264859291684) (lf 1351139264859291684)) (lf 12765570287955625000986) (lf 3244369)) (node (node (lf 5435957257) (lf 102262634922036) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091751) (lf 882802294054748182) (lf 105015777091751) (lf 105015777091751)) (lf 131407277777063) (lf 85770967089180)) (node (node (lf 85232590957989897410068490) (lf 102262635151418) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 21475369022) (lf 999900283486847014) (lf 21475369022) (lf 21475369022)) (lf 8121147447) (lf 105562176553024)) (node (node (lf 864779649745649808) (lf 828739306377019400) (lf 864779649745649808) (lf 864779649745649808)) (lf 14698504387) (lf 3440925) (lf 8043600157037493141532))) (node (node (node (lf 79174032212100) (lf 6863008545114027376684) (lf 79174032212100) (lf 79174032212100)) (node (lf 846771849111306380) (lf 936849886958714892) (lf 846771849111306380) (lf 846771849111306380)) (lf 6376087639) (lf 3514795)) (node (node (lf 1812127763) (lf 8053768244) (lf 1812127763) (lf 1812127763)) (node (lf 12953526455) (lf 7453250302382673575962) (lf 12953526455) (lf 12953526455)) (lf 15638249700) (lf 126453166161960)) (node (node (lf 15944730714125) (lf 981890277923536960) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602264933327044768) (lf 130854233178222) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 210014640652382) (lf 119855827861590)) (node (node (lf 55528894275619) (lf 7305604282303086018568) (lf 55528894275619) (lf 55528894275619)) (lf 6376005711) (lf 3162411) (lf 1026906483658915868))))) (node (node (node (node (node (lf 548869) (lf 85769960734748) (lf 548869) (lf 548869)) (node (lf 55528894275589) (lf 8191075019440519381000) (lf 55528894275589) (lf 55528894275589)) (lf 6375989319) (lf 3391789)) (node (node (lf 614411) (lf 8412535047308448284716) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 8191291194421656813580) (lf 7449468971) (lf 7449468971)) (lf 14966964382) (lf 3539301)) (node (node (lf 12013723795) (lf 125351037239348) (lf 12013723795) (lf 12013723795)) (node (lf 1414164371814629402) (lf 999900282681540634) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 15235375275) (lf 864785690750451723)) (node (node (lf 51129237020685) (lf 8486484164185122619456) (lf 51129237020685) (lf 51129237020685)) (node (lf 5033746499) (lf 936857585956028486) (lf 5033746499) (lf 5033746499)) (lf 3187075) (lf 119855827910746))) (node (node (node (lf 1204363) (lf 94566053412904) (lf 1204363) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 999900281473581064) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6510223433) (lf 3522875)) (node (node (lf 11611119757) (lf 94564443029548) (lf 11611119757) (lf 11611119757)) (node (lf 864788446912544912) (lf 7674593213570546450452) (lf 864788446912544912) (lf 864788446912544912)) (lf 15504007331) (lf 3375481)) (node (node (lf 47830836371475) (lf 100062001168438) (lf 47830836371475) (lf 47830836371475)) (node (lf 12685107357) (lf 8781532972581023940640) (lf 12685107357) (lf 12685107357)) (lf 7449976913) (lf 119855827861556)) (node (node (lf 6375596059) (lf 126450683084872) (lf 6375596059) (lf 6375596059)) (node (lf 1613957) (lf 127556906319946) (lf 1613957) (lf 1613957)) (lf 3178765) (lf 864776894657396764))) (node (node (node (lf 4630683653) (lf 981890277923356712) (lf 4630683653) (lf 4630683653)) (node (lf 10994520702000933650442) (lf 828743704692031500) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 47834326425623) (lf 3260743)) (node (node (lf 1433735) (lf 864791188308672564) (lf 1433735) (lf 1433735)) (node (lf 29140480991253) (lf 7674737328758622568468) (lf 29140480991253) (lf 29140480991253)) (lf 127558718357668) (lf 3359103)) (node (node (lf 1515669) (lf 8043645209526441345082) (lf 1515669) (lf 1515669)) (node (lf 106115691405471) (lf 1044957170347261988) (lf 106115691405471) (lf 106115691405471)) (lf 1859795) (lf 864793387331960843)) (node (node (lf 53330676293661) (lf 1026940569861783642) (lf 53330676293661) (lf 53330676293661)) (lf 44535120453701) (lf 3227927) (lf 864776894657495068))) (node (node (node (lf 581639) (lf 125352379449384) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 6272631652368769122316) (lf 97318390292645) (lf 97318390292645)) (lf 122060489244874) (lf 3490135)) (node (node (lf 10805715081) (lf 1026926274868150324) (lf 10805715081) (lf 10805715081)) (node (lf 105015642841255) (lf 891813891356016662) (lf 105015642841255) (lf 105015642841255)) (lf 135805726941383) (lf 85770967367708)) (node (node (lf 120409073885339) (lf 1035930175722487866) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691421873) (lf 8191246172719034187814) (lf 106115691421873) (lf 106115691421873)) (lf 7986667575) (lf 1026926274868150283)) (node (node (lf 11476967587) (lf 5903624711100845686792) (lf 11476967587) (lf 11476967587)) (lf 14027415749) (lf 3244321) (lf 837755297430192156)))) (node (node (node (node (lf 286739) (lf 1026906483659112476) (lf 286739) (lf 286739)) (node (lf 94569074278532) (lf 7305658325498614562824) (lf 94569074278532) (lf 94569074278532)) (lf 14027448519) (lf 3522861)) (node (node (lf 1663115) (lf 8043618180232095678508) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 7305586274501646270484) (lf 11879702699) (lf 11879702699)) (lf 53332689952801) (lf 3375473)) (node (node (lf 7748434236364146507923) (lf 125352379449396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399648923) (lf 7674593220167616217120) (lf 103916399648923) (lf 103916399648923)) (lf 15168258218) (lf 1026915279751708683)) (node (node (lf 720662262378037388) (lf 8486529200181396406336) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235326147) (lf 130857454403694) (lf 15235326147) (lf 15235326147)) (lf 3318163) (lf 119856096542810))) (node (node (node (lf 1597587) (lf 119852807651368) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 8191246156226359771144) (lf 819750800901554310) (lf 819750800901554310)) (lf 1728595) (lf 3440961)) (node (node (lf 385055) (lf 94564443144236) (lf 385055) (lf 385055)) (node (lf 105564995960976) (lf 882802293920530452) (lf 105564995960976) (lf 105564995960976)) (lf 59930162520133) (lf 3473785)) (node (node (lf 10256777031044682629126) (lf 100062001283126) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564735) (lf 8191291205416773091360) (lf 1564735) (lf 1564735)) (lf 24696963152) (lf 125351036878859)) (node (node (lf 10805829787) (lf 126451891093576) (lf 10805829787) (lf 10805829787)) (node (lf 47833655337027) (lf 1044943978355015748) (lf 47833655337027) (lf 47833655337027)) (lf 3326221) (lf 85768349745180))) (node (node (node (lf 13221568645) (lf 119852807815208) (lf 13221568645) (lf 13221568645)) (node (lf 12550774955) (lf 7453151215494289850380) (lf 12550774955) (lf 12550774955)) (lf 12618104422856248672326) (lf 3490121)) (node (node (lf 1695919) (lf 1026920777309929524) (lf 1695919) (lf 1695919)) (node (lf 1387172460461588500) (lf 1044949472692011028) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 13208400242012121219142) (lf 3473791)) (node (node (lf 1515657) (lf 102260353335354) (lf 1515657) (lf 1515657)) (node (lf 7084410014100092207262) (lf 936845490657034278) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 991349) (lf 981886982408585274)) (node (node (lf 10625756967207516225552) (lf 126451891093600) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 1477224663142154308) (lf 3162395) (lf 85768349843484))) (node (node (node (lf 1630343) (lf 94562832252972) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 8191120057635816423436) (lf 95119232770189) (lf 95119232770189)) (lf 6510321755) (lf 3490139)) (node (node (lf 14027071633) (lf 119852807815220) (lf 14027071633) (lf 14027071633)) (node (lf 135802505322647) (lf 8191210135125922136086) (lf 135802505322647) (lf 135802505322647)) (lf 8781695141208057757862) (lf 85769960259595)) (node (node (lf 8043492070650799079562) (lf 1035930176930496570) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 141300197744801) (lf 936849888971980842) (lf 141300197744801) (lf 141300197744801)) (lf 206716307161204) (lf 9328836680)) (node (node (lf 12013854883) (lf 7674512142180183867400) (lf 12013854883) (lf 12013854883)) (lf 13960298692) (lf 3162407) (lf 837755300651417628)))) (node (node (node (node (lf 1106053) (lf 1026906485001322524) (lf 1106053) (lf 1106053)) (node (lf 125355869642884) (lf 882802293115224072) (lf 125355869642884) (lf 125355869642884)) (lf 14966972619) (lf 3473717)) (node (node (lf 9887652990688889487364) (lf 864785691287486508) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11745452199) (lf 7231844334202947633172) (lf 11745452199) (lf 11745452199)) (lf 1585320401323032608) (lf 3482023)) (node (node (lf 1243008891726479364) (lf 837769592691966006) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 102816351084699) (lf 891809493980594208) (lf 102816351084699) (lf 102816351084699)) (lf 7315693613) (lf 102263641554996)) (node (node (lf 846764701413179532) (lf 6443155528) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 8338874188302428700867) (lf 891820490707484740) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 3547567) (lf 9060679776))) (node (node (node (lf 872488965) (lf 100060390408232) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 8781650052977196253192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1794259) (lf 3547567)) (node (node (lf 1187975) (lf 8412697176895033917484) (lf 1187975) (lf 1187975)) (node (lf 3959857203) (lf 891813891221798932) (lf 3959857203) (lf 3959857203)) (lf 13134604253569890156580) (lf 3219847)) (node (node (lf 819742003734659206) (lf 8412697182392592056374) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362592303) (lf 101166882258980) (lf 4362592303) (lf 4362592303)) (lf 974899) (lf 864791188308672523)) (node (node (lf 10671579287) (lf 8053850198) (lf 10671579287) (lf 10671579287)) (node (lf 98530627489893313900199942) (lf 1044957172628963398) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3260687) (lf 6862963500321660567580))) (node (node (node (lf 11074183301) (lf 6443155496) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 8781316788803793485836) (lf 1417261) (lf 1417261)) (lf 52233044189211) (lf 3342667)) (node (node (lf 2214731789) (lf 102259413696564) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578646) (lf 828753600967917590) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 128108608643239) (lf 85770966990876)) (node (node (lf 50031738724379) (lf 981886979388653626) (lf 50031738724379) (lf 50031738724379)) (node (lf 864796144030826654) (lf 891813892429758502) (lf 864796144030826654) (lf 864796144030826654)) (lf 991351) (lf 1026922976333217803)) (node (node (lf 10805813393) (lf 5682227753418909384712) (lf 10805813393) (lf 10805813393)) (lf 12175256455500754599946) (lf 3326235) (lf 6863008536317934354460))) (node (node (node (lf 9740205138888510980100) (lf 1026915279751774252) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 846773498580123812) (lf 891809492638416908) (lf 846773498580123812) (lf 846773498580123812)) (lf 53332690034775) (lf 3408225)) (node (node (lf 1812111379) (lf 119852807929908) (lf 1812111379) (lf 1812111379)) (node (lf 9076626847213796245654) (lf 7453223280784909303834) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15638249700) (lf 9328721960)) (node (node (lf 1286173) (lf 1026926274868215872) (lf 1286173) (lf 1286173)) (node (lf 141300197695665) (lf 111063023878218) (lf 141300197695665) (lf 141300197695665)) (lf 2105533) (lf 126450682888203)) (node (node (lf 8338730055520019054755) (lf 828744803935240200) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1695823) (lf 3309863) (lf 8412580074508629049372)))) (node (node (node (node (lf 1597573) (lf 94563771711528) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 855785093397463048) (lf 56628003282983) (lf 56628003282983)) (lf 16040845519) (lf 3359035)) (node (node (lf 11611021453) (lf 8486367059599694495788) (lf 11611021453) (lf 11611021453)) (node (lf 16040452263) (lf 7305649324896429572116) (lf 16040452263) (lf 16040452263)) (lf 1876195) (lf 3424627)) (node (node (lf 1286293) (lf 864791190456238134) (lf 1286293) (lf 1286293)) (node (lf 846779546229620890) (lf 127555698163744) (lf 846779546229620890) (lf 846779546229620890)) (lf 909359) (lf 9060286516)) (node (node (lf 4228128799) (lf 119853210615880) (lf 4228128799) (lf 4228128799)) (node (lf 1614019) (lf 936857586492899398) (lf 1614019) (lf 1614019)) (lf 3227913) (lf 125353654681700))) (node (node (node (lf 1409392645) (lf 981886979388424232) (lf 1409392645) (lf 1409392645)) (node (lf 162730472669192) (lf 6051198665889813790732) (lf 162730472669192) (lf 162730472669192)) (lf 14698569875) (lf 3342661)) (node (node (lf 1302667) (lf 8486529189186280128556) (lf 1302667) (lf 1302667)) (node (lf 12282388643) (lf 7305793440084505690132) (lf 12282388643) (lf 12282388643)) (lf 128108474179749) (lf 3441021)) (node (node (lf 1237129) (lf 8486529194683838267446) (lf 1237129) (lf 1237129)) (node (lf 4228309039) (lf 127555161325604) (lf 4228309039) (lf 4228309039)) (lf 13651122103079349665842) (lf 100064618610742)) (node (node (lf 14966579351) (lf 1026940568519573594) (lf 14966579351) (lf 14966579351)) (lf 1035941177349128326) (lf 3195157) (lf 774704904257503260))) (node (node (node (lf 1105927) (lf 1026940568519524392) (lf 1105927) (lf 1105927)) (node (lf 11068532857727317475340) (lf 7305604284502109274124) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 12765570287955624935450) (lf 3260753)) (node (node (lf 5436088337) (lf 105557948629044) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091735) (lf 891809493309505558) (lf 105015777091735) (lf 105015777091735)) (lf 135805324288199) (lf 85765396856843)) (node (node (lf 102815008792731) (lf 981886979791339578) (lf 102815008792731) (lf 102815008792731)) (node (lf 175926223028256) (lf 127555698212902) (lf 175926223028256) (lf 175926223028256)) (lf 974951) (lf 105562176667712)) (node (node (lf 1335331) (lf 7231754255613330292744) (lf 1335331) (lf 1335331)) (lf 1663171) (lf 3490077) (lf 819740900531290140))) (node (node (node (lf 1138699) (lf 7084369473998944649260) (lf 1138699) (lf 1138699)) (node (lf 846773498580074636) (lf 127555697999884) (lf 846773498580074636) (lf 846773498580074636)) (lf 14967062734) (lf 3375461)) (node (node (lf 5570224147) (lf 119853210615860) (lf 5570224147) (lf 5570224147)) (node (lf 12886417590) (lf 891809493577941018) (lf 12886417590) (lf 12886417590)) (lf 1908966) (lf 8053391371)) (node (node (lf 51129237069845) (lf 1026926274868330560) (lf 51129237069845) (lf 51129237069845)) (node (lf 9445602263833815416992) (lf 891817191635730494) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 210014640652350) (lf 9060483158)) (node (node (lf 29140078370853) (lf 6125039683181291503624) (lf 29140078370853) (lf 29140078370853)) (lf 7449747535) (lf 3195179) (lf 1035913683047874588))))))
set_option maxRecDepth 524288 in
private def p23407 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a6c29f40158b1600522c4c589002916162c2801498a303f40318c5082b3066c0ac4c8980da322263dc55318f530460468c1084db02341364bdf80de2f7a677c0ef17d508be036822e846f01b411b423380da08ca118c06d046108d6036823484ab023412a4bd5811a2f5209bc06b026d02a604480a89787022c5e1416f811605ba0b6c08b02d905ce0458172878301bc1e043c380de0f0a5f9c39117e501f6026807c8b7f167435b85bf022d33b612b820e82b3020c07b817902b133ae25480328c171a5c30543c580de0f12301c1b5090d1756192831c86fb180c2ea437b86fa15dc1bd4ce988f622b232bc6290cad173e35a85ce99cf104c1f84ce581ea04b2671c0e3055d33860788cdf85fa0aba2dbc08b0376336a059c5b701653376078840f01a1336e0788cd9882203422c8c591012d32c63eb83350fc9171e14a82ae8b6b018405980610b6a1a942e38cb10259335e0428c7099ab19042cd458f80c2021c2c78cb699a717443214c97992e073a668c38707ad333e0788ccc8ca71adc3294ccd811a0a3c0684cb580c232d2665c061199531660598c59025d332e03b8007076d3326036829101a1331e1e6842a998306940418cc0998b02f406782aa99870b4c2fb4cc181fa0b4c6384cbf806e025a65ec0bd055d32ee2cf8600996f0fe40308387196d32e60308cb787960ee265ac00700ed16ee2dd80b2996701840974cb185a208ba657c59f0cb932b61d084c48b6316c40594217842e089a34ec6bd0d3a14fa632c061047200ec03a4c4786b60aba2fbc06118ca19cc2fb8225001e00146234c6580c2168c2e58c649957095c1534c4d802a02cc62685888c0b19cc302463d8d4a18f2654c21503ce09ea325c6290c9516462c880b2994f079c10745b38b6602ca652cc8d06c9328e03080d5012601dc650c59f0b55090e1818242993f11bc218847708b930e60368c38993b02141214c9b990608ec2fd86ae9907153c6414c9986660d72310c6bd0c41170e2e186b50b7a045a64bcc5b0bcd180e34686029917038c6454c9581da0aba649c6610c5216ba1dec06f081e0e241de4c9185220aba647c55708f2187262bc08901c609c462b4c8d8d5618ba645c27105553226148822e8adf15bc2ba86a90d7a1aea643c3a50989321630b85fb8d2e17ea61cc2911871320e2ab856e99031b2c335c6bd0cd51aae35686aa8b7316e40594c7f8aa60adc1654c7d8ac211ec2c04c7b856e0b2263cc1b906b131de15d833d060d1b1e36486c71851187e2a782b7060e187c36486a70add31d60f2820e987702e405f8c3a98df154c15b8c6e8bfb1ad42fe4c7383c6133411545f38d4a17ca2cfc6a50b3d31c603180b318b204ca637c2c9182e0c1a635c6c90c3d16a635b85a897af14fc2ba8bd70d3516662cc858098af014c05445ff8d6e17fa2f7c06518d516462d886b50b4d163e32580b30b2216ea2c3c5ef0bee161c2c7859b0c92315a636c5b50165315e62b80788c8b1a943224c6b83c6089a634c38708920eea633c0fd0b19319603a80030259318e0268be898c3023c62fc40d01a1317662c80b28b1b16340594c5b8d4a171a62cc5c70d4a16d22c6c58d0b6d315e00383b898ab1ad42e14c5380c600ec06d8c3d80ea02cc61e859a8b931a342ea458d8b1a17240964c43988617ba628c1a30259313e35a85ee8ba31adc2e846418d6a1902626c6b70b65312e1b583549893178c0e64171811605c22fac5c90d1a17d2623c12d00ea31162e18c438d6a166a620c6b70b7d30fe2c785f6842f17dc059858f0b710846108801d042d05d6045810502e930f635a85b0987701440544c3983ca08ba61bc6cf0d2b14ac2cac5950d2930d62ab857f178f2f1c2b64c3380de0e241e04c31803e00c41074be5809e2f92617c57f0b331b1c2cc86b98d7215d25e4c08b02e90d4e2ab8bc886a30d4c06583508c3b109c60545978b2e187260bcc170c3d30b60f781f10a99304e1958c12985702741fa4c298aae1602613c6a90c271af430945938d56164c317835c984b15941da844e9847070460e8354984307ac0194c1f8ac6160230dc6c90c35307606784869837047c0c84c198d8e305e364861097eb0b2c30ac57517ea185234fc69f0a7d19a636486688cc71b243314c158d5a1852609c1db013a064a608c29904a9303e1d283ee981b0f841f7468f8afa14a436386c90d1d302e2b68c0989261aac356867883d307a40f3831e84db079c1368254980f0c9418f4c05817202f42404c0380de0ef2600c64717ff1a342e44bfd818603240194bfb8a262fe62a884b917ef15d43418bf58d5a1afa0f5c1e903d615325f9c06f082a0ef25f8c41f01a12fbe0da848097db02dc06281dc97d71044216407d80d203a403e4be980d201f25f3c2950a49120e20783bf80de0e241df447f8906033423f4be580d203ac03e4be3836a2f86208848497bf103c1de4bdd8aea0d7435d86bd0c592f6e196857897b3116c2ba866917af1b2435c4bd583da09525e9c54f0ade12d45e8c6a90d031af43404bcf84ba15d430586970d812f36237845c8207040c08681909797153c2ab84f50a322f262b7857f178f1a9c5e2c6c90d8d2f0e086816e8ae3153c2ae8570978310e421d8032977f14542984bbd85760cc41824bbb88de11dc218845a9773145412e456d8a9e15b21e7c3b5079d) (q (ReplayFast.packedGroup 6 0xa410744d389a6153234ac6950d45376635186730965375e00c8029042914b635185950a59165e2ae82d70ada165c35946cd8d061b326eac0c1016a0aaa6e9c29703da08c26e8c2911b9d14e62998539089d07ce0f981f50a99373e0f282309b9b01940f085849b9703f462c4dc9810e100c2d84dc783720c540b64dc58abe15fa6e1c0ed1b8306d40684dbf883a0f0a6dec28f055536ee14782671b73079c12a4db794fe00fc55d4db58a26363a363c6c70d4d2f4625c8bd10ad936ce2958db18b2a1aba699cd33076d36be640845c9b5b17242d680949b5719ec35f4da9808e045a14cc08d053203426d3c0f501fa28ea6d2c5890b3931660318c58997732ec64e4da380b6368625f82149b3f016c0194d9d8ad2153204fc2a50652027c13d4d9b819e02f46ccc231003a2fa26b2c1b7020a04da62ec4151ac904c60ce8c5d0261365e0dc831505320d3a158c31518210aa615880bb055118be60a862e9b2b0d0c15e83189b27029c0cb4d918a3614aa6c7c49b0969363624a8d8b8cf61b423d0c10102d917762ee87a09b13144c35c4d8785320d5a136c29b04d9361620f85249acb0e441e2479b8d2214c23cac0a704fd1e2e2a986a28f0711bc24a45dd8bba1dde3548c828bbb35943cd85130cd61a042ee855701021e543c18445073212cc2b684990d5e16543bb84f7084e14a428c850907d60f9c54447838106021c21784370f061e2a231c47d08c535966b287949b0710dc222430986660c226c0c081010a09826b2cc830d5219ac2ee8d648dd7155c24f83e108ce1bac2844d659b0235946bf4d8188de1e2c21b8d7f874a11126bec47b09291bae28c84750af9177608f86eb0bba11cc3ca478388c611f43c14d7b8c46305463f4d79849e301a6bbc47508d135d62ab8d738a9e15ba6b8c49f0a1135be1f0846c9adb0cbc18d4d6b87c2119a6b4c6770925177608880830102047c375818b0bba1aac6414d6782ce11a222fc47908bd35960418087085e10dc230878a9ac71ac42b64d6185320d526afc3990965357609184449ab7128c2508032831311cc0c44d5987c2355e21b84669aab059c6a9c43708d1354619285789a9f093c2854d4d8d720adc635830a9a970c8c2bc4d49849e0c626a3c2b7061506260418081038e06226a2cc9f0cda350e355856c861b0aec19e830c98f30a6418a8c7895df006c10745e58396179404941a58346069c0d28aee9a8316a43214d3f8772335403c4a73851a29ca66cc1b501de3362600c06308921ad460081329a7b00fc03180d71a721a9469dcc550b4d34e60c080929a6f12942844d35807a0f241dc8d3399aa01da698c1b7020a05b2697c0e9009f013c5f44d2d83520b4c096409781b2010c04b417182da05c4086846699d712ac6754d2b88aa1202694c411090d349e21b846c872b0e541c9854c86e70de41b9857886cf0d9c1b6857898871a0c336845a844b07846328c430449349607882ae9a470ff42d84d2180d606f4068437186e215e268fc037079a01dc68ecca10129346e24f84c09a230d541ab83271a21346623786a09a2f0a541554d1585263252689c3571a230af418f4d0f86d20a4c1574347868e034266dc2930382336a5f8c1c117e134362928d0b894a143a684c383076d17962d485e49a0f107c6634bf185422fc2682c41b0785340e24f850e9a0312942784caf995e10aa67fc3890836300a67ec2b7060933ee01b807499f30b2467bc6130c5a0d7267ac12f0bea08aa679c4bf0a0133c6236848884eb09d42bc4ce58712300a66ec117025e31542de4cd1889204ca624c5b11891331e1508524998307042404cbf86020d3a2dfc0390b7d32e61c183b89967144c3284ca385420d52639c65908551a6e333869a98d316ac2e0811698a715d4628c63506bd0e3e1c7838d0a991b2603a8c4518a11b16150835685f31afc33d849285e30bc42a282f88b6b01b42da45918102164210bc065042d187e2ae861e8b1f10042c7458780ce161a361c19d18a5090e04282428d83037466346bd810e334235dc28919811ade0338c728d6b100c63446ad8102328a352c19d19c91a7e0378cdc8d2f0674659468d87f632e2345c081197d1a2602b820e80f3018403c407580c201d203bc06100ed01ee030807a896f154425b422580ca089204bc081012d02660408098848b0214122415b8106056a0aec08302b90ee603383b88127020404943d5810e0f521dbc067076d0eee03383ba84530194114422b80ca08aa113c065044d04ce0318132825f018c097413180c604c2096c063025902560408094859b154c16642cb8aa60b2a167c553059d0b262a982c8848f021412343d7810e0f5a25cc551097112ce2a884b2896b154425a46838d5a1a7a332c6ad0cc917e635685f88cfb1ab434146518d7a1aea303c6bd0c0d176e35e85da802b1a9400a45c18d4a17022d8c6b50b61161635a85848c6f1ad432846358c6e18d2313c6370c4d186631b86188c1f18dc30745e18c6e178233dc67d0cf519be33e866e8ccf19f4333464f8cfa193a2efc67d0bbd1a1634b868a8ce71a5c342458b8d92162a330c6c90d1118a631486608c7f18a431f45ed8ce617b22f4c68d0bd1162635b85888c771adc31d45758d8a15d235fc6c30ae91aee35d85748d471b042ba46a18d7e15d229fc6a30a7d1a6e350853e8b17) (ReplayFast.packedGroup 6 0x45a2dfc0f50b7d109671483d10a72036c06280b700de01b4011801702ee06040bc842516ca2a1458580a902da095c18089fd18ae09ac5a28b7118ca07841418cba93fb01bc5c3442580de01ac2128ae713da2b7a212c06f00da10945ab89ed1699109629c817713fa0604037842514f627b453b442587a214e421289e193da27e2212c425079a01bc1f58b80884b280c062802302da0c040378a0f084a2782507c0871709280e037802305120a0c5bf8dc716d5278605b80170152095c0ce80f501b600e4037805f0b6216cc2c6859b0bfe01d44f0821b151e32745b549fd82f201bc58089ed15fd199e2ad844f0cce358a4fcc539022201ac034815093c301bc72382391671108e06380b706e20a9a1e8c06900de01ac4fc853914460f440a68a03033a03d40978c5b0bce38a451680df084e07340bb818113c201a403780b7002e02a412b8423142609ac50c442381be01a4037806b13f2067407a812f18b6179c2e285ff00da283c0628023010a0a0c0f18c59193a108c18081cd02da05e44fe49f3830227ca547c0b7002e09bc0544a65810a078c2c449f381ae02522e9c1170b82174a4f1c03f0f0f035c53243d1819202dc21683d08c9f1304225c54708890f46034806f145a14e4511806b13f20534501864f091e112c088879707a20e64222843708fa1e1a327c06f00d214e408880c9018a28bc21384810f2e10dc2ad844507320f462b6864f07a114e606480b7085a27cc29c806f00d2278c5118a21078e28924f1c53913e6278a500c06f00d2280450283c7140527ae0378069146228ac1e38a3293c7051c4f549df93c60f1c4ef49ef942e0f1c50d49eb80d227ac4f749f39c522a3c1e689f300de2e7c0a38ac6951f01bc29c89f3172e051c55f49f3879614e406480b700de398429c83c9028e27b45574539888614e24f4c65307a914e629c89e91c522acc4f6c3711c6114e61d28539079601a428089f28a7327a429c806f1c52110c563806f00d227b45658abd00d62a3c0d583fd01ba01b4552805f158a31b42cf8501097e319454f4abd80da01bc552828915622af41b48e30958b01bc0408087149a0fac5624ab78a36133a4f4ce2900de01a422189e9156e0f2c55c4b1d8ab615b2567c1e3042d2b066f384b88bdf0a0c2f7422584720892363c6c719052a9e06380b705552a860b382bd063527c66f58c7e8f232c741e58b1a8a7314e422185390f2227c406480b700d22a8451083c71cd12a860a3853893e3110c1e580c9016e01bc21681471cbd1e464f885390f22032405b806f028e393473049f18a7201bc034814714451e4622185388df71aa43098de48a73398c37d806f00d227b47148ac70f2e1b541e680dd13d601b4552805f074a1dfc3c8855b0ada1aa435386810cc614e422784b7086610d401d81e11b4a319237dc0c9016e27c41e58acf13e2398c71483c907962b0437d8e2b15411bee0368aa704721bea4f8c0691c7a27c2731c0c9016e01a42138e631cd610b44f74e6d8c8e19145ff8c6d001204ba735c4271cc6032405b8069028e39a62168a248c9f193c3584e658a0213fc24e84c49cc739940a38e629ccf194c2f84cc38512330a732c427019202dc7328acf885a2b3a279c613059d13be279854109dd399621380c9016e01bc732842d158d399621383c91c522b041d285009cc7109c06480b71cc610b455c4e63884e01bc2218e291cbd39862168e5f973e39761e48b989c5712fc7154af5897e09c41094a658302394252fca5f15ea05f45324a5f830205e452f4e5b98aa04b272cc5570af9395e1f085089cab029c1fa4dcb866630a24fdc1a31b95279e35489e58c260b224ecc20318f5275e4eb89e713aa05ec4f249d793ae27640be89fa93af06040bc89d69ca7081428b84b89ca331a404a4d3f9c9a288a009c0691451001600980051a7d281e2438a069c6b0c9c71a49eb80de27ac1e583cd157d27ae037806913da0f1c4f54e4f88de1662726c3cb079a2e5a67cc2b519f1392e3098e498c5a0d9269ac3831a69391e037806d16992d3e0368b4e9c8b36d46f382c89c870e0c1cd4e41865e0bea71fc59d0c760e6a71ec0c9018a121a71dc51b0af938e61ae8e378c6a1b4a6c9c32d1b2538d60b381909c6703d462c4e31818e02dc1574e2f80de01b4716c49d09e138ae00b8025042919d661284930cc619d2714c0c9016e10b2665c5a10c8e0f2c66545878b0e089a713c5470a9607da712c1e10516089a711c63d0ca9388620e83c49c3f138c6e74e1d864e15e270dc45902b938660d180fd0265385e03181ab0b71016605b80b5071601640194e15850608aa070c0e117d1384e1d58057098938460c9819702022f226cac3231b29383e036823100520342706c6a90d0212ca705c53b0599382629b856c84db127c681826d0a11381e1f083f29c0b0f6c1f84e038236065a700c46f08f2116a6ffc32d014e09ea6fec33506bd342e047808d1a1537862a98de09bf728345aa83c916ad37e633e86929bef04441664df59b5612526f9c5150ca137c62388d729bdf15746b94ded859637ae30c86b30ad90dc61bb83709bd3022400c808d0052085413e4de78ce6185a6f2c2b50595378e044808b03290d4e2a7833d06a5378630a8c7a9a1b023c04680c3018234342864ddf8d52184c63d4ddd811e022c6934ddb8032))) (q (ReplayFast.packedGroup 6 0xd7260cc1f9059115be2a9856e982f31443694c0182de344a5fbc2bd069a0c625f6c319037205ba5eacbf70969279e15a89e6978f029413d4baf8d5219ac5dd4ba5881a10b25ccc1570ff92e5e57f856c9727158423e85989723362c2494b8b819a0d5a5c2c4770c392dfe23d89b096f30e9c6ae4b718a9e1544487477980261de23aec0130eb9131e73284c696df156c2b74b6b8cd635a25b4c1531a8d2d9608882ca96c732942b64b4f8ac60cd42bf4b4d83a203425a2c15f03252d0660b8cfc967731fc6138c82967330642bf4b1b85ea2c660db810502dd2c2e24d85131bb12c1621385289603157c71d4aff89e61aa257ac01f04292ba6152827e9597351c60b8c7a958b0ccc4b64abd8cca113a55bc05b07e91bee37d857095670ea410684c4954f146c6e2413180c604c2552c51b01252a7e17e82f0951f0ccc6374a898a2615d238fc0130e3d2a1e14782ae9503157c55b4a7181ba332a536c1ab1801163e06e858e93ff144c4ff442588421092534c1a71c35299606c8094945b00fc69c44638862118a22fc46f08bd288e06c8d1e84870a1412146bd88021af235bc2870d6d1ad603386b48d5b00dc35649ef83de27ba3c8c05b0f211d961fc8764943f06ec36a4a13837616fa1e8c0e307a127ce01f89f2941f0cd460f46a583821b12345c0630d4914e606a868a81c3135c29c404980920382505c29717a928262668004940f020c0428d46940b107c14d80d0940708141314a01857a0bca4ffc203096927e610085171b1d27de148823493eb00b400d821493df0b6c11949ed8a2612ca4f5c49f098527862988db11905277e62280768b0f013463a4005800a161a4eec41f1981276e0f18e14884b0f2c21247a18ad2127427547979bf214aa3c8c267097e084e0f382128f0f06ec3d0477f81b20ffc2c840938aae024a3b2c38507ad1cfe1ac835706460c7a36ac4170c67119424245e589520f7c2844277849e09da29cc5410a8e30b424bc29104610f46135836f80aa02a202fc559093638342b6401380d6017c00983d1092e0f2c714836e892f01a402f806b002627b44fa444d8b4e108e31b83d486df27b457042278a2614a2049cbc70af9017e009809300da01a402f89ed1415088e2c98c8280bf0f4429c801301260dbc111805f084e004c0a6809307a201a406480c50efe1124503405f8a720f44009809306de088c213877f089211341e885390026024c1b78223084e1e5c2b686b30c6a1b5407a805f044e1e5c14486c6844f037c0ce83fb084616340e782d306b9088e111806913da286a111c14d044601a41f6822713b5088e07a806d00d200fc111878713fd088e06480b700d2017c111842d14090ec66d58496844700fc04080f5033a035c4f985ab0b52316c1d8812f01620ebc11145bf88ca05ba1b7ce2906dd0ec62e283b10b650dbe1e8809300d20dbc4f744238bce178c62d85b107630ecc097436f8126004c0a683d10a7201a41138a0113d606745538e311cca095c1ad827113be00fc0c080d70bc9089e063821d86e23492049ce2907a20f2c29c8013029a0dbc049863301b60f241e5822708460ec410e442398ca16fa1d8c3cb007203d42cd8c550d2e0ebc1f589ed17162cec0438dcc844f0f2c1138b8d04e2108a113c3c9079638ac10ec9ed1705024e1e483cb044e024c5408e2b1511024e1e583c900da024c5b48e2b16c5024e0c0808101b600e402f8017004a0ec403a821d0b8a16a46768092843b067406d803901ea1a9434b821d04360ebc1d98c4c844f03d411380db07960324062806d14da29a4632859b18aa27f42438a86844f0f2c113863393da2d3a113c0db079600e407a805f044e16fe4f68b3a876306042df42278102089a1b7c3cb06dd089e0f0822718ca0ebc6d2436f93da2c62113c1e10472020406a8c650b3631546278dcd025e0ec4057822683bb0d9424b867b0c65004e1e8853900d2005c012836f1c5228941e38013144228540ee803f008a277457a8a0883bb01a41b7853900d627dc1e8873f089228543b285c5188227e4034806b13ee03d40368a0d018a02dc08b817703ba0dac1788a1f05a61cf239fc36f00d238a4512806d00d6109c3cb87910e7e0bc419786c68f231e5c034806b13ee01b450682d30d8d1d961b7806907a238a4512853900d627dc07a806d141a34b44fe84270d8e1e5a111c03f010203d40ce89f301ae16ac2d38c5b002a16c4111812c86df0dbc06a83d107960f243b28b7916e60fb45384765819202dc216806f06de036c3c880c7016e0dcc157436f87a20f2c037806d06de38a472f8b5b175231947158b4086df166c62a859d07a20f2c29c806d00d627844fc8e2915d22d6c07a8d2d1726280c29c83d1079616a401c80c500460fac53e809502ee05f45f68b0506de1d92501c53907a20f2c0358ae901ea01b45ad859d1882166c01c805f174a021c1c38dcd14ca2d045b7811702ee2a3c1f849fd8356112409749e187a20f241e58e2917311d966a5816c87a3278403783d100d62b9c7148b9f00da2d5c21387970eca0cbc16982f10e7d1d960378b7503862e441b5876506c70d8c6468c8293c305341e84425975e0f345da43d180de0f4458d89ed162d0f46037806b1c5210944f083d1033a2b7a1e8c06f170e0f4429c80db0072109c0e685e70b8201bc0358adf01ea) (q (ReplayFast.packedGroup 6 0x121c3b9855500da01ac03480130ada024c36387710d521a9c358828d065e11bc2188d450cd6198c33d8f3f034a2eec228844f092615ac39c84c905a6163c50846e580261db20a8cc45019203142438f370e3e1de43b9815102a61554009856d01261aa435886210cf61b943a487388dcb150c6b387390dca11cc24985270add05460a88c448eb32c043ac4f418c423cf20a8c0c500d601a401182fd1e7e0d0c0b681d9023e0542622c0c9018a121c6224f3f80da01ac54f4a3782ae327a517c06f00d228bc2668a369e7b0adc1834f378ee6004c79b4f3b8a32024a79cc4cd01252bae03582d315d52ec61e48bb08efb1dcc23d84790ef93cde23d876c9e6b1884182474998ee1d22385c74f1a9e1c2a6d8cdb10ad93cce15b858a9a930c946a44f318a2630da225c44b09893cbe6a7824f1b891dce00987729dc313a47704f2d814e0fca13bc32504ed28b606b8a2c96e3154c5b8458d80c61632736c0631cd934ce0ce8ef694e30f3401e80768d2f29c41e58bff0d2e00440018d329e57392c63f4d1f8aa2347a794c4931b161602793c2a505460342701cbc9013a380a792c2951b8512560e3847309293c8e23c8c1e95d3026c5744f218a16282c27a4f1f8112023c1f94d118a8615140874021864e022c04680bf018234440104f1d89420e8c2604f1b9aca0542765c5571d953c662b484f0887710dc21d8bc89e2f128c10584c29e2b00cc0b18e849e2711ec17c4f1186662ce463d4f0f85ca1532786c2b71df93c2e1d283f4970707fc5c14e7d88de39f2784c5370b013c1e045808d063d3c162bb81968717023c1c54f03890a287c780c1c106353bfe19a833310f93bf619983069da705947694efb851e0a542854ef980b61302532c04314c92bbe0168aee87170e2c0194ef781ea04ba77ac4371c553bce70a89b308f6270a765c5611d953bc614e823093f711244fd4b8786660d7a5c1c35d0c5e31ea50dca1b17060f245c34eef8ad23b8c2a64eed8666244a775c96908f62572774c03900ed3b9e0ff823a9dcb07fc63d42f785ee04242a64ee3857e0b040194ee1853e08c276fc43108fa30920e8c197032a07445e44edd88ea024a76dc0a707e13b0e2a582f29a9b154c6a64b4d8aae3b0a0ebc1d716993b6663d833316813b5e15b82b5122d377e6ef8c829dab0ccc5534ed3887e11a2768c11b032138be717849f049e143c047850b065a029c5598dff07be09f414a820b055e02dc076803302c6064a767c5831aa138be127849f0a1e142c20c8ecf1da21514047832d014e2acc6ff83df04fa3a045f38e2f097e10b41fa4347868a0d1a768c32d063238741b68dfe9d9f0cb404d82a504f52b0656082c89d9b059c2364c1b864e306a765c55f13793b264618205122104962b081249d8f0cd41ae4ec5884214c2751cea30d713b0e2b08563126536be2b0847d086236bc2be4b6f8a9e2dba760c3dd006539061cf8e2a824b198c5e2843108fa11442c081251c813afe0b3831a9ac711f46b14ebd873e11126b1c6a90d4e19ac5e28d6308b93aee7568c9e9d73054c6a24eb7977e12441b24eb58c0e18b2649cc930855169e31b85a69d67090412e4eb18ac210c423e8daf0b013abe05181969b6b19f46da4d5d840a35722b3c2b50ace1a0a756c153032136366c685809d5719447244ce988f233a2729c2051ca6098c30786869d4f3a9c1ae4d2782ce349a429cc5103fe214a754c39507893a9e2ca86309a8b156c6a246998d32124a752c51516d7146c739445b88de2dac22d4ea38cd21172750c47b16011a6633d86989d3f0b7418c4d87863e361c18d4e9d8abe266a74dc6510d9615f274cc29f045d367624e8d9c9d2f158c2bf4e95856a157416a4021811600847424e939d020c62748cc0309dd3a3e2c18e1c9d1b03bc6154e8b88de327c23b8b6a994b32941fa4abd882e121a33ccabd0cf13a2623d847911ed3a1e0d981909d0b0c6c18e808d1d013a0e045808d06393a0616182c500652fd62a98bf49cff03942164e7d88ee2dac5dd4c6780c6319a689c11f1a2539ee28d868e96cb10bc29e8b649cf338e42bf4d4b8686352a73bc1ff059139d623e8e589ce736cc6414e718a3614a2737c4f109da39ae20e8c029cd311ec0494b6596ca1112732c1eb041d398e4f286ca9cc307fc628456f8aba15ba72fc20517f1391e1028e3b8aae38ea71ec6650cd933e61028cf89c77320c5e986a90a76279257fc11115fe320a5bfc47916fd208e10282031045382e60a8e0a9c57047c2224e29938e11bc4e64e1b840a080c4134e1588fa11e44db4e0d9c1a270c23888129c1b11bc239880c9b9b151c2a18dcc9bd70e9c1fa4de79bce1f3c23888fe9bcf11bc23987cc904b080c41247ad88de1eb23fac7f308de1fd26e6c22d09e937162a483189b5707fc4314da5921611cc3ea4d8f857a0d2c18c4d6d886e35a602d80570889358e61481531ad9357660a8c509a970bf45004d398b2615b2604cc091905347e28b865090370814101881a975f2ebc2b64d1383b2065a676c47d136930060b78c010639332e23d857c8cc319843534cc1893615645e94185830a0d9265dc56905ed32960488264991b08144f3c9e70ae131d60e1836498cb0814628c2b50591313e19182bd06860c6a622c54308d1310615a8c1886c318d40e3832506320cbc1b04c27865e) (ReplayFast.packedGroup 6 0x3a44ea819d010a01840788a5101a60f2c34b84490ef2294c2cd859f0b623dec1438a491f13341c52b4f87806202f41e24cc387f20fec5278c5d14991b0e042819d050608e411286c319860b441fe83ff148e29245298a570d4b0da43524f8589ba2952678c1c10a0a33c27c1c4c90a493e0603480e901a13dfe5218f7d84ce0aa27bdc085050a31b27bcc141148d333e1418a45199e290a7bbc0f114893dd61c88bde9ee708e452382e11481367e1c78d9e988f311c0e74f71817602f42924f6f827e28e27b6c369148d3dae09b8a389ed3037403c41498292291a7b3c2e1148d3d9616e8a46959f02145674f6385a23d865218d9714753d7e0a78a4694130f2c5044f5d9eb2291a7adcdd314853d6609c8a3d0336359451d4f57827a291a269c4d909a53d56196809b032d18be1ae862f1ced2b1656289909dff3bfc43f833d11153d361928f4c9dc3107477084e900620f127a9c0f50b193d466e98dd104f9077623981dc9e9f00441db4f4d980e06e418c4f4b867a3ca2242c4851bba0342776c10b02d9212619a8eec905320a440d88489d3b158474e4a2b87960f1c5154321811e023404583210a9611b27a4c08901161dc27a3c47705f13d161918f069e870af47834a5f811a022c15e8c06904f297c4134f41867a166279fc17b03993ce6046808b19a51756046808b0ba9334e191831c8d6b1ad46698a6884f30abc13c4ec1886e1114090811f0f0e0464760444b874a112a79bc02f087a3c96236874308cd1fe655387f89e030c941358293063e06e40684ec38ae62d9a3f5c7eb12be11cc3f447eb88e211bc3f547f58fea11cc23889829d73076408f8d929d530c94742824b1d253a16019816b1d093966046808f1a050ae6251820b190d044e15c81130595391e23986509c47144c2954cc78542142a650c419198d14e665085389bb311d46b549e58d02279429d84b697df11945f7422983c208e41144dab9062241c10088749047208c6d588ba97a3144c5e84db18a760b226a2c167189d335666a86dc9a77093c6ca4d018c8218e2668c49b1bb1325e06e8a70985f158c19e8c2e990b12942854c678406377a622cc851dcd1e1e236878708cd30b62a684f5185a311262fc5190a59312e28c8528988b0a74173822e96cf080c71d4b63893a13061d284c0967b07e46434b11883e3c92579c41f082e34da578c1bb1e012bae50e8b5104722cfa44fcaa7113d2b6621b8d6e959311e472c4aa98ab611dc6054a93870a0f54711839c94c70cf415d83048d1f146c2af868e94bb150c7614a098812282252dc40f078528be517817d02f2298a517ca5d03022bca413c82714992846680852493df2f7c00f8be8904f2a640bd8a928f07219c41a8205104d1e060ff8201121d1df66d885308ef300ec03b412f81fa04ba3bacc0501a11dc6195819283e707cc12a476983720c540b8475f88aa05ba3a7c74f1ae51d7601b80768eb3145428988a88e9f15742ad89228e970aec1834743837605b239ec0850106296a31fc19d192e04b22d7c63f0b5d1ce602684c104290a5e0f68297045d10ce71c8aa6802b316c00a84331ded1c9e14f82348e4711dc3c146cd8d9a16021bdc5151c8d0d262b484a509d907560ea834906f51b3e34286ce8e3f186463d471785fa07641bd470b88e2194237cc05b07151b9e0d7808b01de317a372c1b318951b8e4f783c51d5200c417182328dbb10041c383b68db303dc0cd815a83eb09540fa85088daf06ac668446993e634ec3454447893e142a0a8cf410c5903262ad89f0802f04446c140138e3e005c3bc86e50ee60324009847b0126146423440c9888e005c3bc86e502a2032406284870ee6051c0a6847b1e76004c036806b00d211ec04986d915b22c4450886d715511b66037806b099a28bc5958af115921b5e06d868b0072277a223c0170ef21b943b98b1d0d4e2f14009855b0a9e0324062848700de01ac15a847b18fa024c28c8469088e0b4c2668af0888f01bc036806b16ce2b6426584470b1511a6037806d08d21dd20a8c773163a1a9c5e280c9018a121c0a88773019203142438b1d0d4e2f14037806d00d611ec63e809317422d7419785191e720bc43a18469894a13d20a8c06d08f6054463e445188e618720e4c4a51a9d05465758b5c818f14640d240178ef2054406380170ee611ec3af40c7802e1df43b98017018e150c23a846902a607240e3877308ea15542b686a90c4211ec2a186d71e7a114236bc543066611463738d670e9507262aa8b62818f005c3b9847b0e45005e3b981510aaa0324062856d0d4e2f1439e87390ad2121c00b8b010ed1005e2aa856d0dba0724358867b092a15a416886a7178a150406380b7002e0094363809306720ccc19b851908a21be438586e30dae353c38b86d88e17150c6b387588df3031c05b8017004a1be43a7870b1a9e1c5e0ff82a7041e2cf2228c56d0d6219ec35386630d5219ac23784311a8a2eec249845101060fe463346dd8aaa15b4358867b092a15142a186dd0d8e0ccc1978717064e359c18d8eb90e4d1ce600987390eba15542b686a7178a283a0e4c6b30c6a07241b2443581ea10d4228475d82a21d7239ec1510ee215542b686a7178a1d7c507873c8ee315a455287808edb142c1208d468e930c9c18d41a587a614220a8c1511e6e1de437280c9018a)))) (q (q (ReplayFast.packedGroup 6 0x4c4068841314a10d560028486854b0d5452b82a51f0a0a94140802d04610d561528281005a08bc1468a491eca0a9217bc3cb0b110a96520828314860a2452482a5062a0bdc1458a57000a0d545298cf1087e12221aaca410506290c1458a570a0a293c1448a49054a0c5451d8301016203cc017845914d2175c32b83d7070e39ac52642a594822914002802705020bdc1448a49004603441418a43005a30441528d6085ef008c5208ccf14a20a0c5218a45051229241458a57015a0a040798005083e294c70c83590dca0d5416882c1147a0d6c1b48503091e0bdc177863f147138661458a570832293c20e8a4d070e107c529828314860a2452480b101e60c0418a8a3b08b229a42eb865707ad333e1458a57000a104c6674da7835a3d6416f8a489b4700c41e04d99851611242668e189a5b06a42cf806302623dec521859b0c82002400885b1051229045228f9513aa374c26484e90d1a293268ac1a900c604c40008cf30b36167c3208c55025a00240088cb514ae3b8452683fb0d1a3dec2648f5a99e704c45388a4b071e01dc1e58a4d14aa138c1e040018352018c0988001000e000c01d812d147e173462d8dd10c9613243468a4d09d2295c65ac3ff051a31b24efc065148602142cd85b1148e04e652481a91472067c09c8a3c8d770b040848f0e80f301e40d681a1149228f47b68d1480f30f2c098840900ce0a1c04280b30b6216ec5ff859b0c96277c35d84cd148237444fb8a3f05a200ec03c8f8d147211247a786d68d770214143840900ce04c42dd864b0b62166c1e586ba93bf019c09885bb0c9616c42cd83cb09921aee65a868c85d70a1c12241af899206bc5208291055e0aac0d8c3291ea106be26484cd14ae107c5f340c5987e276a002c589018a17f45288005149a03341e682ea818b17f452880c507f2293c0028bf3149903162c485fd14a204c40628a41035e020c0008009147606dc0dc8a391492277c69641af94aa06bc51e85fd14a204c40028a4d018a290406681b114ae136c1df8a4b0d760a2452481c114a629c42478cae8d7703340028a4d0362295c26d83bf149617f45288131018a2904032819918da167c53841b18bfa29440988005149a03145208065033203341458c6d0b3e29c417541af8bfa294409880c5148206640d881af0366366451c413181ba037c09841bd80ee001c1dc4005818a290435d8a39037a29241448199036e28ec04185fd14a206c451e80df00ca368c4ea83cb07f631b43228005099a369c52b4005800a0ee411c8383147e29546798a4a9b4f03340658f829b471aec7b74cc3878e342235dc5fd14a20fec0628a4103321aec51e80df1986112452981c1037636665248a3b1b4e0a241698e1e998717f452886bb147a0fec06f86970b111aee2fe8a5107f603145208149035e06d40d989d51476294c52480dd08921aea2fec0cd017210b2175cce51495090e2828a42826b14145274131947a05244ea40c58b12031466181b1147a036c0db8a3b037a292409880b9019601d42cd85fd04863d9c66140c59986032c06280bf007600f451f8a4b03ca08c4117856905d604d46cf4cc39ebe330a670c4e30461330e7cc8a3883e315ec52b4131826228e47ab81f08263330c09881f09987032c117801d01722fa40f841319986132452a84dd09c6295c52680b9009e292c1688149147a032c0988a51148e3384522413188120e0c06f83c702620ee45248647037207045ff8da70dae294a661c0b9019636620f8c199019627547cd8dcf1ba608d451f8da314860b447b98a57010a0a1c5228a39148e3e5c16e8d2503e2294451e8cc301ba06bc6d3858c9f3729544ea8061033202e406584c909ba138c2708a57149a10247cc8a39037a06dc0d88a49147628f4146808301b634d42d98a4b0bfe3e6c121c22f052e077c521824304ae0aac5224f9b818a02fc1168f7305d604d46cf8a3e9f3302e40658a45055e3e5e5238a4506ea0da40f88a3c9b4729547cb8a448dc70e4c22241f194aa275406d80cb0dc60b44117823503e207bc26484e309c213742a68a4d14ae102469a844114951b8e52a89d501b629240668da3148a291c7cb8a570262293427186e29f2f02e406584dd1a2e0abc6e98e6d865209f2098c199051a1024098844914a606ec51d8da71c3f020c2c641319cda04c4042800d14860eec2648dd29b4729544ea80db0196079470f8dcf149a132426e8a57081234d46d18a4a9eef099c155412785a208ba014c4e314a900960f68a43010a079451f8a391f2e0a742248a530382077c26480250052293c093873f9eee2942014c22d03da07bc14e81c1180a119439f4025947e28e42248a5303be00a401280d10822105c5288a4f024e16267af89d4824f0e1c033803b196e163c32181270b113e5e0f68a4303ca28fc0188029004a0a1c52b86c317e2294c2248a4d09d23882361c28714ae29147c286c2826f06f409b4f9599be0a5a7c9c28d148a295c078841319913e4614b8a429f1f04b40ce814d1479337e074829119be291a6d0c1e51b413e361488dd1046a3dcc51f4f8b978215327c3c3f9070a0f5267ac1a900c60b4c0058c6d18e217cc007822a801700240058cf49c3308ac2fa8e188d8703c45288cc301a603a44ea80f114a203b451e86c3148202ec7c58a4d1f0e08c27c5c0ed147a) (q (ReplayFast.packedGroup 6 0x7c452189df1ef619140de421d9eda2922104cf5f13aa04c450441b1819e0abc1b88a46835f108c2cd4079843a2922014c0791482132401485c714ae13345268c5d035e294424183f2835f295401485c714ae01e452084cd149a132462e8a4f1ebe27540d78c33149506be202803d079a2a4c25684fa805301e452084c914aa00a468b82ab14ae0a3c2668a4d09f63174681402980f22904151802914a2095c2648a551ebe275427d84ad035e293426683cb14ae06c451f826717ce106468141b18472078401d8f69041217b42d141af94aa132427d800518ba06bc0d8841d14ad06c628c8d70835f01bc0d780d080531324002802914ae1334526840f0d3e06be01583c480f313241488dd11ba601e45288d251cda0aaa03cc4c91ba6290c0d88a57046229347af89d500f206bc52941b18522345c0d882ae84630a44099421d86d628f210dca45147e07c61478f7682bb0aac12b82ea8293138c6cd83c2826b0fec1e38cb8826729546d18ce0821b27dc0788a5101e7291c16882e105ba0b8c16d8a391a2a2922014c0291489031614f84dd1c1d00a614a821d148d009e14885f4804706846e4400d801a294c2038a4d0806293c1c883f7180500361fb8354801700a4526815d1476002c203840114a6287c527400b8016003451e400b804e008c0868a570016294c5888a44801b03140868a57026a002c529800d02923de451c82a501e6067462c410d8016294c062800d0292057451d8029149a3de451c82a501e6008c0138005148a16dc528810d147a067434b89d51f02105c527808718b10436062800b14a629140a48f7914720434520800d054a00a452684cd05ed03160a4810d148200a45268f7914720a9406281f114ae133467a863f149103160678149021a29040058a53005229347bc8a3901e602ac0988a51148a1b9414a828f0266295c52185cb099a03120f8c149021a29047bc8a39054a03cc150829b1492290c0d482d319ad05260868a410016294c0148a4d000a0524098800d14a2291406786e5052a0a3c2408a57148613344ed8e67046105260148a4d1ef228e40868a410016294c0ae8a3b01e6008c013821b033a04ac51e814903e227540938a57149e13341c3823719b22944346864717fe3e3c5234237819e180a10dc2c1149218fc14e8f79147204345208237148e0b441608a49005229340058a5302ba28ec03182a5000a16cc2ff82ed0606086c52283691b2e0d3c5218301193a095c1544303821a29040ae8a3b054a2b3c10b8a4303c20c5451f8dbb14890bb626484cd1f110b067bc8a39021a29041698237846e3de451c82a501e6163414ec00b14a6057451d8023004e00140438a4f082e11943ba42378016294c0ae8a3b000a033c11b80870c66293a11bcf79182228e2086c10d05222912118c15d147600a4526845508ca1af4527410d821a2754016822f19be2912086cf791472002c529800d054a03cc016810d0b6a06a4524802d0be907c620f8602824f105c5f7410d8016294c0ae8a3b000a021c36a8a4e801b008c013800501a604c4068841114a1002e016800b148207c414e8127001629040f8829d1ef228e40d58029149a11240ae8a3b021a042c15280f3005a1b5c2e6864b046231c40428087001a290c52783bb099208dc28382ed0a9908c6016823083e3002c520802d058207c452282910463125c264823083e329240148a4d01e63de451c82c1035611241528c71026a07c2160c00b14821624522400b9ef228e400582d3081a2922005ca45005229341608a57099a0c0c7bc8a390356112415280f3092e002c638440d948a00a452682c114ae1334181800505a229a45234303805229347bc8a3901e60a3c1498a4314920b4c2eb86d685ef33d45248a4706d23252160ca451ef228e40d58029149a112415280f3052a122462c8135810a021c09a8a4282bb29140ae8a57058229047bc8a390346020c0148a4d054a03cc0118027000a0a5424482f701a203c452883fb148e27ec2c68a5305a20b4c3528a4885ef057452b8f791472068c0418029149a018c15283f70832107c20985bb149e294c528864b070e112417b83b682bb291420680cf005229341608a411ef228e40d180f3000a0a3c1498a431492078c18182d31b321adc52985f10ba234ac0ae440d805229341608a41099a3de451c80f30046009c0028a6d199e034c098849701a2294452282d3082210345248a4714a6293c1b48cbf0d69333e5228f7914720b045208ccf148e0b4c5248a6d000a29a2536c029149a10241608a41099a3de451c81a301060a9407982d10b1a125e0148a4d1ef228e40798023004e0014069813101a22944208840d14a629b452742c1805a0b0424b8a44858300b4160829d0beb3d9411742c19ef2054c688802d0bea04c45288a4519120a447af8d2505820bd44ea837501b628f22faca5509ba295c26b85f5199f00a452684091ef228e404181a3182303cc152858c8beb0b4414b850a80533de451c85f50052290452382d314920b44002863f148a29a61b483568c7f0a4c5224029805218fa372cf791472008c013800519b603c45248cc905a6290231fc02f078117d62fa841b14a63de451c83f70356103c528813101e60a9420a8a4f010e16322fac02f1805175e2fa89da8b130a4401681268913008c013800501a6) (ReplayFast.packedGroup 6 0x1162aa861b05ae2f1461481ab02ee0112064c1310aaa03244ac810d19061aa43098c7b11f104360bb88f9067a0aec363859713e206ac022c04501ea3372064c1310192047c0868c830d4e2f14354866b0a82257c23e8093141e14644a4832b03b206440a981a508c50326098817705760cf40998c830b2e1b1c354812b025211f4309862111fe032479e8c7b02b601142e941338a8604c464186a90c4204ca0f0c6151cc103ce19380f2837b298c63b824506fa056a099cc77067a054c6bb86c6826315a4098893b026622141bd88cc836307241278519063205861978c3482bb321428c852a82672f6c2c1856919061aa4310892f02661464049847d021a24d2098c13102732f6c75c858282670cb42b485411a9e321448b8241023e07644668b69032104c62b488850a2a320c35486070aaa15042a285430262134c2238241167a0972098cd7f022223345cb81f913d504362a18d6f1ad6058408640f39ace03cc766410d95e6121a079caf1157903be28c83d31ae10386127850e816f381c1cf80b1806612ac129807b87c2143a035c0a901ca303201dc03317823af2014c0b71d1a03bc37c83f0804f0394054402581460e9c1f9400f8a921504179400d96da096459f400b81be348a004c5250832143a002c089064e0012003c0e304d636f2002c0a31e29000e1ed8d3680030004168800714823de451c80030052291461c8a3f0d863e42000ca45000e29040018f79147200a40008a49000a290c3618a3f03ca009a002c0011492001c52080051ef228e47af89d5001200a4069800b03da003451d86c9006a00ec51f8267041d000601480f114a2001c52080051ef228e47af89d5000602c405780d3051a000452b80750b3634b472d400d9b8e3d541584007948e3de451c8f5f13aa002401480d3000e28fc01d80030512292452283690506290c002800b055209a417f82d10d9228ec0cb8dc6800f000c1448a49148a0da41418f7e800b000c7af89d5000a29041448283047229145248a43147e291c1b48f7c800b000c0588029016a3d7c4ea8005000e29247c98a4514a203cc0704007800602c40034009805203b45224003801a003c0018a41000f3d947bc8a390052034c05d8f5f13aa08bc11a8a4514aa03c407684e314a228f452680250d2d000e5228003001e3de451c802901a63d7c4ea80ed147a06742fb8a4705a20da4003808501063d82003cf79147200a40768a3d033a03c452880d3017a3d7c4ea80610b6230f42cd803d021a01ea001c00f1ef228e401480d3017a3d7c4ea80610472291452a8a3f148e03c4076836914a228f40ce80090b6231b42cd864514e204c4525800700061634110868d00d500267bc8a39005203b451e819d010a020c7b18008826300a406980bd1ebe27545388077021b292c1e5806b99ca2932007cf79147200a406980bd1ebe27540308a49035229140788a5100d62904169822514aa003c51f406b948a01ac52480e19ebe275461c8a3f007600a40868f79147203c452881a901a60184644829714aa07bc52184e11ef6167c679406f817608ba035c06b148201bc39f802880df01bc522407983ca367a037cf5f01e62752035c2d11ef228e452481a90052034c05e8f5f13aa01841128a3f14aa29140788a51001f00242d88c6d0b1a166c2f98003001e29c403b822b14960f2c26483bf1499002601480f114a23de451c80d31ebe27540428009148604b43c88bff149616845384029948a2954035802914820a442718132805301e45288a4500d601bc00281b100520ffc1fc8a57149e0a5404780d0805306c4522806b00de00140148a57052a34340684029948a00a40708a43050601e452881311ebe27540308139010a31b42f989db0b7218140f1815d0526091c19e8a488273291c5228d0f027106c60708a4303c60a0c7af89d5148e01e45288131148a01ac03080cf07ee106c20e8a5314ae05746d381ab1471057604285b90c0a0572070cf5f13aa038411c821a81c301e45288131148a01ac0378029000a291c0d88ccd01c20fdc20d8415083a28fc5298a4f14ae07840438e25051630fc0f882168363291c03c8a5102622914035806f005229547af89d500c200145218085050617bc2f98c3f037a06c406883f7083616e452981f19b4e385c51c41b1811e06c437e41bd948602140988f5f13aa018414a829314ae292409c8cb48363135426d851081c307c4522407980f22912062c40f085901ae0358079836210b2035c1b1149a00a40028a51037a293c0628a43011a33346648a41046201ac51c8f5f13aa01e42c78289043901e60ce81a900f1031652680291ebe275452881bd149e32dc3248c3f046e0314520828313b608242c782d11eba28e2062c241037a06c452a800501c203142884237837a293c5268a51046e3244520423780523d7c4ea8cb70c8617fc0f182830b1e171c5238a5702720bac1498caa837b293452883fb1ebe275409881b100c2002c002808f199229040de823114860abc2e38a470526295c52481391ef617cc35b82d105a63daa118c0051c6233320dec1b1000a023c6648a41149a00a40de8a57052a03440358a39048608261fd8f5f13aa04c40308a4706d2292409c82d31ef617cc4ed41bd87f63d7c4ea83cb026200a4030828b041208e451f8a4706ea0da451e8a49033e))) (q (ReplayFast.packedGroup 6 0x2ec6e781e500de1324069807d01ce012409e42e785ce1b64602413d809a05141688215095a04f40008a6114ea0e44345413d87f6020409e8b15155e06747a940af809a2fa405d8dcf03ca01bc36484c901d601f40738049015e04fc5698a5915c2051410a8a8d097e060456e8a651a8204d209ec043078e0e0c09a8d01073902be09f814f15cd025e02681e500de0b4403e80e70092025c2c38257015e04fc56f40af962e29dc0a286ce812f161c057804d17d202ec6e781e500de1b2426482d101d6039c0248257027a1bf43938097028a085454e84bf01ea2c9c1c8812c812f0124073804d17d203ac0f2806f05a2095c39380bb1b9e13240a282d1042a12fc04b8d3d0d162a0c1c8c3910b99025e0008ac3012e04d2393cb311516051469e8ad08dfb04f402681e500de095c168807d01ce0124393804d17d202d40f280690176373c03786c909ae15a437e4727851a29cc5898d3d028a2ab209ec13d051a04fc0268be90176373c03480b503ca01bc36484d70ad201f456d86fd978230b209ec07d15ca04f45be46f1833a06a45914023891e008a376c1571d611b965e084448db3153436bc43f087a00ca36ac04d042a127439c46cf9a7a2ac2364c1e50f420852361c2570b0d1ade24f85f705811ad607084191a9d09160f1828304890a161428244872b02f41ca46a589560934285469f864a093c13d40979a82025a34bc08d1409008e1fc80df004631ca189c1b906263bb2347c47d11f119d60d081ab15a901be0378be880eb00e406d80748ce703c4216464d849e111a2c5cc17154d15de1f8836f07dd116e1018234879f0f8469b429d843a13d213ac9d904db184c158423784da08dc194832d0ff61f5419287ef056e0d94795862d0222184c60c844a84db08dc194832d0ff61f5419287ef102e1ec472589d882a3054c0a84237865a204c11b826d065a1f5419287ef056e205c3d8851304060a741648491052509b619688130dda1bc413a826d101909d6196880708ee10c4400849d0aee0e94643827507e6109c1e9845a84db0c9413641f7849a12ac0fb4237865a0c943ea8237100d09b61d282b91d8108de40c8813046e0444136880d1c1a10c423b8801084e19d2136c819102610dc22283991002109c1e7864d0d0209b211bc8190fde31fc30b8673046e08ac136c81907320e9440b849b13d908de3f78c7f0c2219a430c856510260adc2a9880d08622eec11b858b07a6205c24c826d190d1a3627f89ea8caf1544659464991c61f1c0ab88d48c7f188433583070a7a2f32073c0e718c51856199836282a305441af46058a260a722fbc5231a6d17d66588333067a1f622f9c0d519f517c646a8c77118d17be1998f091df917b64b484730fdd175e198874a85130a241428b4885b30b641a8413782f22e1a083c107026d174e08581728ba310c423e844e8b8f0cf460f45bb88de2e122dcc46f0c3916d62378c8e8b5f2fcc73585490a11168e1cc84448b2f046409080328847066c211458f8a2a14aa2c4c56119950f761ee8f368acf144c347454586562ba229fc3fb1985144606a875c8a0f05e436c41d585fa075200cc02b003113ee040873c82eb06dc0ba44e1882e3c0a269c3271e2913362a98566892f145c729448d8a2e280a010c51513c1006600c80208913265423d899e89072fcc1de83f08903153c2a989048853015c610442381ae3cfa097c1a3025d107669f8b9e83bb071c0ee440d88f63ca2202c74b02a6354a1eac317178e3a021dfc47b1e810e5605c84868723192c09a437d845a07da1bac51b1e622c021b5c5610666326471b858086d311c40ab8ea286ab36cc2b6434f82223ab21a0cbf307dd0cfe24e8c868637146c61a43038aae0bde2b686b305db18d476342eb8a2a1a82171c2051c890b861ee83a107e50b4e24d8b010d9e2a02160c50f0a120a6c292406d8a3601b2158c62d19310a9612981f6854711d46a9429d840609a2149c5310b2a185a145c043073616bc04a42698aa61a8c2ba86730c3236c425a426780f6151c6b742598406207a12ac3331aea320c36386b3091a18d45c3424796ce20f2121c33318f908e60ce81cc846f126c2b2853e846b0adc560423188de3d1a115c43707c21e1c222406b893e01ec2638e0700a609bc035422589ba1c9a10ec3951805086e0c980510321085e02b805303290826080816e83e33cec27a41ef8a1e0fac13e41ed8062095414d85e4836312ac03d415b8086035c0bd8dad02b5069628a851b0f2e27e2099c24f064a09f2098c55317b904ae1d38444821b0cb40c840f39d4e14aa064c08f082e3702006c00d14f101e62938b8e80db144c24d85291bf212ca022c06d00f100ee26485430a8a155409880c9008a00ec08680f3025626fc64688fe8257150c1d28e2a82531464223410d864e10c423e8c830d8e024c35486af0d4e04ac1978341067e19ac2ca86630ae60c6c227815300ce10242318087070e0f5432a86570c8a16ec1dc84290a6100ee02285430a8a0324079813102520ad408688b508fa0c9c2a28f070ee6150c64186c70d520cbc309831b06320b2c0b1825302222de401d412b8862358a094c875021b151406483270361011647c854501920c9c09885550ada1aa43538613008a0cbc18c824f115e398442b404582620ad42aa810d008a279a086c2b51bd9) (q (ReplayFast.packedGroup 6 0x7d60fa850c8e9f10dc2a6474b8f22267a39ec34b069a034239cc3891cd5121e24381bb08d9187e23e8dca89130af41a18b1b189d101623886ec84db09b463d4377845a3c62182c4a5133d0b565bc811b006506ce1928f2e803311cc478401380261d640d980fd05aa00646ba847314090b566ba82d506f628c44fc42d5940a11bc51888a480331f241bd87ba8027004c64186a9036603f42a785130ca21abc2ca801905aa1ffc23989a685ab072415dc5191c45006635785950a36388a009c0fd00260c8c0ec811f1e9238d40c881970506058c0508019012506ce49480fd0026320c354861311e606cc42988a8836723cc64186a90c2624a415a82c903f2155c6f6811103661ff4494824f026609dc02489a508e637bc51c836d06ee0de478d8cd28367093c13e40198a321dca009c2bb00260b5428983030fe237bc239897480270c1415d80fd1906004c354866b060625cc46f837b112e00641978327049e1b5418e83d302a6118c4b8401382ce0c9c641801311be0dec44b8019065e093c18e401999061a9c5e28c35154e14640e4897880271a9c5e2816700320c9c50784751ace152c75f8d870366086c009430585760b561818976857724a407e88c919060dec35788810b2a388c28c851b039224aa151c33d1e4611e40ab863f0d950a0e244847908fa265a123c32d03c7029c0c941a788e626a207ec0fd135a144c49688f512aa069c4d181bd0c2227620dec33d178a31ac60f84750809069e4aa8551067a158c4d4810d88f2393a07ec10d034e06f40f1833d0d8e11d464186a90c421d2c0a98d530c260aec2a7851301fa35d4385817f059623ba0f1c1a7037a1f6c3a741bd925223cc19e861f0d8e054c1518a3e834f254c3f3874e821b05dc08682470506290407ec33d0576157464183530d8e1aa4353851f08ea188430d8a6318ee0b5c16a8153034e03f40f181bc85070cac49488f3067a187c59d8153022207640c8424792a6235c2898246821b05dc424873d19061aa435386210c361ce4086855d05761d2c18282d705aa054c14181a301fa078c3638475037b354c363874b0a2635d422b88ef06f606f2086cc830d521884464891b06f62cec79e81c3110204440a9810c8e73212448987391289290e2898d74948323246338836947f2e644d0491b925a0d8c48d4a3d8a42148c06848499092246c424833d128913d627a8d3693b3276442a4a3b88e635ca3a7c5130e9d28e66a88758946712644f649278842312a3edc7db08e6249a3f3c7e708e62542087c10f025600ca492c7db08e2249242bc15f10ad2826504882a94630f846934a2b9d8a3952504c20510392816478837b114d280e2378aa893f731d46c949f991e211bc47749f7865a029c0e8427d865a09f239ec953135a25dc39e8928853b151c2a5829c93e310ec0c843ff83723a1a009c01307fd1b9600986e48d2f004c34b46d780261b5a214c0130851165e009859687ab004c1ea40c980260322002c013000927ae0098c6093bf004c6cf46f980261be24edc0131e0127560098ea8933f004c777499580263a124afc0131ab512160098484915f004c749485780263c9a373c0130dcd134e00984d283af004c0eb438b80260e2a1a3c013068d207e0098ee28f43004c74047978026370a14cc01305311e560098bf08b6f004c2db40d180260342019c01300651e460098bc08eeb071c1b247738b22353a27acbf309e91da60b8846a8ebb004c0538d931caa3cb437381948e7f126472b473d86621ce62ae8d388e4f129479041d5819602e415581d48dfb0904285427d814e09f2378c5131ae50b9e19282e68db30e7c1d380b08dab093c6e280e08d9f0e9403546c98756384c22240b7802602dc1d38e068d871b0c18a8d6e8d870f8403d850d094a341a347cd6b1aaa151c1f0807b0ed211aa058c0131ade05ac058464f8a9a16460098cea82530904094458d81da2a1a2c3c1111bd913c61938aa0876f0fec1db44e5873227b2250c6810c2636c44ff4469865a1e52055c0ab00ed109661b8b4e8813395c2a38d6a87ff152c36b839184a60c7a173c24f1af20c742a482bd03821b146a741f38aa22c2a0f2c437178506a66988d4b1ac9039e0738a3317622ed20a4c50109e104f6284850f053607ca073c425145628c2057c3a50c9d025e2508c31195901f625181e5098501be4118daa80d33a2434788fe809b29fc0c08b1e808701340f28be9017602f46e780430292339436a404380d201340f2806f17d202d405d8dcf0ad2010c27284dd042a3e2c78e8ee28087051403e80490086053c53d4043827a01f40578097009a2fa405d8dcf00d202d40f2806f0d92135c2b482d101a6039c040804315322cb407a83ff0b1a06a40d58b2105ce2caa021c13d00fa02bc031804d03ca01bc5f480bb1b9e1b246d0809705a2034c0ce8469159a2afc1ff80430d86164209ec07d015e01345f481e500de0b4407580e700922a145948145158e1b0c69e407d829e01345f480bb1b9e079403786c9009203ac6d0807d14fa01345f480bb1b9e01a405a81e500de1b2407380d301d60b442b484d7012e3684057807d028a020409e8a9b166203d4204858d03561bc41738b2e827b020407381e5009a01bc1688be901d6034c024813d08121b0c393413d833a163407a8ab880fb02bc04b804d17d2) (ReplayFast.packedGroup 6 0x1bec2b686b30c6a17d400a889f1bf900562ae856d0d521a9c30d86fb13ce07f410385510eee188450382b50aba0cf41a98a6318ee3a5416b8499048a055434e80150c011dde2898a3b129117d6190855d0ada1acc31a85f51d8e15742b686a7178a1f9446287f888af17c43bb888b11aa115c3eb88c79516320a3ebc9150a26155c6f8445791aa188419085f50fae1f7446386c71e7a144c22b8a8491ab1a0421b822b15260e6451948c791160c842fa835c91170c843ec85570a2628ec48f487d8642155c2b686a90d4e1acc3098621178a18d42f8837b1dfe21f4763888a913f060c521488b9116227c462c4a506a521f63da887f026e21f22f8c3210aae15b435986350d52188435388c5118e3b1c2f848c79d8e06f446a48c5918e3264462499782662a0c05287a086af093c1ab494584a622ba36cc4370db23032378c5730de10c2e120830a910b379c2a886508fc714640e440c79592031c700468f87c2038417485470d1d1f7e1278d490d6a027c1a344e58fbe11cc442432199061aa4309832109ca290c6f389450f5b265c23987ac8f5f1ebc23784710f7d1ebe45a84730f7913961908c830d5e165435486210c26154427285130ca2379c76188110fc60574120824f0fd631fc6a3817f0f5e221623787dc9023144c5b547e3902211cc3f144e5948622141bd8de68643320c3538bc50d521a042ab83e1064210dc6ab8a9308ea12642c08093065e14640d984e504550c861908a9d894a2a5a190c3e119061a9c5e286a90d02155c53d8547093212a42558d6b08ea16041978a430ae612cc1cc822b07e6111419180510641222664186a7178a23441bd8b0111112a6e54c837b152e220a54cc8cb152f10dc549ce571ad6146476e435399061aa4310835314c61bf628c86fc91a3232c4688b01086e3762291c24f0392148c1ab4a9187a63802152c2c305492a3640282430fd92a2e35486b30c26188431a8136950f1b4c5a74a858a9e19443164a83984e3522520c2bd0e9d1d7628c84f4854b12ac15246c3865a1d7215fc4a7057d0efe2548a40821f03fc08740638ac20efa00ac0630029075e6f181d68d1f1b0c34746b7819e1ada22dc51308b510362b0840c861f022c187415b8336056a48dc0e31235151613b81330a8a02240508857068e1ad42a4859102c635e242bc24f05d2334c0d9841910ad14ce2998d7294ef320c68f86a8922714dc34886131ced039e073814f12251ffe6ee8437133d0e2e1c587fe93e329dc17d422d845a0bea494c9f108890df62a3892908890bc66ca8c4f1ba60bc20e8c01b02460742178cb1905e10afe15f837c95030d4c3b4c12914c517ce1f08e5701c20b0420f80cd0ed107be192824f03dd14e629c85f294fb06ec0684a7b87c2395c1608f71082615da53bcdd31d3d29d6403895d054624ca13cc08d011202d4060827894e73174710850c89eb129427a4a7187b6034212ec25d1d6a0d72536c51506a929a61e98d02947f285428049738a8e1422119c233143201f2478c8f112e522ee28988ba9437109c11846958a2a1a524ecca1b147e2762530c81708e6273252ccdb50d41295e24c8d5e9373156c2ac89b88a6714cc52445d7883e0b02133c5d704ce2ef245dc5151175099e120815304cd295618f81b90411294e1d08032881311d428c840886af0c641ab81b9863206e418f4a518a2a144c4604a45895629123ddcd290f75293e5d283f2948b1644522808d141d29360678b8a83db12a40f68a40948b164428180c11489292e4e7847b137929262a88bd4878b0f147108c5d019e07d2523c4dd0a1529162548a0f17fa1492520c3df0a1d28e61ef8d02945f34342c849d7998a19ca413c82713ae0f245178001147205ec5484a3f879a0f2c5c04a39952e0f2454c4a3580262152512c09d085928865f98dbf1ae1286614b8225088d285e5068b5707962d6a004c0090a1528565f984db1ae1283e285850d011e1642502cb7516e60f2450a49f989be08724edc039006e00024ecca17078e286234cc4270d31269e4dd847d138d107620e89a71cba28924eaca2917520f2c5d149a79c9a0f1c51046998d3214c2330c6610ad9204640884711381265e3d7847110b904de786813718fd1f7e3ef84711269265672c844b190e0464090895e92f3112c1d282b9041a1b924bbc049141925d60fc89e692e726fc238880e92e3160c5ed401980321f224a9c24114c525161018c50925707e4088844a8043109c010458d88d2163413e49298246046c4af486d8896321c091811b1cb2257a40dc81b1052080443646d5876a2e8a2e8c5531e650f562b085d085d30c9436a410785d2041a07fc4391d79005607f801480530274014430f861e0f5248dc08913b5002e0d0800a816f377405b4321864226522eac5d513a922be74188ae92272e745d183c717510a762a1829c91e72ecc5db83c914690176051805c91e311bc239880a91531f842388936910b1ed42398884914b26d4239880486d310c423e83688eb324ec23987e08d8b06e4362464996fe1d622f8c6490be1214e28c8ac890933cd436547718aae15fa17ac15301221dc2084c10905e91ff60298057032d075e0eb819687470e8c3fe47ff8dae119a3fec49d07561d2a3f8c8db066623923f3c1b919451f6e1998b928f770e542bb47738656344a3accced137d))))) (q (q (q (ReplayFast.packedGroup 6 0x7dc4cd801313321dbc4ce84ff14522a9478b879108ea35ac1414013895a004a0fbc1f700250bee28b852a85e71a4429541f7924615a424e867d0a321dbc4768b6309ba296c426899d1226228c5598c8317961aa419786130f86253c63d81f9098a222c1d082fb05e607dc35d80329227145453689130a55248e491899d0ae21aa4309833f03f23144476467d933a23b433e88a315360dec4cc4a9b91da19f4451844704822a6c2b484f5109a08640ff8bb91dce17e43044a9b91da19f4451892315361aa43098e6110992a6e4ce8571124519f64ce8c85039209044a7867d124615c4354862114c519f64ce80130392253c35288ed0cfa07e46ef467d8ede0e8c26344eb84062ee43048c150cfa39dc29d89fe802726744cc80130a02320c35785951c46146428d899b094a15a42758bf31a6d08b62a58543045904de31a86190c4e04da54cc325049e3002106c20d041600ca4edc9db00ed282623d836a913b212c19988429053019c043840118d918ce319882911ce07fc44e487d90fa282253dcb79060929662898a588dfb17cc53d46958a2a1a5437e8bce950f35e42a480e08d6f082c137859712f10b8668186b71b710b5605382e1086e25e415c82d486af0c9424f864d049e2acc1df88af0f420a841ab4a8383f23782538c6a90d4e19ac5e280c694b7136c6df435987c201ac5188f2d06b11b0614b8e9087f30fe43604a4d8c6e1d92523cc550c8211242038f4f13f9291601e8077192e036c5874123819e32f202ec12300b9290e2098524947b2d5c2038b5c8ddb2b14376896c8497092c15f4a339ba63bc418c4a29841a0eae1d584c6944b151c559879093b3155c30e84270ae614c24a4cb6f1cd2149c6044109821215321a0c34113b1251662e8a5b18660fba424c8490afd24a60fc84c6891739c42458b00923f145443d491b893e0022251c3e11e4902be05784a3098102be78e8597015d23a621b8d6d1cc9235624f8e5691a311ec2498d8b1601227e21b849f0e9e0f74364881e913712945058a4691170e841d4881e8edb0aa43b64889840621a23b6c501167d1a0e15b856108e6055c2188daf146e146433686710d06189c24c876c90ff219423987b085e30bc42b4848890fb080c100886e90f309f42348399051e349472a4825904a21e217ac6170c22182c635826505ea3cf242bc1571e791a762568a5107321a7240dcecb0b011fe634b8d6f02ca29123f2c3df1e591f662a885130eed1f5e19581d902391f0e15e8d488f73108465243599c0e0d645128c0c85a711ec16947778aca146c3bb402780a6009a241cbf309060fca09ec3e102791dde23d8e9a8d2f35ac72b807b1ade0e540dd86968d3b154434e8cd1118501761d3805c8de335ac1f0858c8d3b154434e8cd112211b86396846f0e551b1e0bc8c9e8813081420441f587b607d2204c55108111a7628b8e5e8c6712b440d461b947a142a075c04918c603ac1fa4601837618ca0e8c0a103a109be1df839f07be09bc1f945f781462ada2fac24d04f9175e0b1831e8b1b175c28442af87be00ca0c9c0a7065a163413e84691b26064c124824d1a4a040415783f100b20fd22f8c163141d026600a803b02ee12b417f85f104ae0cb4053811f032a35942808aed14fe2aec6db80f518d202622f8c4ad00760bfc280853985522dea22bca290a7229fa21dc5190a1510263508e0b14910b5e25282d686b3033c1ed80e703e905260b18ed081cf0f6c20983ee8077005475c801503b20054195811d1e920d6401d81210872390201dc557002a0cac25681ed19061abc2ca8409032e10ec25280e707d603f469b850f1cd6282c01d8543029100ee2528d370a3204f401d86f11609039e00a832b081212b449480cd03da03f42fe8c030a02039a21dc015065610240c8819719061aa4340856b08ae0e641f58a33027a0b04066843a88af0054195840903da12b449480fd09ee0f042fe80e68813047c00a43ff8f22193a1acc0151e920cac08f8773023a06441ff809d08120d640b18a2f05ad0d6600a832b023e0ffc0c8877306b210ec22283eb0bed102600a832b023e064463c811d0812058c1a28a2f0011102600a832b023e064463c83ff0ee60d6421d82a1088a0fac286426784ce10a21a7c8570d3d0c862f2850b04a600ca16bca3d05ad047608e8eae85af142c284825114e1099e0188af482d731fc1a78f3c8243251426940b782d6048401380b681cb10dc6ee8d6b1ade1b640b58beb01ca02da122cc3508121b1a0aac2671cae189c28c8a86816303fc21b812b01610056190801502aa09142ae83210ada0dec359863513ce1bec0fc835305ae144c6f78a3b030637f444d4353864a093c13b8133077e022405287a1115e293448d42d786f615742b686b30c6a3b1c3dc42458aba15b43598635048a15742b686b30c6a1a9c5e285131aea11c476388e307c210dc6ab8a9308ea129458088e8848b3b1c3e34155864200540aa837b048a0b5c2a88c830d521acc35586130c6a0d4c22b85130d42060c1b2445785960acc5414353948611c44418a9b07c210dc23384a508ea222216bc87f0d1e155c2898df112390916190837b0fb21ed43708513049e320c71d83bf0d6607e431a899682ab15442ab87c30ada144c35386ab0d422f142388a99094a234200ac32110fa095c2f884570aba) (q (ReplayFast.packedGroup 6 0x5b61e681451419050e5ac83cd007a325c1c28e3e81e334bc5a540ed82862c3401b8145088628345aa80ed018b03146fd40ed81b600f403b859d0c76390c1cd8b5707022f7a069c3bd16ad02e628e8b60812b04ec56b40378d2a00dc5ae80ed161a06840788b5b091e0ff42db80d30856197c2f481cd012a2a8c0768b0d02da02e40bb817b041102560788b5b006e2d740768b0d091e0ff42db80d3007e0604649809482db00dc6a986950be613840bb831316a6042c05c816d062e2d2401b8b5d035a03c45ad83fd01a62d2c0748a0d00c21b5c7bd44e18dd600dc5ae81a101e22d6c24780d3039a00dc5ae80f116b6123c1fe85b701a618a42f540378b6e03c45ad8603006e2d542c98a0d148a16742d484e114ca1a52270c695006e2d542db80f10c06164c5068a450b3618dc2df8b0d0be62d6c05c817b09c22be45ac810b02de11543b245bf82ee00dc5aa80f116b6164c5068a23013a29aa01bc0370b7d041e0cf819d16a6041c56b44e18302138201bc0710c062c3467f8b570bea00da301c0b5017a02ec3cb8b4a89c31384551420984122be22f9c5930bea1bc45ab869d017a00dc3018b0c806f29ac50680370dae16ac32a8c0508aa034c05c89f3012a1af42f946f18d3a02f45af89f91a091a7634e8b5d01e22d6c24786eb961a03b60768b4a8daf16dc32dc59f0a210fe61fc865b0ca63e1a34ec69516ba16fc0788b5b07fa16dc0698caf0d3918a6314842a8d3b16dc288469594d617d60718b4a8be72a8c2708b588b6f16dc05e85f319ca2d522f9c0f116b60f342dfc593141916de0788a170b2703a45a545058b660674281c13f15ad03c60788b4a89c305dc0bd8af9020216fa20cc50516c10e8618a8b4880fb01f474c437f8aa2362216ac5490a8212ac28189df04f909fe0538e0702ca0f8472b86a50a1a151c2a48541049235bc16a89df04fd06560ca824116d10db664183330b250cc6198815082cb059421f8d6e868b12d425981f910f10c3e035849f00f6093437583a90dad0bd61ed8ce71ae10b5676d85b708cd0836155811b05aa127c5598e59041a17d401942d587421f92155ce5912f1078e24f84c1093e2acc72c832d0556364c0f1810105aa09f4263824d14a50b5672c84bf0fca0832155c37303b6074c2348dff097e092479689eb1ca9018e7178522801f018c4b782ab064a15e4007858285570aac40c878305a90b9e2c886f085ab003c4c982ab10320b541b281c7139d0b5646189110aa637cc31642cd865e22ba155c06312de003c74742a393ba13842864295829e2eaa148c16705ce35520a8c151022233dc63f4151814e0cb46c9819503860542147cc7f125631ea031c0631221099e21b84a280c7003c4c9833306ba09b431686130c4231fc67e8111048207e4031827d1d92112c4e84063801e264c1998911103204dc3698a4b1035003e031828f12de003c1948d49049e06cc17483bf063a10645f3830e801f0a3c4b78063068a003c4e8824f1235003e147896f068a244403187a3095a093c44480090a8e12642a485410956301c00785190a1a0a442a281630df2099c22242918a2620643c18a48801f126400789430ac60cbc488857f0d961a044ff8868851f0a4440c8063051e003c4a1849f0be6272415189ce8523018c147800f12860cf44d789cf084e1e8c4de840d05aa11bc4e4428f93a2144c14789c90aa2003c4a1810d139d0a3e4e88551001e250c4e78513051e0a4440c410d8ac60cf4086429188e60a8c35c81bd1391048628a812080c7018c40c89cf001e250c14889d112220ad4764855111861454239869d0d42305416681111b0626f44e48a1b135d0a461d288c300c620644e78473093e131c0fc86950aa62442090ce6103fe185c305826480c7230c14885151222154c4e7832b001e250c3d1856300c61ae44b78bc5146227247918479065e3a6c28c85e50fae0482031c06313790a464e7846f13920a3e21b8b790ff1003e157896f109a24440ec8869001e1c5c197828f1186091c0a98c6f03f211a2147c2b703fe39dc28a82f4801f0dfc17e836d05560a54148828f001e142a155c84d0ee6038c0038c8b04fa0aaa1bfc84d05fa0764195837f139e26bc27f842717522f6c4eb488b88ee11bc35f8df50cde070c75d484d922221344e88819055e25bc289878311123782426c819055e25bc4888783137a0e9440c84c700d607e44e48c7b02ae10c43088acb0cd2090453484608fa707fc5dc478388e6273a3c0c5530ca1169e06d8c48853f137414f8dce891311ec5c885888687169c04a42f194761f4a172c45508fd0b060ed80d0855f12241918d9504a60af45198343153e12246ca8253057a3d146278343020a1e042a1854105ca1bc417882c10fae0aba3c0c4890646365412982bd1466352a2c6c7810f050eae1d5884c85830d0c1918d9504a60af42448a3305fa003c52e8d3b0b1a0b042338cc50e2e0bc2244cd95068615a445182fd09121c5c00387728f03222c3c08e1b10f5228e25285691481222e433878111810a660e08298909b257c65684d28edf146461a46bb968231fa291c49f15660c94347824f1a9e038451c88af0f4232846bc87df1e9a148c5e183048cfb10c423e8c42850711ec00941ef893e07bc26341f784423114730401383ee266c28d8e9d0026228c536899c8027) (ReplayFast.packedGroup 6 0x2e4062873916c201c45a540c5800e2d5c062813f142d031604a8b59070e167c322800716b6037c01e8aa3076e02b47748a0c8173001c01f8a6b00562d5402a808901922d6c24780df034211d404a803d154600dc2f381cd02ee05e40548af9169609ac138810516320e2c713846681670a0400380c916b6123c06f81a1006e2d2c0388b61008e316c2f38c46808f00f455180f500562d5402380c880e30a04003803f14d600dc146828716a62d2413583670559011e4fe873916ad00ae003803f14d603245ad848f012a2d641fc8976800f00ac04a8b59000e2d541c2803d1546011c06484030342021c01b842d081e2d5c033811518da316c31e839b1bf604fc0b68316805700dc0158071141a02b44f78b56815b05b40644071800e00f45aa80c900e22d5c3718bde80e302b4140809516b2100c69a84c9148602e2015c0ad007a2a8c0038b55008e02545ac807115ae02cc506802b16ae37ec08b402b850200dc2078bdf078600ac6908b5f16a6136c1468b608167140c038c03d154634cc0388a0d02b603c2038cbff0b4202b401e8aa3000e2d54023803700e2031403b40078192068401e8aa301da001c56b80b31a66316c2f380d3050202b407d40d38192001c56b80b3007a2a8c07a809516b2100c0d0808718b2036c5a58d2f141902ce22480d2800f03b404a8b590192100c0d0808717ca283403080db01662be40db8b5f077a001c5ab8455070e05d408385a7105211dc32283bb099213fa083c08b006e0a04068841316c20a3414383a116a5001e1de8b5717ca02cc57c81c3000e02545ac8be5141a036c03080c90806068404385b30ca61af2003c105036e022c01e8037050203442098b61051a0a1c5a58b53169234946e3832b000e065a059ca0d01b600f4551806101da02545ac80c90806068404384590a0e17242e780b30bc60a0407dc1cb06b634945a540ed807a2a8c0c083ed14d503265ae80c901da03ec01f80f1142d03ee5ae80f9806e2faa078c04914d503b65ae803d154603b40788a0d0072036c03b859d0b5203e41f681ac81f300f45518b5d01e2283401c80db00ee166c2e78c55012a2d640648b570802019c043803f14d603e456b80f5033a04b42d881270376070457c8b530676056207ccb5d01da00fc53580550112004c0648b57012a2d642008387007a2a8c0788a0d0072036c03b859b0c820ee42b28067010e00dc4e981bf024e066c083819f15f22d4c0828d650f2a0bbc5b0838f099600cc0ef858501f203ec34d8434824f022404a8b5908020e1c32083b900ce021c01b85b10502034420f80b881e303c4076403f807a2a8c0c0803e822b035c06d897714d503b601b8beb012a2d640648b5708020e1c5aa80ed0b3a04541dc80670386021c5ad8a4501be283428284c9050214746c28b60822b02545ac80c916ae0e1c200864301db194c04a8b5905ca0f5a06cc65305ca1d9206ac48708fd032620d8c03072600f467f8444812b2fcc0648a6b012a2c3401e8aa3030200fc06c8b55008e04bc5068dfb02890326162803d1546025458680ed15f205e40cd80f7010603540be83e916b603645aa808f006e274c08a828101a207040648b52822b0f1c1fd838300ce037c02385b118da313462485bd0c7219142488115073a04d40fe8a5881db05f430080d587d22d6c06c8b55078e0fec04a8b0d01be2d7409381a1091e073421581770cba03b432280d5141905f61f48b5b01b22d541e383fb012a2c3406f803d1546105c1ec8b5d024e068424781cd085605dc0bc865915f2291c58c8ad6824f0b1406c8b550bce167c64b8a0d0c8a2d7406ac16d0a7d025606a8a6b07d20252064c28d08320a2204acb5b058a02541fd812701b22d540a58a0d192e166c62a859f01ba018401b89fd16ba287c0648af90502020c0d18c6c824f00f455180f50129035606c814b01aa2fcc6fd40d5807a036455180d515f205f40a58a0d16aa011c0a240d5810200f4551813b15ae03d40938b5d03560a2c37382811eea2d5c51e844918b203540a58a0c851704ec56b812716ba00f455180f501b22d545ad828b058b2fcc5ab428b878e0fec0d4c9fd089217343258d0881b300f455183eb14d62fcc5ab83e716b600fc06c818102fa2c3457c814b141a285c4ed859b02762b5c523812716b9048e00d82c51af202a208bccd500ed00fe5a58123022e00fc12b81a9142e0e246628c028353048c1898a0c824703c408b403f941a00f4551803f01ea2b5c07b8af9022e02443568a1707120f046018d65027615a4662812303520cb40cb403f96b6036401e8aa3007e394208bcb5b007a2a8c01f8b551446299450685ab0b82045c01e8aa301ea140a008ca650b56170406c8da900220a2a189c03d154600fc0a24209871211042d7854c82b700f455180f5030200fc2e18d32825f0f4c1f383e904122d5453585ab0b5a16a404080d718b617a40978af91eea0c4a097c03d1546108407b842302b639f4097850286270c4c0dd846517c10c5e6998ad686272d5c033803d154600dc5ae8a3d034205b42d98ef705022b5c0db89ea841300f455183e9035b27cc535417b81ea27f20b6c4490a05051628880d51a3903b606f865d0b3e14443bc8a6b1666315c5a5403d81da2d6c2218b5502da0514506803d192e167431d8e4307362d5c1c28bf316b1))) (q (ReplayFast.packedGroup 6 0x27d40b7406f80de004c2b089ad0ada1a9c5e289a51cd23a8428c83cf135501be4d089ad0aae15b43538bc50d5219ac0098e750862146c4d584a5018e269202fc0231216017c01d8907119a034c39685710d5218840318007004600ec4838a811199017e485802301a634ec02f8909094a03b464189070d52144c06f80db0f9d017e01180d30992156402f806f120d008e08b890911ca034c3968115119a158c0938907093a3b1c011862d0a321884031850b12a6001a093c117121212942898115119a239406981270482093c0038a6302aa189c36980690b8d049e64285190849045608a890b0446239208bc8e51216320c35386b3178a18d408b88cd169e14640938c99000d049e069864d0132241a08bc8e508660456069832f0f861fc2069c0d31215041e1d28d1a81f715b435486af0c0e165407ccbb90252163a069c0d31212156443a851b14d903c6069803b055e017a069c0f1120e034c466803b0aba0bdc47240d381e221d4483851701a60032078c8750a2a0e942ab80f10ad2131c0fc883119360d5410c875c81e323341d2855710ea145426381f90ae20d5435485190c0e3acc22340ed800e03b464186a7178a1aa4335849d0e5a15cc1068ab3061e1f3c47f815701e2179428c8069012503c624e899f085e01a422e40ed99061aa424e854f0e5a08343e7870b11fe28a41ee82b90e9501be2b686a7178a24240378b0081bf153c3858a9711fd01be24f81e30dfa01a202fc90919061aa435785950a26017c1cc854f00de1f3c385822b11fd01be660805f073228ac256806e81b7144c0698c830d4e2f14195872d012a129406d88ff03a223e473a85190bca1a943a540db81b6242a06ec3e1079e249c76d40db90220372069c90b095a034c06d80dd953a242206dc907121601bc66040d9886e360c703822b031a35ba069c90b012a034c48480691549034e47f872d094a320c6ba86a71bce2f140f68a7b11f239d428c850b0006282c14e405f8a26017c48540cd8aa6145435f40c5818a145c10282650aa603341678181030e3aaa066c6190c2615d43168184818b081428b85530c12183c3058c150c620b3c1b281830ae901ce57f8d82800f033400381f91329001e06280cd0d1a001c06687550d6d001e46d896912a2210400380c512ce15642b686a90c26224473b853d0a760b3c35386630d5e1a142fd82d10ea608ec11f821f00e625641da8c25099e114c20581ab1ea503164b48c830d52184c46d896919061aa43038969019a127464381f9000e15a42a787550d56031416482cf056604443a787eb05d625e444840c592d2033424e8c8703f20e9410688910a2a1ee44f0400792d2033448b855d0ada1aa43098007018a259a003c8db000e2102066c96912ca236c2ab88410a263b0c6b940c5893a031464340c992ea321a003c969000e00ec0648964800f25a448b822109920bfc4f38007040608cc4b240c992d2245c26489750d1903160fc8c5111b502e61028de08167146424440ad91a215cc73d40ab986239aa04ac2af0075022677c84c280f3225419988a080ef003c42d83b510a901d626083a51cb20df2038c241088d011e21b8165152e2de42c8403f8ab6280c5d7842107a6303a01ec547097a111201cc32d014e065413e40378ab21984268402b8aa60782011c3351cf10036108876d006e008c006802b06f6096201bc00d0046144c2ad877d10fa109c037402b905a08044384023801a08441548c830d6618d4011863304460d9401b84f916f60bfc0a38141029e0b4455a8ae3143a1a2c06d85c518b62ffc2ff85e70b4200ac03a851515d621dc6e981fb050a2db201bc2a9006e14045bd40378992003464186b30c6a008c31983650d5e165415482ff05a214040a38141029e2ad45718a1d0d16036c2e285cb18b62ffc2d48c3f0bce1684114877916a200ac4f98a79006e14bc5c6851907d234da01bc079079613a45c4402b9aea27840c184910471008e108876c801b08442c6876c801702240468dd5001a1c4a003c00716b6002c01b842c800f02545ac802316aa001c5068c9707f2166c2ce863701b21d9423c8b5c8017008c5aa8007141a002c04a8b59081e106c5ad8b5d079a325c1fc80130b3611dc526402380162d7c61984df09aa0822003c00702962c32005c007161a04ec0038b0d02962b5c5ab809516b200f45518a0d0072008c015800b0db900ae01e8aa315ae03d404a8b5916ae0e1c2008a1701f22d744fe89e90b89008e0118a0d15ae2d5c0038b0d08922d740158cef142d00ae01e8aa3007202545ac8b57070e10040158b5b01ba06bc03b402b96ae001c586809516b22f8c22a83ed0d7a29ac32d8654804700f45518a0d15ae03d404a8b5916ae10040038b0d16aa37ec0d48b5d036a008c6948b5a804702540a1400b8c8e192c5ff85a501563bda003c007007e29ac005806112ed002e064800716b6123c06f809516b2100c0d08087007a2a8c0388023001631b42d98c490bc6316c2ff817702f2060c0e78af900562d5c0628a1715ae02b4719402b800e00fc535802b16aa00dc02a80a916b60254064847513a60e240598ad7008e2d846728527019a2d2c5ee817107a209cc16640b3806e001c01f8a6b00562d5402a80a904ae02240828b191a6200cc2ea8301062a077c64e8b4880e300ac5aa80b315ae) (q (ReplayFast.packedGroup 6 0x53e2b68557002d05263978a070ead03760a480dd0d52053c00b803b0c4206143a081a1033a1d5a0c5c57f154e062a0d0c083010a0c320cec6a90cd6020c04387930d1e117c3c4418b8a3232142ee4185829e01fc35b8994829f005c01d814f0e1e1c0c24f8c870d52184c0fc8c510e01053e28a86a90c0e360206ec6a90c0e05240408085029e144c13086a90292053c310818b030a0abc35480170cd6188403f8083010e0374503874d08c6011c3a840dd8d52053c28986a7178a1abc2ca866b0106021c392805f08c63a8439480dd0bb906160a486a9029e144c31082af033a1b7c0c28656833b005c5038b670de5062e00b80950e0a281c380414f8d5206743038081010a062c0a7819f822a1c020a7c6a90d4e2f14335801700fe020c043805f08be053c394418b8d5206741578621140e181c379819f0e0a14540ff818a833f067c28d85dd0ad21884503866b00fe020c043820d113e001c22f8750833f18845038017035a024a0cec6210e5e281c157875683170204042825e82931c6c0a487070a2a0204042819d0d52181c0d782628293052400b819d0d4e2f140cf87c3065e30d4553818a833f067435486210355067600b856d0ab61d820a4c71b0e6e005c0408085033e1c1c0ce85150ece127c0a48609167a098a0cfc737002e01fc0cf87670292188c1ab81aa833f026400b419d810202140d140cd8aa22a2200bc0170ed603343778081010a067438881150c1a177c0cf419d833a005c3b5868f0eb6068431082b0833b033437780170ed61e340ce819f83121e620cec0cd0dde11c404180870bb219a40cf418b8fc61772066c7990e66062c3c681a90ce2189c0668a070eb503363cc818b0f1a03343888177046e06743a28081010a0af423c824f0f860a8c0538a6e8353020c64f87848317005c066871103160a443ad418b802e1dac39980cd0e22281c0c58621022218b44fd40cd8e661e640d480cd0f1906a604180850e6628c43ad8acb03fe1bfa0cec7330f32067438881a90eb6005c3b5829103661e320d4c01706621daa0cec081010a06740d4861683670cd4041808708be320479140cd88de020c04380cd0cde117a0d7c1ff0de906b6003847b0e99038e03f80d10106021427d80e315f506ae3a38a070e3506a63058114833f067c23041a3891a357430441a1940e1cca0cfc4310f09005e00b87990e661e34041808708be11e433686710cde305431386d1140e1d6c15787450ac63c8c2be832f0a3206cc388819d9cc21bfa0c5cd7b140d05a61f082671ad635bc0b487ba802f005c3778a3103161e7439980170dde0cac04080850eb6281c312860b091a1c4403f843701b2059413f82d50d2d062e00b86ef041a005c37787330e221bfc0418081010a07fc09087451a8a2b2c3ad40178e661e6423980830102154c0cf8711034215d42f0860f0316067400b41a18a2a1c420cfc79908e6020c042868f01b21d6c1d28d4d0a261e720cec081010a12341d2879c832b093c1748a870d8a14320c3c47b0aae16e2078c18719061aa4340851701e210dc04a80d914ae2a4a078c37b01e2320c3548517110903c62ab85171ae606540c3803b06f6095c07882af19061a9c5e286af0b2a145c23786e103da122c481856914f610bc74488f70126199c28c83ad0e4d06566ee8046830f061c0ca837b14ee008c38e846f008e238a0cac5570ada1acc31a86af0b2a145c6b9837b1d6e017a0c3c195030e145c1bd87c700be09543e2419b873203620cac557030e145c747837b19061abc35985950c6a1f1c02f8eb71ae5033e06781f4831b12b400641878a2e0dec0c38201030a2dbc416418786f6145c299818588e6017a0b8c17100bd060e0538a4f1ca90606164805e82fb212c3d881c710c905d628a802a82e726ec37689c682e331fc003415982ea05c40ad800f094a04bc0ad847308f6158423f817d0cee1b2c2c085c702e61544289836902b2268a0b9c32f02ee0c044e38ac51282055c2b482fd160e05cc2e9810882fb056c239866b0cae28dc4e3417582e211cc3ec80ad00dd05c60b8833d02b611cc23d8175084e02b424484930a3219dc3358a370c26003c18088d51ae2241449c8bf318fe15a4393817982220aaa0bac15b08f615840ba86cb0afa146424f88d50a1609044d18157146e19c43138d4711e905d6309828f02b623d20b8c15b08e611ec2b08c7d0d96184c310840d1b1a109c47a816d9e7a05e463f415b88e611ec4a44159884e124a0aac6c70e45053e106830e829315746a14145982a1aac70482c882870e6460a8b6482770f8406a8d6a826b0cf474b412f886e1a5a056c4270ac211ec056412d8aba29b203ec22500f904a61938148824f129c1bb40038a42000a08bca3f09fd045628a826081db144c031806e80e703b442a882b00e61bdc10689790222148c59d883c80e72074415851510aa0dec03788511aea11bc1d2884f098e07e403940ed80de12b451a882b10aa0dec40e885119061aa431086130aae144c07682af107a377c63f81f91476044401c87a881db214442a85570b062f6c51d87a881bf31ec2e881f90932321a06dc515041a22aa057c06f015e01bc06d892d09fe320c24e86a90d56184c59e873b0aa60b3c08883a512f201cc440892505d5036e41b820d110207fc496855701f502be39d80ae818f) (ReplayFast.packedGroup 6 0x305468c8025134501464d4877b11563b94054861708de182c4d184370fa605945bc824100a20b9a079c02b00e503b65c1807281d324ac62840db8a26036c03740e78ef603b2043c49f0d1a13fc043408d811a023c28740e385860e4206eccfd000d036619581db1c06304a06bc01113a9031e02284fe815f02bc46440bd9c963982055c2b50aba279c0fc8587089502a628a81ff1bc1021e0448ca680e307e42b982cf05c20f4c28a887308c21ecc0ab886a809314546ba4045810e010c24e80708087012424e8569057a15340218a5f01522892021c049093a15a415e854d190e0e9407584c1010e376c15781f90e9e320c35486130086285474782c9059e14dc08887af029a0504022879100a63c2c21085fd03ca02ac45388270f7d02ae6748c0a808b3734116851902c1010e02180448153082c125407180e2321a024c0491cb21274643820b03f2021c64186a90c26289424e8569074602a42a64049810e320c3548613093a321c0fc8c7b0ad223a41d284c10152226c055888f009220fa055cc830d52184c0fc8c7b00e2320c3538125111902a62a582b31bee1112043c49d190e39640438ab3057209bc3a5408780be1274643856919061aa42a788e9007e1454328846f004223ba01fc871007e23a4439407183f20514304869301f1012648981450a321824024400180023132022c49d0ad201142618e2d015613b2022c49d190e01c415782a9057a32ec25f8117027e2812021c569055e0af42718501055201c4021850109ae321a021cddb15de010c0228a0480e3021c47a88ab0a2a15a41578073055207fc59b853912f602a428c807103fe14545dc825d0c120cbc2fc8a0104323b9a054c0f316fa0cbc14f8a00810f0abc15e808700de367405e886f015214543e48d7508e21b3c47740bd810e01bc15780730a720abc64186a90d5e1acc30385fb0c6a02f4197835d186a225c28c80498092111a05ec49d057a15a450081090432137411d8ee703f21c2426383a9064102a61938f4311be21bc64185570a2a1acc73986350a320d941ae844701f6070c197825303f2040c1d54087855e0632042c3a70f21020e642800e80bb1f8c007404f9c7a28da026c47908fa24ba025c45b10c1012612087d2806b145400fc1c700b9004600880e916f50046000804914fe2fa40258abb00222eac00f8ba3080e02142d585e7027e052c5768675163e013407a844901ae28b40e58c5916f6095c1ad8281054d007e5f4804b1576013c00f8049029601340418c02802301240278be90036012c01a801102963c140c78e1d03762f2423283f2806b2aec0a5804c80232fa400f8011006a300c5d1403597d2013c5ce80350036012453f838302962c7c06b8087161206ec0b78a1308aa2e9c200834307ad021e0248a7f17d2012c55d814b163e03dc4f14011883610445d180111751021662d813f02f62bb2008c04f173a2fa40258abb009229fc1e3801081070fdc5ce8a7f082a103c5d38ba9070a11345324081927221840fb88b880ff017c76b818080cb104453e402587c2059421b8025145e1a5a030c111007101767238e4880a3129403d401780ca018411e4001802e0004354814e800300040a780168003014402e80010d4e2f1412780dd002e1c942ad818b065e0cd43e1871480bb000431080dd01060214184871880a300043038081010a067a000c6210c0e02040428a070002014408a870480a30004310805d03f201444ca814880a3000402e8621140e014202ec621140e005c33586130d02020c04382cf0592044429d853d0a6e0aac0a484b717a60e642b980d908c21d42028c2030de50006063800100a20e9410840518c2600040fc82cf02220b2429e80c70c0e02040428d8300a2017412d870c80bb19ac3038083010e020404284610ae611c413186da80a3387406e835b0b0500de6818025194d00c61ed80e70a110006063861300020e9c2638b65006e0f840188327023a052c02e40318cd6181c04180870102021401840378c260e9c5b2866b0c0e020c0438081010a00941f980511b0600c601b848d0e1a00c436d40378106021c3c486e9006311c4230400180fe184c0d08001006200bc21c85e507be12a41cf839707fe139c4a2400180fe184c0d080c70c0e176c3408081010a041429d803704a602a422586e5073202f400082c7096e061205ec07f006e094c372844b0f22020c04380bd07d62a541638af6815300dc03f82530b2d00de15a853b00fe062407180a909f604042c88033190e00dc0d140e380fe020c043808515fa143c0808590815301fc1ed83eb098e068c01b8033023604040548c3b0176038a0d1c1a9002d062615a853b002e01fc225818903460fac3728037035302643a041a3810e021459a82c715550626040808514ce0b1c0004037802e01fc01682a509560afc19082190bba146401b4105818e0374309835b05960444225800c817b01fc129803307d6068c1288311062a058c082836f03120c1405e854113e102f605e85250a11068e04180871606058c1e88b768313037400b80990dd206243c941a18a960acc165811101fe04ac3d040c781ba1acc31a861300fe093c1df8997064a1a3c06e819d049e07e416782c902220acc6bc8d4903720cbc1af81c31b26031a0cec1ef03f205e41674185822a1c3a06ec01701ba)))) (q (q (ReplayFast.packedGroup 6 0x16c129858f0a32146c2f2800f00063b14002406f864e074c5a240058f1e00541fa8c2b000a1cf419783471272262467c890480b7163c014c5190a36020a00ec015064e1a44289806f003a006c2fb87fd0146085c02d84210052057c1f9852913d6146428d8251010501be00a83270d2212b43c7806f1172084c1df87a1063e058c507851905f501be289878f002a093c1df87a10a5635e428c85f08093241407b8860806b387400a402f84ee0c94127813306a6363c6714015805e00d40408015128e1fcc0ac897c806b00bc00a80350f9a23640ac88f6806b005401780350fd2282440140358092071c2a9803500de03d44b1406f86662a2c795806f06c605e445c406f9906271a024c1c708e6154c289806f0c0a20fa017c05f01020054003898310122a2c64189c2802b024c01780810092232c48e84e5126a24e43ba80150c5a2a1449b86130a2a06744414049812602f404080db009202ac02f40498ae21acc31a808100921dd447140498102012205ec0c50102024c4c489051386071c3ba80bd0c5a22e430980f7033a271a062c093005e020406288e31312012448e40c59072218442e8335038e0d8a049c02f01021f343ee880d009302ac06d402f809220340408049057a024c06287630fea22643e1832f06960d346bc806315322f0c4c2801b005e195c18286cb154e261a062c04913860314024809301ba22e452f806281bb11cc06e88b70c0a208206eca5f064a071c23982bd01021f0c6bc824f065e0d2c1a683611802162c5e180cd003600bc18289c4818b01240498081057a1cac02f887311c6379c031824f12020d840664093920a02042a98989006a270a024cc830d561aa4040854f0b06012404980dd01da037c3fa87af018a23c206fc65705d622da06ec0811d9d024e3e6880b06f635443de40498102160c6a88049116a1ef40ad88ac8093320c35986350d5e165404080930fe6202475b80488127024c64186a90a9e14547234093895a320c35785950a2a364407e40818102039c64186a90d4e155c30980e90126037445a837b137e0e945b280df055e001a07dcc67111d0376074805e8127024c074808101ce320c35785950d52184c02f80dd0af603ec0b881110556388c4df40fb855e020206ecc830d4e2f1435486210ee22a9c28c89c1190a0abc12080dc8127020407380930a3203a464186a9154a03ec32b80fd938201144df40fb81020abc07480e719061aa4310861300be2024003817113820adc0bf830b190903de10184a081db21cc078890081d3020415780ed01ce03dc59d8ddf022207e4074857308e6112c4058b670f5903a607380ed01ee377c0fc8b3b0222320c3548657089603a440540f781ce1fa407ac15b12ad03ce022868c81db039c07987cc81cf270c0738963101a05644d940e781ce34ec04040e7917214544828481010238343508c1510c23b941578962810312040738905127202044e3851301da22e47068d5d0d4103b607389b31272158c04089c70a26203424089c31c1a3bcc3bb81591d36003c3f189628103039c482893901da22e443080811cc2048400786170122127430585950fa609047858421087614ba076c0e7127205e42b180e7120a24e415a878f00c6258c19e80ed0482111c28c8b39059503b619e86bb1209039e07680e70aae0aac1d2811101ea24a45cb40ed81ce03b405580f58f9a017c079c15b11ed03b62ab87dd126a220c28a8a3a81cf005407340e982b626c2073c80b1362056c4df40db85a20054181897f0fee1574473898b08e62c7437d86a90d6219ac33d81550026261421b80c99ad611d430e407b895600b412982c301c601ec5f640b98aae02e40648325110e14546b940c98192221c1278d79063a1524197876f1a9d032602480b995b222a2050c4a500061794360850a81370a5c642407384923bec13d406f8666314a00fc51b0cae0bca00cc09b01421f0c15e873d1af21ad40b185908027004c00f806f19061aa432b80730e42017c00c846f008e23ba054c615038602a2039cec300e502be08f81d681530ccc0b5401f8026007c64186af0b2a1aa4303899500a307e407c401f803e004c24f804309fe130200fc013095a02bc2b8801f0d4e2f1435486210026127c064886f00a2235c3b4813480a33964031401f893e04b42b885190d52111c3038241167a2ee2009c8f50026007c40080511d1e255202ec4ff00e9014600f8801002625ec199815101da22aa00fc1a7003e004c4bd81370da63b5400780cd00de127459e826c803f25544d48051002625ec2a9801e80a3039c28a88aa8027004c455851511ea01744aa8051015202e403740a9893e014402e8955002622ac28a88f51506321a028c051100211c44d186cf00a2200423889a3086e23d402e8955056e004c455806f01fa0b8c0078569094a04f202ec0511002069c00988ab0a2a23d43c5860b00ba03cc496405d802622ac47a8d9504821f4c039401393520144400847311ea154c00982830ac205644aa80e70eee017474d405180a22554157892d015201bc4d480db11ea1dec51889a301d222ac12780a71bfe0d9c1a740e98aa6319460a8d18815301444aa89a901b623d42a982af125a0ad451889a308de34645fa8c1501d1014603988f500a203d40548c7a81eb080c106806e815326a406d88f50aa6) (q (ReplayFast.packedGroup 6 0x2734530847b0d423a6c28c890f0e7e1332015c069102e11c402c88c10092264415789410056243a034c04913220abc4a08059118200944878a511c5200aa02cc90f16e226ec0248991055e250415a868f000a093c2b089cd1c52013428c850d07a6353c24c867c809b10c42c48daf0d96054c3358a91150d01261ad800d009a205c02c8049000901861ad800c809b01344dd856100b2269c71c8580809b27341ad879f065e2b1419a832712820af42788749063200147148153137636bc64f85190ce218d41b281c304a6179408e84d2805700ac433404986b611540bb804912da093c0148061009a39e202cc05906b61a3c0064061865e0cd43e1894080b712643a7405986b625b4562805906b62b141ae40598c5a18ac3108bc51daa003c2528437037a25042b4874f056626ec183856102a635dc2c0404d8ac226ea024c0050602205c2388172807f01244bf8981190600fc35440499302011e01a8043818e041a01fc8e101ee211201bc5130e1500d601b804303f201041d28107097601ac02484ff1432155c2b686a90d56184c01a803f008e0e9403580051cb21adc0fc854f02221a2403d83231a320b3c011403f806a01040838e590aae15b4354861300861adc57784ff097600dc0fc804d0222384c34482cf064201ec26c83230a2a00fc011404d808607e401b8041074a041c03585570ada1aa43098a1909fe012425d80479afe150c02681f0806b010c0fc803700820e940838e5900d600142ab856d0d521a9c5e286af0b2a19ac30984ff0006286435b80470a2a0164088803510a601fa02cc00503f20b3c038843110e1011e303854f0e1603e402340518906103c73f404d800a01a4628804c806f01041d2820d0086004c02e803701d6014417f83710ee60fa41a040518082010c1d28e5906fa00c403a820d002600dc50a841d085a0fa405d80af06560aa450280128093285451040478f6a23143db4043932a010604c8039807201044bf8039008224842ae8013131615b435380db0b76001451881bd1295010601c800d0072010406d87e1119e010c46389188087036c49880db163a1aa4335819501720f4c0a9868f08c60012020c03900260cb464186a90d4e184c3108bc50cc60c0c46789310152246414880051dbe39d43f1893e807300e421b8041008603940b440398086010401c8013007619242ab88f1000a011c2b7861d1175010e0ec8f490085011e01d8931030e24ea021c03b008200e400982110a02011c002864908fe16d44118b468083004c02080391d720ca46f4803b0aae16d4002843700861d64064404380861a3c122833d0fd9010e64186a70d52184c6f281bd0222056c058895a8083004c01c83291bd200ec49d86fb190604443538bc50cc626d402180051cea3b7c28c8040808706f40588006808324ec4e581c9118a001a01cc05f0076004c39885b50072011c00240398076233c2ae87d1002623ec02f847b08a100d614e8444804301f404d4017883a004a00ac0190265001600b80050042005441c8303108d005600280350042005c01c891d0ae21aa43098017002a238c730820d113100e600280350042005464186a90d5e1acc30385950c6a326401c89151c5e220c07c81ff119500e61818004806b008401a8099000900d60108937000a15c43598937002e0bb44c24021802e00d4010800519061acc31a8039130a0d7419787c30666258201cc015041a00d60028c830d6618d43548613002e003401a889906ca0d74197803903f2010c3464039802a070c4398e59059231ec159888f064e0c64129811d0252083c1d54035800a005c0068c830d5e1654354860701f207e40794021802e12b4006801712e2005200bc0050042005c01a882106f620ba01ac0050042025441f800519061aa43108015105e00e459d81f900c1005e0028021095a140401a8557002a025400b81f917a20e6472a81830bfa036200bc09504ae144c64186af0b2a17ec2ab832b08d2029c1b8837314fe3844711877d002e2d0c02081990a3e1dfa01ac4ad012a03c407d80ec8043016400a8035009200140108051111e0abc441804b13cd014601a8015000a320c35486af0c0e1654028886c8043004c010800480b300d4024800500b2004c010c0d3004221ca02cc015006a00146ef804b83f221b2024c20d002900e6002882f1bbe20fa01ac03512c200e41578937116e217c00285570ada1aa43098e61120100e601a8961055e24dc48080050aae15b43548613002a31042a240359202217c0028035116e07fc6ef4035800a005400ecc831676377c354811103f2188401c4005803a258c01a8583002a00744b18005138e004c10688b90a2a0abc4e18939120a109c43082931cc1007600289c7003a127c26281f90026005410688b91386109c4828515052631ea00ec005074a271a002c0490d22144c00a800514561a4445c805b1172090448284eb10c100161cc800512c6012c48240058d221e3c00a8327003a001402c80910146029c1f588b900da0efc28787a10bae28ba036c3990482125c4824059800a01b401a80150f1e0fc402c8e0501020944068806f0b05020628980290a55016609988b9006a005402c825300520bea02cc583064e304c0ed816300b2065a036c3990a2610841f3852900da146469b800e800b00542898a2b1172) (ReplayFast.packedGroup 6 0x19a4580800f014634dc1e98bbb010102b628c851b079e003a055cd91001d018e044806300bd02a61068008807700ec02f40a588ba19c433786270da217ba031c06300de0834052404d80be02a4055803b815a144c00483a5009a00ea055c05f01560e941ac800508de1a6400940ab80be004c21380090ace003c25280ab025e0012055c013084e2dc411880808147146405140a5814a00ba054c47b01010136106802f009a01bc052c15901010136049824f0052013404040a38b120202049c0a30d9e024a051c093014610dc6ee868f1ade02c405b86d8814700240498573014602ac0548203033608d200dc32500f6023c05283eb0066006c0808122818f3bd400240258d961602004c009004900a60048028818b002453a40bd80123baa05dc00902f9002e004800a80f3002403c4077801201da007c009001d02e6004858c815f002444e40ad8012247a055c00910fd02a60048da4814700242f6409b8012294204cc009046d02560048e1481270024706408980121cd2043c00912650216004895c810700244db4081801223f203fc009129901f6004898c80eb0024409407380121f02038c00911d501be00488dc80db0024469406b80122192034c0091179015e00488a08093002449e404780122252022c0090ff5010e00487ee808300244214039801222ca01bc00910b500d6004887a805f00243ea402b801220d200ec009109500660048806802b3b4c0024011886e0012004c02b006a08340178c830d4e2f140158009006a004400a801d12d6001c750895a802b00bc008805f121a3a8447d4009806a0c9c017803700820abc7a18039049e005400c8d8f13ea1a7c0048d250bee28ba01cc03700820abc0064037806a0c9c017849f1c5e025c04384ff1236111c04482a1115d00d601784ff020e00d401b8c830d4e2f1401c8011005e26e400984fd128a010c02288a5136a187423a8d590c91011600883b502b6272a021c2fd174500e60178011102a2014750880e806f00440178039006e263c4bf8013015a262a01bcc83006e010c0228a8b000d0116008836d0fd9010e3538bc500222a34358867b00222a2c23981c71afa256a01cc03500561f0c1978c830d6618d4008802f06ba0c6c4c740378022011c3e8805f02b623ea015c02f002200ac02388771d4a2432015c0370022011c0218039002200bc01581ff117e13e415781ed05fa004c1e286d51161010e01780111bbe279c0218ea5110e0abc4494043927e0abc4b54037805e00dc006403d894a023405d80cb04a2186a017c03d005e010201ec003094a00f42a58569005e0044280813b08fe19245d582db028e03fc737403d8006129404685690a9a00bc009821d0e9e00f4280812708fe021414a88f2807b00bc0088648805f011401a402b8056004c008802f19061abc2ca885908f62764015402f805e320c3548613132a07e41678111059214f401583a5007a360c5388004805f00ac01783a5002616d401dc359000900be0088832805700ac021802e806f13fc083402f8022218a015c01100be218c055883a8047360c00240118046026464186a9007612b400881f909e62794088839913ea00bc015803b064a0af404a824f1b1e06e43618a98805712b401d80230022320c35481f913ca0e6401789f509e604444fb802a805f01bc70380a5042900ae0028c830d52008c00881f90c2631ec02b401b9e3e1b92008c03b002200bc256803b002201cc015809919061aa4340803701fe01a4133843700360c140358513009101a600880230056320c3538bc50d52184c2a7800500ae31ec10185130e161eac30f87a680af008c64186a90a9e144c07b870b0f4900de011802b19061aa4309854f022204642798c7f04ce080c3d28037000900ae01d8193002312b4280803b0046026464186af0b2a00ac009825705fa2d0c008820308ae09ac2898531077e05742108a7301ad00ae256850101320bf45bd40238132320c355803b095a01b402b851300e601a4011800500de01c401584a5087e1a5a039cdd704f101c6035803b00de0f842898c830d521a04034802b087e1e1c024406f849a06c202bc06d19061aa4340803b095a0cb405381930a2607e41a284b909320e640398e550d86349402b8ca880db01b475c803a80db017c64186af0b2a144c2ab881105e201b41e780130a32109c113406d8d56153c68c80048047153c011406b8a821bf2015c54f19061aa4355806b0d4e2f1435785950066029403680050e1600ac3e3406d87c2128c1f885470842312c72b406b87ba0014011cd19004501a664186a90d0200ec1278325057a363c5fb831f0d1e29541df8a991786006c18280090932168c4f6403b831a00ec17e80f100d22044412806b01e2063401d8811104a12b464186af0b2a388c28c8501069101ae0c6803b055e282c64186af0b2a0aec6424069895a08442808b4280b7119c00240599aa60012024c4371bba360c07f812b0732207c02d84b280571f1430f87ca804b27344878553005625b44dd8025000a01243418816809327344dd8025000a0164487855300922644195811f14a2222a02cc9cd137600ac4b680491322056475c8816804b26ec4e6802b12da00940ac8816805726ec02c802b08620394002405980b22942015c06916e201244c882af128226ec2b0802b000a))) (q (q (ReplayFast.packedGroup 6 0x3b3c0068003012a003c0088085004a020a008c093080a1584003809d1b19003e007800b1d9e003400a8003012a00242a88019008601d42188561056e090c36686cb095e12c44f2400f80163b3c00680150006024c00485510066314c009809d0fb60062001c00b00063b3c008800d019200ac0688395015601942bb4003802e003c000800b0056000c611894509fa2eb200bc02d0016160c2bc80990012144c00680930012154400d80130666005a009c09318a6004c04e401580aa0052019c0090aa2002c01f804506d201fa006c00b02720032016c02b00ee107c06740299a3219941ea40239db200a47884001801600544b88000803b31ec3088bc5056e0ccc547862f02a600dc2b0858108ea11f402c40138aea189c3508c1502da314a000c0010029003e0058071066601ba000c09300020074000800f00163b3c049800900aa0adc27b80230026004425280a50192155402d854c8047024c00580450a2604c2009c85718d60dfa000c00100160ccc01f804502b201f2000c00b1d9e01540498067001201fc0428043066e036c00983390a26033413486350c3207f410380a702260002007c00b1d9e024c0048055001e1814020401d80163b3c04280090aa200742898b92803b00ac04285610012154423a85130b31003e049800f0016015400486050039003e049800b1d9e015400780e7015d003e0058ecf0046003c0168d0b00660eb40058c23007a2eac04a802a807b049c00582d905ba0b7c0a384ef1e321f9c2a3810e8067002c02a8009172a05345928275017500b6005835105fe2e52011c00b1d9e024c06980850102157c00482b70936154428981f30d42050c5eb402188de031a00dc00b00fa1e0406b879a802f024c003809d01ae0ec200ac00d0017005c00580150042006c0408083010e03142a9810d0a2a144c05480388037008400a8095002e2d3400f802d0046006c024833d0b8e101436580750c4231dc53181530482091c6ff837917b500b602f806d011211bc7a54023802e008400a8095003e006c02480690b8e1b2c3098e6100d5008600a800b003e001c042801b81ae11bc2448e7d0a320f4c69b4015803e000e00180768017007c002800b1a1a129412786b501c2018c1df809f0f42006c2168dea8017002c2a08543000a008400a855300990086191801f01361b2419f807b041d00560028093002e008402f801500d1008600280930042035c7894021800a024c0168009010200e41028bfb00460e640888020805b002c2a08543003e0cfc083805d1ad213640464023801210240264021800a024c011809501ae0be2005c0050126005c00f8021005a39646eb85010015008604d85150042023c01c8069016613d2016c00501260c8c00b801f005a002405c850117f200f403d80a100060e641178051142100b600280930646005c00f849d067e017404b802d00661b240298f0b05ea01340108421053a154c62f4017803e3434056833f074a0144075808b05fa0e9400b801f067e15a402e809703aa34a4058809517422e6c06c8a26816300442148022815b140400f82fd000601dc04a82e5175501de00880c901aa00ae06480dc803f13fc083800f001200ac0498513003d00ae007802b00aa00140078009093601dc4ff80e506ea1a1c38f80bc80ef003c01b806b00ee0b4a015c009093602e404d802b096a292433f868701262f1430c800518f602f4580402d805a00440f540ab81963072053c1c506c9029606484a51a6e143c28c8241109102760528006804b055c0124027819235c424f850f0536131404e83f31b72001401340a5838e010a028cbf300a20fba00dc3df0035027606483ee811f035c034408981ae017a016c02d058607a40f381b90ebd0176577833e804b11bc23c80a50c7e14d40124029848200a2018c081026200fa00ac04902ea01aa002c0051a1a3a3c00a815f00ba0b5c04e8772800b022402680090062081400282e5012a08442808b46806300140448e8f00d2005406b81531d1600e2002c0ad00090056627832701c600540ec81910436023c0018d0d0ad6046c2c880330c9e0e34018408f9a1a15243d0839f0061005668680a70156306a002c015011e02d405f80c1018612140024015864e15e40538015016e0014068841f12e5029e1938251063e0c742a48cc6802b029c19380e30162086c26987a100660c7c00a8395053102c62c180ab83a60b02053c0ab01620342044c24f014e38746ff858306ce0222002c0ad000900ae01581a50069039e302800880b7016c068810b0e850396004820300aa02e206fc47b09290376008805a80270ebc00940db8766004a06cc3c90025035e213801281a70ed4009400588d60012068c46d000903261f08004816f0f8c00240b187ca0012056c167000902ae21e80048117396435b4021804208ca032c08b00c9028e1a08012811b023419040899e720d3a031cf450fbd015601d806316e2022405180b101561294056868f07c20f74296806f084230bc60683f100da01543ff40ab8076018c5b880890ca21a4405540b18076018c5b88089014602b41f08edb084214b2044c0930146022428c8063001200ec05383e11c0e3b6c1cc8421082614a43488681097207e433984688113024c19680a3011209fa051c05f000a018c5b8803b08de11e432886b90d96) (ReplayFast.packedGroup 3 0xd940e3805e800f0004305859504ca2efc04884211e15000e0008007000602140378561086211f42a98e9b01de2f62001c00b066600c43ed85530005001e00580010126001c01c804700f200d42b0847d10da160415b81f91cc5001e237800701260004001804b0039000e040847d06d5000600080090aa2002c001800d001e00fc03e80570a2e00a2007c061001b00340058ecf001e004400a80130666010a00ac3330109004e0058ecf0022003c0018095000210c41998561000e19e406f4011800602540068001001600fc022807d00fe10c42b0804f089d003e0058ecf00060034007803f008a101403f400f8016)) (q (ReplayFast.packedGroup 2 0x15c28a800b007e01f406b8f130042024a001c00300020e940134003800614540008003074a00ec01c8561098e07e40118047000a01cc034808f03b9000e001800b00020e940028093000e00d43c58595003e0cfc15480eb0a62108405140078006002400083a51252001a004c631000a024c3518553005e) (ReplayFast.packedGroup 0 0x800301162652001c00b000601c42a98001074a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23407 : (runProg 6 (evenMask 217) (s23407,get4 s23407 0) p23407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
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
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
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
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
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
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h24 h28 h30 h52 h56 h63 h64 h76 h84 h90 h102 h106 h107 h108 h110 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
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
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s23407 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5000 u100 100) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z877,Z6785,Z877,Z877⟩,(R u7 Z1990 7),Z3521⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5210 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,Z7011,Z1129,Z1129⟩,(R (R Z2449 u107 107) u112 112),Z3776⟩,⟨⟨(R u65 Z418 65),(R Z5391 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,(R Z7355 u28 28),Z1447,Z1447⟩,(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R Z4191 u90 90)⟩,⟨⟨Z663,(R (R Z5623 u107 107) u124 124),Z663,Z663⟩,⟨Z1659,(R Z7705 u24 24),Z1659,Z1659⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z5065 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z926,(R Z6840 u28 28),Z926,Z926⟩,Z2030,Z3591⟩,⟨⟨Z290,(R Z5245 u124 124),Z290,Z290⟩,⟨(R u71 Z1175 71),Z7090,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 Z2541 121),Z3840⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z5437,(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R Z1499 u125 125),Z7454,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u117 Z2863 117),(R (R Z4268 u90 90) u100 100)⟩,⟨⟨(R u7 Z714 7),(R Z5681 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u102 Z1744 102),(R Z7751 u28 28),(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z3355,(R Z4703 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5108 u84 84) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,Z6888,Z1023,Z1023⟩,(R u108 (R u106 Z2164 106) 108),Z3642⟩,⟨⟨(R u71 Z325 71),(R Z5301 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),Z7147,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2607 u118 118) u122 122),Z3877⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z5497 u124 124),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u63 Z1572 63),(R Z7526 u28 28),(R u63 Z1572 63),(R u63 Z1572 63)⟩,(R u121 Z2955 121),Z4347⟩,⟨⟨(R u71 Z751 71),(R Z5818 u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1815 u100 100) u107 107),Z3415,(R Z4935 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5170 u84 84) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z6935 u24 24),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,(R Z2320 u61 61),Z3696⟩,⟨⟨(R u71 Z361 71),(R (R Z5343 u90 90) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1375,(R Z7243 u24 24),Z1375,Z1375⟩,Z2648,Z4064⟩,⟨⟨Z629,Z5560,Z629,Z629⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),(R Z7596 u28 28),(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4435 u107 107)⟩,⟨⟨(R u1 Z814 1),Z6724,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u117 (R u102 Z1905 102) 117),Z3458,Z4960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5029 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z887,(R Z6796 u28 28),Z887,Z887⟩,(R u7 Z1996 7),Z3530⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5217,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),(R Z7029 u52 52),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2453 u107 107) u127 127),Z3784⟩,⟨⟨(R u65 Z428 65),(R (R Z5398 u90 90) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z7360 u28 28) u52 52),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z4208 u100 100)⟩,⟨⟨(R Z676 u30 30),(R Z5630 u124 124),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1689 65),(R (R Z7716 u24 24) u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z3319,Z4627⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5075 u84 84) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z941,(R (R Z6846 u28 28) u52 52),Z941,Z941⟩,(R u56 Z2049 56),Z3613⟩,⟨⟨Z294,(R Z5252 u100 100),Z294,Z294⟩,⟨(R (R Z1230 u84 84) u120 120),Z7104,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u121 (R u117 Z2550 117) 121),Z3859⟩,⟨⟨Z509,(R Z5448 u100 100),Z509,Z509⟩,⟨(R u126 Z1541 126),Z7469,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z4283 u90 90)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u102 Z1757 102),(R (R Z7761 u28 28) u52 52),(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z3373,(R (R Z4909 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5121 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u117 Z1053 117),Z6892,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2207,Z3649⟩,⟨⟨(R u71 Z329 71),(R (R Z5315 u90 90) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z7155,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2613,Z3881⟩,⟨⟨(R u76 Z589 76),(R Z5514 u112 112),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1585,(R Z7568 u28 28),Z1585,Z1585⟩,(R u121 Z2962 121),(R Z4374 u100 100)⟩,⟨⟨Z778,(R Z5830 u124 124),Z778,Z778⟩,Z1822,Z3427,(R (R Z4940 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5185 u84 84) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1104,Z6954,Z1104,Z1104⟩,(R (R Z2344 u110 110) u125 125),Z3733⟩,⟨⟨(R u71 Z366 71),(R Z5347 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1379,(R Z7252 u28 28),Z1379,Z1379⟩,Z2658,Z4099⟩,⟨⟨Z638,(R (R Z5570 u112 112) u124 124),Z638,Z638⟩,⟨Z1637,(R Z7625 u52 52),Z1637,Z1637⟩,(R u121 Z3059 121),Z4450⟩,⟨⟨(R u65 Z845 65),(R Z6738 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u102 Z1954 102),Z3472,Z4971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5037 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z6815,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u71 Z2012 71),Z3563⟩,⟨⟨Z247,(R Z5228 u112 112),Z247,Z247⟩,⟨(R u71 Z1161 71),Z7060,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2469,Z3827⟩,⟨⟨Z440,(R (R Z5410 u90 90) u124 124),Z440,Z440⟩,⟨Z1481,Z7420,Z1481,Z1481⟩,(R (R u117 Z2771 117) u125 125),(R Z4247 u124 124)⟩,⟨⟨(R Z701 u110 110),(R Z5641 u124 124),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1698 65),(R Z7734 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3328,(R Z4650 u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5081 u84 84) u90 90) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),(R Z6867 u52 52),(R Z966 u84 84),(R Z966 u84 84)⟩,(R u57 Z2095 57),Z3617⟩,⟨⟨(R u7 Z316 7),(R Z5279 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z7121 u24 24),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2567,Z3863⟩,⟨⟨(R Z518 u12 12),(R Z5475 u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1554,Z7482,Z1554,Z1554⟩,(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64),(R Z4292 u90 90)⟩,⟨⟨(R u71 Z736 71),(R Z5790 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1768,(R Z7810 u52 52),Z1768,Z1768⟩,Z3382,(R (R Z4919 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5131 u84 84) u100 100) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1064 117),Z6896,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R Z2212 u44 44),Z3661⟩,⟨⟨(R u71 Z333 71),(R Z5322 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1341,Z7166,Z1341,Z1341⟩,(R Z2635 u52 52),Z3885⟩,⟨⟨(R u76 Z593 76),(R (R Z5525 u100 100) u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1601 u127 127),(R (R Z7586 u24 24) u52 52),(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u62 (R u57 Z2970 57) 62),Z4391⟩,⟨⟨(R u76 Z785 76),(R Z5855 u124 124),(R u76 Z785 76),(R u76 Z785 76)⟩,(R (R Z1842 u44 44) u52 52),Z3443,(R Z4946 u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z5199 u90 90) u107 107),Z141,Z141⟩,⟨Z1114,(R (R Z6982 u24 24) u28 28),Z1114,Z1114⟩,(R u62 Z2358 62),Z3741⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5356 u90 90) u100 100) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1388,Z7275,Z1388,Z1388⟩,Z2663,(R Z4116 u124 124)⟩,⟨⟨Z649,(R (R Z5589 u100 100) u107 107),Z649,Z649⟩,⟨Z1643,Z7668,Z1643,Z1643⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4482 u100 100)⟩,⟨⟨(R u65 Z853 65),Z6745,(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R (R u102 Z1974 102) u110 110) u118 118),Z3500,(R Z4979 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5049 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R Z6832 u24 24),Z917,Z917⟩,(R u71 Z2019 71),Z3570⟩,⟨⟨(R Z272 u38 38),Z5239,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u71 Z1169 71),Z7075,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2507,Z3831⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z5425,(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R Z1495 u125 125),(R Z7439 u24 24),(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2825,(R Z4259 u90 90)⟩,⟨⟨Z705,(R (R Z5674 u100 100) u107 107),Z705,Z705⟩,⟨Z1712,(R Z7743 u28 28),Z1712,Z1712⟩,Z3341,(R (R Z4667 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5094 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z973,Z6884,Z973,Z973⟩,(R u121 (R u106 Z2117 106) 121),Z3632⟩,⟨⟨(R u71 Z320 71),(R Z5290 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1245 57),(R Z7132 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R Z2586 u52 52),Z3873⟩,⟨⟨(R u76 Z578 76),(R Z5486 u124 124),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u63 Z1563 63),(R Z7515 u24 24),(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R u57 Z2945 57),(R Z4322 u100 100)⟩,⟨⟨(R u71 Z745 71),(R Z5802 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1788,Z3388,Z4924⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5159 u84 84) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,(R Z6906 u24 24),Z1082,Z1082⟩,Z2310,Z3689⟩,⟨⟨(R u7 Z338 7),(R Z5332 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1368,Z7224,Z1368,Z1368⟩,Z2644,Z4054⟩,⟨⟨Z620,(R (R Z5552 u107 107) u112 112),Z620,Z620⟩,⟨(R Z1605 u127 127),(R Z7591 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u57 Z3020 57),Z4402⟩,⟨⟨(R u76 Z796 76),Z6716,(R u76 Z796 76),(R u76 Z796 76)⟩,(R u102 Z1899 102),Z3451,Z4953⟩⟩,⟨⟨⟨Z164,(R Z5203 u90 90),Z164,Z164⟩,⟨(R Z1125 u118 118),(R (R Z6990 u24 24) u52 52),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u63 Z2404 63),Z3760⟩,⟨⟨(R u1 Z395 1),(R (R (R Z5383 u90 90) u107 107) u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1392,(R Z7322 u28 28),Z1392,Z1392⟩,(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z4158 u84 84)⟩,⟨⟨Z653,(R Z5593 u100 100),Z653,Z653⟩,⟨Z1652,(R (R Z7692 u24 24) u28 28),Z1652,Z1652⟩,(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R (R Z4506 u100 100) u124 124)⟩,⟨⟨Z864,Z6757,Z864,Z864⟩,(R u7 Z1981 7),Z3510,Z4986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5021 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z879,Z6786,Z879,Z879⟩,(R u7 Z1992 7),Z3522⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z5214,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),Z7015,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R (R Z2450 u107 107) u112 112) u127 127),Z3778⟩,⟨⟨(R u65 Z422 65),(R Z5392 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1461,(R Z7356 u28 28),Z1461,Z1461⟩,(R u117 Z2758 117),Z4195⟩,⟨⟨Z665,(R Z5625 u112 112),Z665,Z665⟩,⟨(R u1 Z1663 1),(R Z7707 u24 24),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5066 u84 84) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,(R Z6841 u28 28),Z928,Z928⟩,Z2035,Z3593⟩,⟨⟨(R u102 Z291 102),(R (R Z5249 u100 100) u107 107),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1210,(R Z7097 u28 28),Z1210,Z1210⟩,(R u121 Z2542 121),Z3841⟩,⟨⟨(R u106 Z484 106),(R (R Z5445 u100 100) u107 107),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u126 Z1530 126),Z7456,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u117 Z2864 117),(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R u7 Z716 7),(R (R Z5685 u100 100) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u106 Z1746 106),(R (R Z7752 u28 28) u52 52),(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z3357,(R Z4704 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5113 u84 84) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1044,Z6889,Z1044,Z1044⟩,(R u108 (R u106 Z2177 106) 108),Z3644⟩,⟨⟨(R u71 Z326 71),(R Z5305 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1279 121),Z7151,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2608 u118 118) u122 122),Z3878⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5501 u124 124),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1580,(R (R Z7529 u28 28) u52 52),Z1580,Z1580⟩,(R u121 Z2956 121),Z4350⟩,⟨⟨Z758,(R (R Z5821 u112 112) u124 124),Z758,Z758⟩,(R (R Z1816 u100 100) u107 107),Z3422,(R Z4937 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5172 u84 84) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1101 u30 30),Z6938,(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R Z2321 u61 61),Z3716⟩,⟨⟨(R u71 Z363 71),(R Z5344 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1376,(R (R Z7246 u24 24) u52 52),Z1376,Z1376⟩,Z2649,Z4066⟩,⟨⟨Z631,(R Z5564 u124 124),Z631,Z631⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),Z7607,(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R (R Z1631 u24 24) u28 28) u64 64)⟩,(R u63 (R u57 Z3031 57) 63),Z4440⟩,⟨⟨(R u1 Z823 1),Z6726,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u117 Z1911 117),Z3469,Z4961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5030,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,(R Z6807 u24 24),Z897,Z897⟩,(R u7 Z1997 7),Z3531⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5222,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),Z7030,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2456,Z3789⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5401 u90 90) u112 112) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z7378,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),Z4222⟩,⟨⟨(R Z677 u30 30),(R Z5632 u112 112),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1692 65),(R Z7718 u24 24),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3321,Z4631⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z943,(R Z6861 u52 52),Z943,Z943⟩,(R Z2052 u38 38),Z3614⟩,⟨⟨(R u7 Z304 7),(R (R Z5256 u100 100) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z7112,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u121 (R u117 Z2551 117) 121),Z3860⟩,⟨⟨Z512,(R Z5449 u100 100),Z512,Z512⟩,⟨(R u126 Z1542 126),Z7471,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64),(R Z4284 u90 90)⟩,⟨⟨(R u7 Z723 7),(R Z5693 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u106 Z1758 106),(R (R Z7766 u28 28) u52 52),(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z3375,(R (R Z4912 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5125 u84 84) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1054,Z6893,Z1054,Z1054⟩,Z2208,Z3651⟩,⟨⟨(R u71 Z330 71),(R Z5319 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z7156 u52 52),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2625,Z3882⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z5515,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1590,(R (R Z7578 u24 24) u28 28),Z1590,Z1590⟩,(R u121 Z2963 121),(R Z4386 u107 107)⟩,⟨⟨(R Z779 u12 12),(R Z5838 u112 112),(R Z779 u12 12),(R Z779 u12 12)⟩,Z1825,Z3428,(R (R Z4943 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5194 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,(R Z6961 u28 28),Z1105,Z1105⟩,(R (R Z2345 u110 110) u125 125),Z3735⟩,⟨⟨(R u71 Z367 71),(R (R Z5350 u90 90) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1381,(R Z7254 u28 28),Z1381,Z1381⟩,Z2660,Z4103⟩,⟨⟨Z644,Z5572,Z644,Z644⟩,⟨Z1640,(R Z7636 u24 24),Z1640,Z1640⟩,(R (R (R Z3069 u107 107) u124 124) u127 127),(R Z4463 u124 124)⟩,⟨⟨(R u65 Z847 65),Z6740,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u102 Z1957 102),Z3475,(R Z4972 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5040 u112 112) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z913 u84 84),Z6822,(R Z913 u84 84),(R Z913 u84 84)⟩,(R u71 Z2013 71),Z3564⟩,⟨⟨Z268,Z5229,Z268,Z268⟩,⟨(R u71 Z1163 71),Z7061,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2475 u44 44) u64 64),Z3828⟩,⟨⟨Z446,(R Z5419 u100 100),Z446,Z446⟩,⟨Z1485,(R Z7435 u24 24),Z1485,Z1485⟩,(R u62 (R u56 Z2783 56) 62),(R Z4248 u124 124)⟩,⟨⟨(R Z702 u110 110),(R Z5645 u124 124),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1700 65),(R Z7736 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z3333,(R Z4651 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5082 u84 84) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z967 u84 84),(R Z6876 u52 52),(R Z967 u84 84),(R Z967 u84 84)⟩,(R u57 Z2097 57),Z3618⟩,⟨⟨(R u7 Z317 7),(R (R Z5283 u107 107) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,(R Z7123 u24 24),Z1235,Z1235⟩,(R Z2581 u52 52),Z3864⟩,⟨⟨Z519,(R (R Z5479 u107 107) u124 124),Z519,Z519⟩,⟨(R u63 Z1557 63),(R Z7491 u28 28),(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u57 Z2939 57),(R (R Z4307 u90 90) u124 124)⟩,⟨⟨(R u71 Z739 71),(R (R Z5794 u107 107) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1770,(R Z7815 u52 52),Z1770,Z1770⟩,Z3384,(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5132 u84 84) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u117 Z1067 117),Z6898,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R Z2213 u44 44),Z3663⟩,⟨⟨Z334,(R (R Z5325 u90 90) u124 124),Z334,Z334⟩,⟨Z1358,(R Z7191 u24 24),Z1358,Z1358⟩,Z2640,Z3886⟩,⟨⟨Z599,(R Z5526 u100 100),Z599,Z599⟩,⟨(R Z1602 u127 127),(R Z7588 u28 28),(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4395 u112 112)⟩,⟨⟨Z787,(R Z6409 u28 28),Z787,Z787⟩,Z1871,Z3445,(R Z4947 u90 90)⟩⟩,⟨⟨⟨Z160,(R Z5200 u90 90),Z160,Z160⟩,⟨Z1116,(R Z6983 u24 24),Z1116,Z1116⟩,(R u62 Z2364 62),Z3756⟩,⟨⟨Z387,(R (R Z5357 u90 90) u100 100),Z387,Z387⟩,⟨Z1389,Z7299,Z1389,Z1389⟩,Z2664,(R Z4135 u84 84)⟩,⟨⟨Z650,(R Z5590 u100 100),Z650,Z650⟩,⟨Z1646,(R (R Z7689 u24 24) u28 28),Z1646,Z1646⟩,(R u62 Z3191 62),(R (R Z4486 u100 100) u112 112)⟩,⟨⟨(R u65 Z854 65),(R Z6746 u52 52),(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R (R u102 Z1975 102) u110 110) u118 118),Z3501,Z4983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5060 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z919,(R Z6834 u24 24),Z919,Z919⟩,(R u71 Z2021 71),Z3572⟩,⟨⟨Z287,(R Z5240 u112 112),Z287,Z287⟩,⟨(R u71 Z1171 71),Z7077,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u57 Z2509 57),Z3833⟩,⟨⟨(R u106 Z473 106),(R Z5431 u100 100),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1496 u125 125),(R Z7446 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u63 (R u56 Z2830 56) 63),(R Z4263 u90 90)⟩,⟨⟨(R u7 Z707 7),(R (R Z5675 u100 100) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z7745 u28 28),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,Z3351,Z4675⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5095 u84 84) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),Z6885,(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,(R u121 (R u106 Z2119 106) 121),Z3633⟩,⟨⟨(R u71 Z321 71),(R Z5292 u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1248 57),(R (R Z7135 u28 28) u52 52),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2590,Z3874⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z5488 u112 112),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1564,(R Z7517 u24 24),Z1564,Z1564⟩,(R u57 Z2946 57),(R Z4324 u100 100)⟩,⟨⟨(R u71 Z746 71),(R (R Z5805 u107 107) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1791,Z3390,(R Z4925 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5163 u84 84) u107 107) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1097 u24 24) u30 30),Z6920,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,(R Z2316 u61 61),Z3690⟩,⟨⟨(R u7 Z339 7),(R (R Z5333 u90 90) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1369,(R Z7239 u24 24),Z1369,Z1369⟩,Z2645,Z4055⟩,⟨⟨Z621,(R Z5553 u107 107),Z621,Z621⟩,⟨Z1606,(R Z7592 u28 28),Z1606,Z1606⟩,(R u57 Z3021 57),(R Z4415 u124 124)⟩,⟨⟨Z798,(R Z6720 u24 24),Z798,Z798⟩,(R u117 (R u102 Z1900 102) 117),Z3452,(R Z4954 u100 100)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5206 u90 90) u124 124),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1126 u118 118),(R Z6994 u28 28),(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u63 Z2407 63),Z3762⟩,⟨⟨(R u1 Z396 1),(R (R Z5384 u90 90) u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1393,(R Z7332 u24 24),Z1393,Z1393⟩,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R Z4162 u84 84) u112 112)⟩,⟨⟨Z654,(R (R Z5596 u100 100) u124 124),Z654,Z654⟩,⟨Z1653,(R (R (R Z7695 u24 24) u28 28) u52 52),Z1653,Z1653⟩,(R u63 Z3231 63),(R (R Z4508 u100 100) u124 124)⟩,⟨⟨Z866,Z6764,Z866,Z866⟩,(R u7 Z1984 7),Z3512,(R Z4989 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5023 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,Z6788,Z882,Z882⟩,(R u7 Z1993 7),Z3524⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5215 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),Z7017,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2451 u112 112) u127 127),Z3780⟩,⟨⟨(R u65 Z424 65),(R (R Z5395 u90 90) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7357 u28 28),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u117 Z2761 117),Z4199⟩,⟨⟨Z667,Z5626,Z667,Z667⟩,⟨(R u1 Z1666 1),(R Z7712 u24 24),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z3317,(R (R Z4615 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5068 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z938,(R Z6843 u28 28),Z938,Z938⟩,(R u56 Z2036 56),Z3594⟩,⟨⟨(R u102 Z292 102),(R Z5250 u100 100),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1222,Z7100,Z1222,Z1222⟩,(R u121 (R u117 Z2544 117) 121),Z3854⟩,⟨⟨Z493,(R Z5446 u100 100),Z493,Z493⟩,⟨(R u126 Z1535 126),(R Z7459 u52 52),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R (R Z2876 u120 120) u127 127),(R (R Z4279 u90 90) u107 107)⟩,⟨⟨(R u7 Z719 7),(R (R Z5687 u100 100) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z7754 u28 28),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,Z3359,(R Z4907 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5118 u84 84) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1046 u53 53),(R Z6890 u24 24),(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3645⟩,⟨⟨(R u71 Z327 71),(R Z5313 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1280 121),Z7152,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2611 u118 118) u122 122),Z3879⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5509 u100 100),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1581,Z7547,Z1581,Z1581⟩,(R u121 Z2957 121),(R Z4363 u124 124)⟩,⟨⟨Z772,Z5823,Z772,Z772⟩,(R Z1817 u107 107),Z3424,(R Z4938 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5176 u84 84) u112 112) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1102 u24 24) u30 30),Z6939,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,Z2336,Z3719⟩,⟨⟨(R u71 Z364 71),(R (R Z5345 u90 90) u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1377,(R Z7247 u24 24),Z1377,Z1377⟩,Z2652,(R Z4074 u100 100)⟩,⟨⟨Z632,(R Z5566 u112 112),Z632,Z632⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z7613,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,(R u57 Z3032 57),(R Z4442 u112 112)⟩,⟨⟨(R u65 Z840 65),Z6732,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u117 Z1914 117),Z3470,Z4966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5034 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z909,(R Z6808 u28 28),Z909,Z909⟩,(R u71 Z2007 71),Z3533⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5226 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),(R Z7042 u24 24),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2458,Z3823⟩,⟨⟨(R u65 Z431 65),(R Z5403 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1473 u61 61),(R Z7413 u28 28),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z4223⟩,⟨⟨Z683,(R (R Z5636 u112 112) u124 124),Z683,Z683⟩,⟨(R u65 Z1694 65),(R (R Z7725 u24 24) u52 52),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3324,(R Z4643 u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,Z6864,Z958,Z958⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3615⟩,⟨⟨(R u7 Z305 7),(R Z5277 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1232 u120 120),(R Z7119 u24 24),(R Z1232 u120 120),(R Z1232 u120 120)⟩,Z2560,Z3861⟩,⟨⟨(R Z514 u12 12),(R (R Z5452 u100 100) u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u126 Z1546 126),Z7473,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R u56 (R Z2902 u24 24) 56) u64 64),(R (R Z4288 u90 90) u112 112)⟩,⟨⟨(R u7 Z725 7),(R (R Z5696 u100 100) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,(R Z7780 u52 52),Z1765,Z1765⟩,Z3376,(R Z4913 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u117 Z1056 117),Z6894,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2209,Z3653⟩,⟨⟨(R u71 Z331 71),(R (R Z5320 u90 90) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1312 u28 28),Z7157,(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2632,Z3883⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z5519 u124 124),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1591,(R Z7581 u24 24),Z1591,Z1591⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4387 u107 107)⟩,⟨⟨(R Z780 u12 12),(R (R Z5841 u112 112) u124 124),(R Z780 u12 12),(R Z780 u12 12)⟩,Z1831,Z3430,(R Z4944 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5195 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1107,Z6966,Z1107,Z1107⟩,(R (R Z2346 u110 110) u125 125),Z3737⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1385,(R (R Z7255 u28 28) u52 52),Z1385,Z1385⟩,Z2661,(R Z4114 u124 124)⟩,⟨⟨Z646,(R Z5575 u124 124),Z646,Z646⟩,⟨Z1641,(R (R Z7641 u24 24) u52 52),Z1641,Z1641⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R u65 Z849 65),Z6741,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u102 Z1963 102),Z3495,Z4973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5042,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z6829 u24 24) u28 28),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u71 Z2016 71),Z3566⟩,⟨⟨(R Z269 u38 38),(R Z5233 u124 124),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u71 Z1165 71),Z7062,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2477 u44 44) u64 64),Z3829⟩,⟨⟨(R Z461 u12 12),Z5423,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1487,(R Z7436 u24 24),Z1487,Z1487⟩,(R u62 (R u56 Z2787 56) 62),(R Z4255 u90 90)⟩,⟨⟨(R Z703 u110 110),(R (R Z5672 u100 100) u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1701 65),(R (R Z7739 u28 28) u52 52),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3335,(R Z4655 u112 112)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5086 u84 84) u90 90) u124 124),Z35,Z35⟩,⟨(R Z968 u84 84),(R Z6881 u52 52),(R Z968 u84 84),(R Z968 u84 84)⟩,(R u57 Z2099 57),Z3619⟩,⟨⟨(R u71 Z318 71),(R Z5285 u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1239 57),(R (R Z7126 u24 24) u52 52),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2582 u52 52),Z3866⟩,⟨⟨Z531,(R Z5481 u112 112),Z531,Z531⟩,⟨(R u63 Z1560 63),Z7506,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u57 Z2940 57),(R (R Z4308 u90 90) u124 124)⟩,⟨⟨(R u71 Z740 71),(R (R Z5796 u107 107) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1773,(R Z7825 u52 52),Z1773,Z1773⟩,Z3385,Z4922⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5136 u84 84) u100 100) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1070,(R Z6899 u52 52),Z1070,Z1070⟩,Z2295,Z3665⟩,⟨⟨(R u7 Z335 7),(R Z5327 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1363 u28 28),(R Z7200 u52 52),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2642,(R Z3947 u112 112)⟩,⟨⟨Z602,(R (R Z5530 u100 100) u124 124),Z602,Z602⟩,⟨(R Z1603 u127 127),(R Z7589 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z3018,(R Z4396 u112 112)⟩,⟨⟨(R u76 Z790 76),Z6713,(R u76 Z790 76),(R u76 Z790 76)⟩,(R (R Z1894 u38 38) u53 53),Z3446,(R (R Z4950 u90 90) u124 124)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5201 u90 90) u112 112),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1119,(R Z6984 u24 24),Z1119,Z1119⟩,Z2401,Z3758⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5361 u90 90) u100 100) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1390,Z7300,Z1390,Z1390⟩,Z2665,(R Z4139 u84 84)⟩,⟨⟨Z651,(R (R Z5591 u100 100) u112 112),Z651,Z651⟩,⟨Z1649,(R (R Z7690 u24 24) u28 28),Z1649,Z1649⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z4494 u100 100)⟩,⟨⟨(R u65 Z856 65),(R Z6753 u24 24),(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R (R u102 Z1976 102) u110 110) u118 118),Z3503,(R Z4984 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5061 u84 84) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,(R (R Z6837 u24 24) u52 52),Z922,Z922⟩,(R u71 Z2022 71),Z3579⟩,⟨⟨(R u102 Z288 102),Z5241,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u71 Z1172 71),Z7081,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 Z2535 121),Z3835⟩,⟨⟨(R u76 Z477 76),Z5435,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1497 u125 125),(R Z7448 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u56 Z2832 56),(R Z4264 u90 90)⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5678 u100 100) u107 107) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1735 u38 38),(R (R Z7746 u28 28) u52 52),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z3352,(R Z4687 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5103 u84 84) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z995 u24 24) u28 28) u52 52),Z6886,(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z995 u24 24) u28 28) u52 52)⟩,(R u121 Z2126 121),Z3635⟩,⟨⟨(R u71 Z322 71),(R (R Z5296 u112 112) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1274 121),Z7138,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2596,Z3875⟩,⟨⟨(R u76 Z580 76),(R (R Z5492 u112 112) u124 124),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u63 Z1566 63),(R Z7519 u24 24),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u57 Z2947 57),(R Z4334 u107 107)⟩,⟨⟨(R u71 Z748 71),(R (R Z5809 u107 107) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1813 u100 100) u107 107),Z3412,Z4929⟩⟩,⟨⟨⟨Z87,(R (R Z5165 u84 84) u112 112),Z87,Z87⟩,⟨(R (R Z1098 u24 24) u30 30),Z6924,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,(R Z2318 u61 61),Z3691⟩,⟨⟨(R u7 Z341 7),(R (R Z5338 u90 90) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1372,(R Z7240 u24 24),Z1372,Z1372⟩,Z2646,(R Z4058 u90 90)⟩,⟨⟨Z625,(R (R Z5557 u107 107) u124 124),Z625,Z625⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z7594 u28 28),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,(R u57 Z3022 57),(R Z4422 u100 100)⟩,⟨⟨(R Z808 u112 112),(R Z6721 u28 28),(R Z808 u112 112),(R Z808 u112 112)⟩,(R u102 Z1902 102),Z3454,Z4958⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z5208,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1127 u118 118),(R Z6996 u28 28),(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u63 Z2413 63),Z3763⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5388 u90 90) u107 107) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u76 Z1426 76),Z7337,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R (R (R Z2716 u84 84) u100 100) u124 124),(R Z4172 u84 84)⟩,⟨⟨Z657,(R Z5617 u107 107),Z657,Z657⟩,⟨Z1657,(R (R Z7696 u24 24) u28 28),Z1657,Z1657⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4590 u107 107)⟩,⟨⟨Z873,Z6772,Z873,Z873⟩,(R u7 Z1986 7),Z3517,(R Z4996 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5027 u107 107) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z884,Z6790,Z884,Z884⟩,(R u7 Z1995 7),Z3528⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5216,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),Z7028,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R (R Z2452 u107 107) u112 112) u127 127),Z3783⟩,⟨⟨(R u65 Z427 65),(R (R Z5397 u90 90) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7359 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u117 Z2764 117),Z4203⟩,⟨⟨Z670,Z5627,Z670,Z670⟩,⟨(R u1 Z1672 1),(R Z7713 u24 24),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3318,(R Z4622 u112 112)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5071 u84 84) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z940,(R Z6845 u28 28),Z940,Z940⟩,(R u56 Z2047 56),Z3596⟩,⟨⟨(R u102 Z293 102),(R (R Z5251 u100 100) u112 112),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1229 u84 84),Z7102,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u121 Z2548 121),Z3858⟩,⟨⟨Z506,(R (R Z5447 u100 100) u112 112),Z506,Z506⟩,⟨(R u126 Z1536 126),Z7467,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u56 Z2881 56),(R Z4282 u90 90)⟩,⟨⟨(R u7 Z720 7),(R (R Z5688 u100 100) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z7757 u28 28) u52 52),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,Z3372,(R Z4908 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5119 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1049 u53 53),(R Z6891 u28 28),(R Z1049 u53 53),(R Z1049 u53 53)⟩,Z2204,Z3647⟩,⟨⟨(R u71 Z328 71),(R Z5314 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1296,Z7153,Z1296,Z1296⟩,(R (R Z2612 u118 118) u122 122),Z3880⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z5513,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1582,(R Z7564 u52 52),Z1582,Z1582⟩,(R u121 Z2961 121),Z4371⟩,⟨⟨Z774,(R Z5826 u124 124),Z774,Z774⟩,Z1819,Z3425,(R Z4939 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5181 u84 84) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,Z6947,Z1103,Z1103⟩,(R (R Z2342 u110 110) u125 125),Z3722⟩,⟨⟨(R u71 Z365 71),(R Z5346 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1378,(R Z7250 u28 28),Z1378,Z1378⟩,Z2656,(R Z4086 u107 107)⟩,⟨⟨Z635,(R Z5567 u112 112),Z635,Z635⟩,⟨Z1634,Z7615,Z1634,Z1634⟩,(R u57 Z3034 57),Z4447⟩,⟨⟨(R u65 Z843 65),Z6733,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u102 Z1951 102),Z3471,(R Z4967 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5036 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z6811,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u71 Z2010 71),Z3534⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5227,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),Z7046,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2463,Z3826⟩,⟨⟨Z436,(R (R Z5406 u90 90) u124 124),Z436,Z436⟩,⟨Z1479,Z7418,Z1479,Z1479⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z4231⟩,⟨⟨(R Z700 u110 110),Z5638,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1695 65),(R (R Z7732 u24 24) u52 52),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3326,(R Z4644 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5080 u84 84) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),Z6866,(R Z964 u84 84),(R Z964 u84 84)⟩,Z2083,Z3616⟩,⟨⟨(R u7 Z314 7),(R (R Z5278 u107 107) u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z7120 u24 24),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2566,Z3862⟩,⟨⟨(R Z515 u12 12),(R (R Z5474 u107 107) u112 112),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1553,Z7480,Z1553,Z1553⟩,(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R Z4291 u90 90)⟩,⟨⟨(R u71 Z733 71),(R (R Z5700 u100 100) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1767,(R Z7801 u52 52),Z1767,Z1767⟩,Z3380,(R (R Z4914 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5130 u84 84) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u117 Z1058 117),Z6895,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R Z2210 u44 44),Z3658⟩,⟨⟨(R u71 Z332 71),(R Z5321 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z7165 u52 52),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R Z2634 u52 52),Z3884⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R (R Z5523 u100 100) u107 107),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1600,(R Z7583 u24 24),Z1600,Z1600⟩,(R u62 (R u57 Z2966 57) 62),Z4390⟩,⟨⟨(R Z783 u12 12),(R (R Z5845 u112 112) u124 124),(R Z783 u12 12),(R Z783 u12 12)⟩,(R (R Z1839 u44 44) u52 52),Z3441,(R (R Z4945 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5196 u90 90) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,Z6979,Z1108,Z1108⟩,(R u62 Z2351 62),Z3739⟩,⟨⟨(R u71 Z369 71),(R (R Z5355 u90 90) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1386,Z7262,Z1386,Z1386⟩,Z2662,(R Z4115 u124 124)⟩,⟨⟨Z647,(R Z5579 u124 124),Z647,Z647⟩,⟨Z1642,(R Z7647 u28 28),Z1642,Z1642⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4480 u100 100) u107 107)⟩,⟨⟨(R u65 Z851 65),Z6743,(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R (R u102 Z1971 102) u110 110) u118 118),Z3498,(R Z4977 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5045 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z6831 u24 24),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u71 Z2018 71),Z3568⟩,⟨⟨(R Z270 u38 38),(R Z5235 u100 100),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1167 71),Z7074,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2480 u44 44) u64 64),Z3830⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z5424 u112 112),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1490,(R Z7437 u24 24),Z1490,Z1490⟩,(R u62 Z2790 62),(R Z4258 u90 90)⟩,⟨⟨(R Z704 u110 110),(R (R (R Z5673 u100 100) u107 107) u112 112),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1706,(R Z7741 u28 28),Z1706,Z1706⟩,Z3339,(R (R Z4666 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5090 u84 84) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,Z6882,Z969,Z969⟩,(R u121 (R u106 Z2115 106) 121),Z3620⟩,⟨⟨(R u71 Z319 71),Z5286,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1242 57),(R Z7130 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2584 u52 52),Z3868⟩,⟨⟨(R Z545 u107 107),Z5482,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u63 Z1562 63),(R (R Z7512 u24 24) u28 28),(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R u57 Z2941 57),Z4319⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5800 u107 107) u112 112) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1787,(R Z7830 u52 52),Z1787,Z1787⟩,Z3386,Z4923⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5158 u84 84) u107 107) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,Z6900,Z1076,Z1076⟩,Z2299,Z3670⟩,⟨⟨(R u7 Z336 7),(R (R Z5328 u90 90) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1364 u28 28),(R Z7217 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2643,(R Z4050 u84 84)⟩,⟨⟨Z609,(R Z5551 u107 107),Z609,Z609⟩,⟨(R Z1604 u127 127),(R Z7590 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u63 (R u57 Z3019 57) 63),Z4399⟩,⟨⟨(R u76 Z795 76),Z6715,(R u76 Z795 76),(R u76 Z795 76)⟩,(R Z1897 u53 53),Z3449,Z4952⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5202 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1124 u118 118),(R Z6985 u24 24),(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2402,Z3759⟩,⟨⟨(R u1 Z392 1),(R (R Z5382 u90 90) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1391,Z7314,Z1391,Z1391⟩,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R Z4144 u84 84) u100 100)⟩,⟨⟨Z652,(R Z5592 u100 100),Z652,Z652⟩,⟨Z1650,(R (R Z7691 u24 24) u28 28),Z1650,Z1650⟩,(R u126 Z3203 126),(R Z4495 u100 100)⟩,⟨⟨Z859,(R Z6754 u28 28),Z859,Z859⟩,Z1977,Z3505,Z4985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5064 u84 84) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z924,(R Z6839 u28 28),Z924,Z924⟩,(R u71 Z2023 71),Z3589⟩,⟨⟨(R u102 Z289 102),Z5242,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1174 71),Z7088,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u121 (R u117 Z2538 117) 121),Z3837⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z5436 u112 112),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R Z1498 u125 125),(R (R Z7451 u28 28) u52 52),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u63 (R u56 Z2834 56) 63),(R (R Z4266 u90 90) u100 100)⟩,⟨⟨(R u7 Z713 7),(R (R Z5680 u100 100) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z7749 u28 28),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,Z3353,(R Z4688 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5107 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),Z6887,(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,(R u121 Z2128 121),Z3641⟩,⟨⟨(R u71 Z324 71),Z5298,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),Z7145,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2602,Z3876⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z5494,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u63 Z1571 63),(R (R Z7520 u24 24) u52 52),(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R (R u57 Z2948 57) u61 61),(R Z4342 u112 112)⟩,⟨⟨(R u71 Z749 71),(R Z5817 u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1814 u100 100),Z3413,(R Z4930 u112 112)⟩⟩,⟨⟨⟨Z88,(R Z5166 u84 84),Z88,Z88⟩,⟨(R Z1099 u24 24),Z6925,(R Z1099 u24 24),(R Z1099 u24 24)⟩,(R Z2319 u61 61),Z3692⟩,⟨⟨(R u7 Z343 7),(R (R Z5340 u90 90) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1373,(R Z7241 u24 24),Z1373,Z1373⟩,Z2647,(R Z4059 u90 90)⟩,⟨⟨Z628,(R Z5559 u112 112),Z628,Z628⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z7595 u28 28) u52 52),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u63 (R u57 Z3029 57) 63),(R Z4434 u107 107)⟩,⟨⟨Z811,Z6723,Z811,Z811⟩,(R u117 (R u102 Z1903 102) 117),Z3456,(R Z4959 u112 112)⟩⟩,⟨⟨⟨Z194,Z5209,Z194,Z194⟩,⟨(R Z1128 u118 118),(R (R Z6999 u28 28) u52 52),(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R (R (R Z2448 u107 107) u112 112) u127 127),Z3775⟩,⟨⟨(R u1 Z402 1),(R (R Z5390 u90 90) u112 112),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z7346 u24 24),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R (R Z4183 u84 84) u124 124)⟩,⟨⟨Z659,(R Z5619 u107 107),Z659,Z659⟩,⟨Z1658,(R Z7698 u24 24),Z1658,Z1658⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z4594 u107 107) u112 112)⟩,⟨⟨Z875,Z6780,Z875,Z875⟩,(R u7 Z1987 7),Z3519,(R Z4997 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23407 ok23407)
