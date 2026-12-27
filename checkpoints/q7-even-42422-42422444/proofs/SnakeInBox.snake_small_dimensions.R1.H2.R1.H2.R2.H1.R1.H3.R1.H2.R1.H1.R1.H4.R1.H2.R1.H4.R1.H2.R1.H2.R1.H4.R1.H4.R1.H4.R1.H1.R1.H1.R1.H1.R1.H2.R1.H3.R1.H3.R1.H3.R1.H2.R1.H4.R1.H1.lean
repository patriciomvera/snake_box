import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s40314 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490125) (lf 7305793440084505690132) (lf 90117)) (node (lf 2617548835) (lf 1144050653250650123) (lf 2617548835) (lf 2617548835)) (node (lf 97926681079912863791333380) (lf 1117004865827717196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805726941351) (lf 138001997692998) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 900803497552822404) (lf 3391869) (lf 7453250302382673575962) (lf 900803497552822404)) (node (lf 837764100167843978) (lf 1143997876692402200) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 113263322349706) (lf 1144039658134257764) (lf 113263322349706) (lf 113263322349706)) (node (lf 15973843120) (lf 6493974564656153624584) (lf 15973843120) (lf 15973843120))) (node (node (lf 1204243) (lf 900819990092513334) (lf 8781532974780047196196) (lf 1204243)) (node (lf 12282388643) (lf 7527109351664846848054) (lf 12282388643) (lf 12282388643)) (node (lf 14295916741) (lf 134700107366420) (lf 14295916741) (lf 14295916741)) (node (lf 2056379) (lf 909801896888844296) (lf 2056379) (lf 2056379))) (node (node (lf 101715631349909) (lf 1008918476045942860) (lf 8191264200311683235902) (lf 101715631349909)) (node (lf 69823216705591) (lf 1008908577555562554) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701915) (lf 90168208719908) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195163) (lf 909804095912099852) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1204359) (lf 3490139) (lf 7010456384819777716246) (lf 1204359)) (node (lf 1351717) (lf 8412535036313332006936) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 9372062994310682837068) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8121032805) (lf 5682227753418909384712) (lf 8121032805) (lf 8121032805))) (node (node (lf 112711552868493) (lf 819738704393715736) (lf 909811794104107034) (lf 112711552868493)) (node (lf 95119232770189) (lf 837764095804915756) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 1130494775062216712) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056437) (lf 8191093033839028895752) (lf 2056437) (lf 2056437))) (node (node (lf 1220629) (lf 1116992771199516683) (lf 909828290939273254) (lf 1220629)) (node (lf 65424633159703) (lf 9371846809433940754486) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577716423) (lf 1130525562327777302) (lf 16577716423) (lf 16577716423)) (node (lf 69826975227967) (lf 7305577262904345001996) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 102265185853578) (lf 116557561544788) (lf 102265185853578) (lf 102265185853578)) (node (lf 17114325151) (lf 1144016568390074426) (lf 17114325151) (lf 17114325151)) (node (lf 1843297) (lf 137999850209318) (lf 1843297) (lf 1843297)) (node (lf 3457321) (lf 6125012668180596998164) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2483134469) (lf 3457381) (lf 7453277321781414592534) (lf 2483134469)) (node (lf 6912663591) (lf 900803494398197784) (lf 6912663591) (lf 6912663591)) (node (lf 8486430125394151096454) (lf 1035944469642133588) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742821) (lf 6272559592575707807752) (lf 7315742821) (lf 7315742821))) (node (node (lf 1187975) (lf 1035911486239457304) (lf 7453376406470775062560) (lf 1187975)) (node (lf 4228259887) (lf 918828889097732140) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 1130484879725854732) (lf 6375989319) (lf 6375989319)) (node (lf 2007269) (lf 7231889363602151653384) (lf 2007269) (lf 2007269))) (node (node (lf 84022336846697872777953286) (lf 1026922978950807610) (lf 909828291207708714) (lf 84022336846697872777953286)) (node (lf 9076653869361651925158) (lf 1026920777310224438) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711852233) (lf 1130525562596212762) (lf 16711852233) (lf 16711852233)) (node (lf 3252619) (lf 7231817308207136849932) (lf 3252619) (lf 3252619))) (node (node (lf 4228128799) (lf 136348502523994) (lf 4228128799) (lf 4228128799)) (node (lf 12416589985) (lf 9371900862525073948744) (lf 12416589985) (lf 12416589985)) (node (lf 15369789603) (lf 1130514568956166192) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 7231844334202947633172) (lf 3473717) (lf 3473717)))) (node (node (node (lf 188423) (lf 3482023) (lf 7010483408616565243930) (lf 188423)) (node (lf 7046733833) (lf 954846691000483864) (lf 7046733833) (lf 7046733833)) (node (lf 13490495625) (lf 1144040757645852762) (lf 13490495625) (lf 13490495625)) (node (lf 61030076833839) (lf 7453160220494521352200) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 2214731789) (lf 918828887084204043) (lf 6494019616045590200356) (lf 2214731789)) (node (lf 16040452263) (lf 8412724198492798189612) (lf 16040452263) (lf 16040452263)) (node (lf 12396644407632502259728) (lf 1130534357749841932) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023655) (lf 1071957875511640072) (lf 2023655) (lf 2023655))) (node (node (lf 13745439023113) (lf 954873081494143048) (lf 909831590682116158) (lf 13745439023113)) (node (lf 11585104749883086422042) (lf 7822320309438543102010) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1810525) (lf 1130534359092019232) (lf 1810525) (lf 1810525)) (node (lf 3326221) (lf 7453223273088327909388) (lf 3326221) (lf 3326221))) (node (node (lf 14966579351) (lf 125351439925259) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 1035937872572366920) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 1130514569895690302) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309887) (lf 828753600833699860) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 286731) (lf 3260753) (lf 891794095449096212) (lf 286731)) (node (lf 3422904355) (lf 7379472332187444281368) (lf 3422904355) (lf 3422904355)) (node (lf 117111747289283) (lf 1008918473831350348) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365720846502) (lf 138002266128458) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 221195) (lf 3506557) (lf 7453277323980437848090) (lf 221195)) (node (lf 26941055131661) (lf 7527091331768779194412) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 9372063008604333998182) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007735) (lf 720650712538939400) (lf 1007735) (lf 1007735))) (node (node (lf 3422773267) (lf 954863185889493046) (lf 999889283538616356) (lf 3422773267)) (node (lf 837769598262853778) (lf 8412553067204515938358) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14295802005) (lf 1103469879702585366) (lf 14295802005) (lf 14295802005)) (node (lf 2056429) (lf 1071931485487497224) (lf 2056429) (lf 2056429))) (node (node (lf 12416393365) (lf 112157300195339) (lf 107759119499332) (lf 12416393365)) (node (lf 11732412989545260630046) (lf 1116994970223067194) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12913153249393756454942) (lf 1130500274633703462) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326235) (lf 5682272796012252938260) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335435) (lf 3244383) (lf 7010483406417541988374) (lf 1335435)) (node (lf 827429) (lf 7379535382582227583000) (lf 827429) (lf 827429)) (node (lf 8412670172896167501956) (lf 116555346821204) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61030211084331) (lf 6493884492663606050824) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 7527046280383705464964) (lf 918817895927611416) (lf 828753601639006240) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 7822320301741961707564) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062962225558880396) (lf 138001058430984) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056439) (lf 828753600028393480) (lf 2056439) (lf 2056439))) (node (node (lf 696341) (lf 918836587893719098) (lf 1071957877524906022) (lf 696341)) (node (lf 101717107957927) (lf 8412634131997808754742) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745097) (lf 1103469879971020826) (lf 1745097) (lf 1745097)) (node (lf 14093884496544902529086) (lf 666609717644263436) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214813709) (lf 1144030862645379156) (lf 2214813709) (lf 2214813709)) (node (lf 140200551866527) (lf 8265060189303468556360) (lf 140200551866527) (lf 140200551866527)) (node (lf 1585320401457348640) (lf 1130507971483648042) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3375405) (lf 7231817312605183361044) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000343173) (lf 3424615) (lf 7305793441184017317910) (lf 10000343173)) (node (lf 1035923583015338118) (lf 900803495471939608) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 40136939708425) (lf 1144030862041235540) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693613) (lf 7305577260705321746440) (lf 7315693613) (lf 7315693613))) (node (node (lf 1302667) (lf 83569997447179) (lf 8191264183819008819232) (lf 1302667)) (node (lf 7449468971) (lf 8265096202707324796972) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 1130491476795719692) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 8191120055436793167880) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256632915856606773254) (lf 102263641948218) (lf 909820588586516522) (lf 10256632915856606773254)) (node (lf 9076653868811560468630) (lf 1144014369366687798) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101141145) (lf 1130493677161185312) (lf 15101141145) (lf 15101141145)) (node (lf 3416479) (lf 6051252709085342334988) (lf 3416479) (lf 3416479))) (node (node (lf 6375596059) (lf 139647305891930) (lf 6375596059) (lf 6375596059)) (node (lf 104465954111648) (lf 109958277054536) (lf 104465954111648) (lf 104465954111648)) (node (lf 59930430971941) (lf 1130534360165761072) (lf 59930430971941) (lf 59930430971941)) (node (lf 3408183) (lf 8191075026037589147668) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1237127) (lf 3506547) (lf 720660608143589402) (lf 1237127)) (node (lf 1400875) (lf 1116976278525394968) (lf 1400875) (lf 1400875)) (node (lf 58829979623499) (lf 8486529217773582450784) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503516619794991923246) (lf 5903651732698609958920) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3288473609) (lf 94567328858156) (lf 7453250307880231714852) (lf 3288473609)) (node (lf 1369121227842879504) (lf 9371954890327439704108) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6107586579) (lf 1130491477332590612) (lf 6107586579) (lf 6107586579)) (node (lf 206716307161192) (lf 8191210127429340741640) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1261025489527668744) (lf 1026930675263766600) (lf 107764488405060) (lf 1261025489527668744)) (node (lf 105015911211163) (lf 8486403096093294919738) (lf 105015911211163) (lf 105015911211163)) (node (lf 761947) (lf 1130500274499485732) (lf 761947) (lf 761947)) (node (lf 3260687) (lf 7453232280287582666764) (lf 3260687) (lf 3260687))) (node (node (lf 2214797329) (lf 126450951569419) (lf 2214797329) (lf 2214797329)) (node (lf 15235342531) (lf 1144024264971468872) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616135) (lf 138001460822078) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195205) (lf 747678908983590932) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548899) (lf 3424597) (lf 8191264177221939052564) (lf 548899)) (node (lf 12013838499) (lf 8412490000317058220056) (lf 12013838499) (lf 12013838499)) (node (lf 125907840344261) (lf 1026932872340865100) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870067985174806694) (lf 16845176912) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1269899) (lf 3408255) (lf 101165405372442) (lf 1269899)) (node (lf 26941055082509) (lf 819749697295401004) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 1130484879457419272) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007715) (lf 6125057697579801018376) (lf 1007715) (lf 1007715))) (node (node (lf 12013707411) (lf 1008906381418037302) (lf 7453250308979743342630) (lf 12013707411)) (node (lf 20669825044) (lf 7527172402059630149686) (lf 20669825044) (lf 20669825044)) (node (lf 1728663) (lf 1130494776001740822) (lf 1728663) (lf 1728663)) (node (lf 2007261) (lf 5903624713299868942348) (lf 2007261) (lf 2007261))) (node (node (lf 12416393353) (lf 1144026464867303500) (lf 999907975907491910) (lf 12416393353)) (node (lf 12819325111) (lf 1008908578226700346) (lf 12819325111) (lf 12819325111)) (node (lf 15101321423) (lf 1130507971215212582) (lf 15101321423) (lf 15101321423)) (node (lf 3490077) (lf 828744804740546580) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597603) (lf 3408225) (lf 720658410730946582) (lf 1597603)) (node (lf 94569074278532) (lf 8264979098121896673304) (lf 94569074278532) (lf 94569074278532)) (node (lf 12027736546106405347334) (lf 8486511196778003169364) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61030076604459) (lf 630578719991365640) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385041) (lf 954846693215076376) (lf 7453250305681208459296) (lf 385041)) (node (lf 8707709976289488486564) (lf 8486403088396713525292) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695823) (lf 1130514566271811592) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 7453232278088559411208) (lf 2056419) (lf 2056419))) (node (node (lf 954846693886673028) (lf 102263641817146) (lf 891803991053746214) (lf 954846693886673028)) (node (lf 101717107859607) (lf 954863182601158710) (lf 101717107859607) (lf 101717107859607)) (node (lf 2040033) (lf 1130496975293464602) (lf 2040033) (lf 2040033)) (node (lf 1148555360443678942) (lf 828744804203675660) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 2214764557) (lf 123154631229530) (lf 2214764557) (lf 2214764557)) (node (lf 12819341497) (lf 9150503904843137646664) (lf 12819341497) (lf 12819341497)) (node (lf 15101304993) (lf 138000118448170) (lf 15101304993) (lf 15101304993)) (node (lf 3522861) (lf 693635713455046676) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074117765) (lf 3441003) (lf 8191264178321450680342) (lf 11074117765)) (node (lf 3288653861) (lf 918817892907712536) (lf 3288653861) (lf 3288653861)) (node (lf 57729796874309) (lf 123152416637018) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941709) (lf 666607518621007880) (lf 1941709) (lf 1941709))) (node (node (lf 1433735) (lf 1116976279800709144) (lf 6494001601647080685604) (lf 1433735)) (node (lf 11879702699) (lf 9150539918246993887276) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 138001058463756) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 792708306576998408) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671562903) (lf 1116994970222805003) (lf 891813893100847152) (lf 10671562903)) (node (lf 16711622809) (lf 1026920777712959542) (lf 16711622809) (lf 16711622809)) (node (lf 51133398212635) (lf 138001058627616) (lf 51133398212635) (lf 51133398212635)) (node (lf 3383707) (lf 7010483400919983849484) (lf 3383707) (lf 3383707))) (node (node (lf 10805829787) (lf 123154362876000) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 8486511190180933402696) (lf 5033730115) (lf 5033730115)) (node (lf 13134568226422340206628) (lf 16845832272) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3391803) (lf 6493992585651732906004) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1677860873) (lf 3424633) (lf 7453223280784909303834) (lf 1677860873)) (node (lf 90067113590792198824411146) (lf 9150593950447406153752) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291179273090748661770) (lf 1035951066711900256) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911023) (lf 6493947543058389352456) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436219409) (lf 1035922479140667403) (lf 7453277329477995986980) (lf 5436219409)) (node (lf 1450157) (lf 9371972904725949218860) (lf 1450157) (lf 1450157)) (node (lf 1728707) (lf 1130496974890811412) (lf 1728707) (lf 1728707)) (node (lf 16712130745) (lf 882780299124572168) (lf 16712130745) (lf 16712130745))) (node (node (lf 10268893333) (lf 1035937874786959432) (lf 1071965575314260038) (lf 10268893333)) (node (lf 9224227824150619963546) (lf 8265060181606887161914) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241820749) (lf 1130507971080994852) (lf 6241820749) (lf 6241820749)) (node (lf 3211543) (lf 7010555458514021908492) (lf 3211543) (lf 3211543))) (node (node (lf 10805829785) (lf 1117019160754192486) (lf 10805829785) (lf 10805829785)) (node (lf 1613893) (lf 8412670172889455689804) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 138001863278660) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260743) (lf 7453277320681902964756) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 5903651740395191353366) (lf 1204357)) (node (lf 15235080355) (lf 7379517368183718068248) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289221) (lf 9150621000632472748108) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500755017) (lf 134706147213416) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5167521805) (lf 83571943604235) (lf 882790194729222170) (lf 5167521805)) (node (lf 11068532857727317475340) (lf 7527109346167288709164) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939107644646129676) (lf 1103469878763061256) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811059) (lf 7010501413119470108680) (lf 811059) (lf 811059))) (node (node (lf 14161207443) (lf 100064618692662) (lf 792724800862027814) (lf 14161207443)) (node (lf 30239992635415) (lf 8412616117599299239990) (lf 30239992635415) (lf 30239992635415)) (node (lf 2023623) (lf 1130507970141470742) (lf 2023623) (lf 2023623)) (node (lf 1810621) (lf 6493920523659648335884) (lf 1810621) (lf 1810621))) (node (node (lf 6107127827) (lf 1026937269984591883) (lf 6107127827) (lf 6107127827)) (node (lf 12819292335) (lf 9150611983537613340730) (lf 12819292335) (lf 12819292335)) (node (lf 140202833862815) (lf 1130514568285077542) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277089) (lf 8191029990041315360788) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1409359877) (lf 3539297) (lf 7453232285785140805654) (lf 1409359877)) (node (lf 1026915284114751620) (lf 9150422813661565763608) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127007486189767) (lf 8486529211176512684116) (lf 127007486189767) (lf 127007486189767)) (node (lf 109412288176133265261412394) (lf 5682263782215928414216) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 647199) (lf 1008889888475185176) (lf 101165808025632) (lf 647199)) (node (lf 8707709976289488437388) (lf 918828888023990316) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449747535) (lf 137997836943368) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 8781397851398063046664) (lf 1859763) (lf 1859763))) (node (node (lf 116558434312324) (lf 1008908580172857402) (lf 909818391173873702) (lf 116558434312324)) (node (lf 105015642742935) (lf 954863183674900534) (lf 105015642742935) (lf 105015642742935)) (node (lf 2039961) (lf 1130511268944838682) (lf 2039961) (lf 2039961)) (node (lf 9408965512754617893054) (lf 6272586616372495335436) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1279072873855746060) (lf 126450683035659) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 12819243169) (lf 8412670170690432434248) (lf 12819243169) (lf 12819243169)) (node (lf 7181475939) (lf 1130534359763107882) (lf 7181475939) (lf 7181475939)) (node (lf 3309873) (lf 6272613642368306118676) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221798021) (lf 3342701) (lf 6051252716781923729434) (lf 13221798021)) (node (lf 7046832167) (lf 9371864807339775852568) (lf 7046832167) (lf 7046832167)) (node (lf 12101532530700077006856) (lf 1117018059967332442) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15906480301) (lf 828744803935240200) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695919) (lf 837764092583575563) (lf 7453232293481722200100) (lf 1695919)) (node (lf 11745452199) (lf 1035922479141044268) (lf 11745452199) (lf 11745452199)) (node (lf 53331750363153) (lf 137998105182220) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130743) (lf 909828288926007304) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282224791) (lf 918844284475113544) (lf 891809488611885104) (lf 12282224791)) (node (lf 32439015923739) (lf 9371981917422762115126) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961290) (lf 137999447359520) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260681) (lf 720652911562194956) (lf 3260681) (lf 3260681))) (node (node (lf 10671579287) (lf 1117015862219309152) (lf 10671579287) (lf 10671579287)) (node (lf 5570650179) (lf 8486529204579442917448) (lf 5570650179) (lf 5570650179)) (node (lf 125909316706469) (lf 138004682702958) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522875) (lf 738671708118220820) (lf 3522875) (lf 3522875)))) (node (node (node (lf 79791760533807327459983364) (lf 3539321) (lf 7453232287984164061210) (lf 79791760533807327459983364)) (node (lf 102815948431523) (lf 9371972893730832941080) (lf 102815948431523) (lf 102815948431523)) (node (lf 927853687049044106) (lf 9372063005305799114848) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 140203773452463) (lf 693629114774667272) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10805715081) (lf 1116987273641295883) (lf 7453340379872779288612) (lf 10805715081)) (node (lf 450611) (lf 1116987273641803820) (lf 450611) (lf 450611)) (node (lf 1531274456545771540) (lf 1103492969312894996) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 1007723) (lf 891787498379329544) (lf 1007723) (lf 1007723))) (node (node (lf 101715094462601) (lf 1117002668079775816) (lf 12348883024) (lf 101715094462601)) (node (lf 12685107373) (lf 954865381624414266) (lf 12685107373) (lf 12685107373)) (node (lf 15101305037) (lf 134701180911652) (lf 15101305037) (lf 15101305037)) (node (lf 3326231) (lf 101164465848332) (lf 3326231) (lf 3326231))) (node (node (lf 15100813465) (lf 136348770959466) (lf 15100813465) (lf 15100813465)) (node (lf 55531042054213) (lf 9371900864724097204300) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526599) (lf 1130514570432561222) (lf 131407143526599) (lf 131407143526599)) (node (lf 3195211) (lf 909828289731313684) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 7453367392674450538516) (lf 155653)) (node (lf 2885984291) (lf 1144050654123114616) (lf 2885984291) (lf 2885984291)) (node (lf 97926681115943860034904068) (lf 1144026463994593356) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407143297191) (lf 1130534361642156102) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 900803498022609030) (lf 3416479) (lf 765696604417376282) (lf 900803498022609030)) (node (lf 837765199679471754) (lf 9372062965723380514840) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1679437) (lf 9372063007504822370404) (lf 1679437) (lf 1679437)) (node (lf 15973843120) (lf 828750301493461000) (lf 15973843120) (lf 15973843120))) (node (node (lf 1543675923) (lf 900819990360948790) (lf 891802891542118436) (lf 1543675923)) (node (lf 12282388627) (lf 7822257256844736544822) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 137998642249748) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007725) (lf 8191264170624869285896) (lf 1007725) (lf 1007725))) (node (node (lf 10805780629) (lf 1026932871938015243) (lf 909831585313407038) (lf 10805780629)) (node (lf 69823216705583) (lf 1026922976333479994) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701903) (lf 137999715991588) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244315) (lf 909804097522712588) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335431) (lf 3539291) (lf 7453178242589612261398) (lf 1335431)) (node (lf 303139) (lf 819738702179123224) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 1008922871206723668) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258185) (lf 5903588682303826657288) (lf 7047258185) (lf 7047258185))) (node (node (lf 112711552835717) (lf 837753102903230488) (lf 6272631663363885400096) (lf 112711552835717)) (node (lf 130303739125925) (lf 9150422824656682041388) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886822541) (lf 1130496974085505032) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007267) (lf 738665112659066888) (lf 2007267) (lf 2007267))) (node (node (lf 204821) (lf 1116992772475125814) (lf 101166210482214) (lf 204821)) (node (lf 11437512784544503578662) (lf 7822338321638029361206) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14966907031) (lf 134700241584150) (lf 14966907031) (lf 14966907031)) (node (lf 69826975096895) (lf 7453151215494289850380) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 102264984453258) (lf 1117009264881107028) (lf 102264984453258) (lf 102264984453258)) (node (lf 105015911309471) (lf 9372062984415078187066) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332689952801) (lf 1130534359494672422) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195179) (lf 6272586620770541846548) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630618117) (lf 3506533) (lf 909828289865531414) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 8265042148516679974936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 9150621005030519259220) (lf 1646665) (lf 1646665)) (node (lf 7315742797) (lf 6493920521460625080328) (lf 7315742797) (lf 7315742797))) (node (node (lf 1302673) (lf 1035911484024225803) (lf 891800692518862880) (lf 1302673)) (node (lf 7449485359) (lf 9150503889449974857772) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 1130485979237498892) (lf 7449731143) (lf 7449731143)) (node (lf 2007253) (lf 7305676339897124077576) (lf 2007253) (lf 2007253))) (node (node (lf 10256524826167014998022) (lf 1035930175722176523) (lf 101166479114282) (lf 10256524826167014998022)) (node (lf 9076653869361651925142) (lf 1035927976699183158) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295834777) (lf 137999044902938) (lf 14295834777) (lf 14295834777)) (node (lf 3318163) (lf 7305604284502109274124) (lf 3318163) (lf 3318163))) (node (node (lf 6375612447) (lf 136347495645195) (lf 6375612447) (lf 6375612447)) (node (lf 104466222612656) (lf 1008916274136957000) (lf 104466222612656) (lf 104466222612656)) (node (lf 15504007363) (lf 138000521101360) (lf 15504007363) (lf 15504007363)) (node (lf 3506485) (lf 7305631310497920057364) (lf 3506485) (lf 3506485)))) (node (node (node (lf 319495) (lf 3359091) (lf 7231844337501482516506) (lf 319495)) (node (lf 7046832137) (lf 9150539907251877609496) (lf 7046832137) (lf 7046832137)) (node (lf 110514207752328) (lf 136347495776346) (lf 110514207752328) (lf 110514207752328)) (node (lf 69826438324303) (lf 675614716265152520) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288473613) (lf 918828891312324652) (lf 828755800930730020) (lf 3288473613)) (node (lf 16040583343) (lf 8486511174787770613804) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 1130485979774369812) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 7231979435594699227144) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619768329) (lf 109960223211592) (lf 104465953521726) (lf 18143619768329)) (node (lf 105016045559979) (lf 900822186095870010) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510321755) (lf 1130494776941264932) (lf 6510321755) (lf 6510321755)) (node (lf 3162383) (lf 8191093036038052151308) (lf 3162383) (lf 3162383))) (node (node (lf 14966841503) (lf 125353654567012) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 9150620998433449492552) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820014244) (lf 138001460625470) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3350935) (lf 7010510426915794632724) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548875) (lf 3342673) (lf 8191246162823429537812) (lf 548875)) (node (lf 6644129827) (lf 7527046284777389129752) (lf 6644129827) (lf 6644129827)) (node (lf 125907840311491) (lf 9150593979034708475980) (lf 125907840311491) (lf 125907840311491)) (node (lf 1071983720075411622) (lf 1130534361910591562) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 352267) (lf 3539325) (lf 855785094605422618) (lf 352267)) (node (lf 24741897609229) (lf 7822239236948668891180) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551710733) (lf 1144050653250650218) (lf 59928551710733) (lf 59928551710733)) (node (lf 974947) (lf 8191075019440519381000) (lf 974947) (lf 974947))) (node (node (lf 5570256915) (lf 100061598367755) (lf 90166933454884) (lf 5570256915)) (node (lf 20669939748) (lf 837769593363054646) (lf 20669939748) (lf 20669939748)) (node (lf 9003002017000365523092) (lf 1130491477466808342) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056413) (lf 999873891047030792) (lf 2056413) (lf 2056413))) (node (node (lf 101715631349897) (lf 112159515033676) (lf 909835981749305414) (lf 101715631349897)) (node (lf 11732696719070832476190) (lf 1144016568389943354) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 105785658228184424664121374) (lf 134702523793446) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3375389) (lf 5903633724897170210836) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597579) (lf 3277151) (lf 7305631311597431685142) (lf 1597579)) (node (lf 6778363941) (lf 7527109335172172431384) (lf 6778363941) (lf 6778363941)) (node (lf 1630279) (lf 1117009263874228308) (lf 1630279) (lf 1630279)) (node (lf 59930564976683) (lf 7010393326728413020168) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 918828891648401546) (lf 918817896196046872) (lf 7453232291282698944544) (lf 918828891648401546)) (node (lf 103915460010125) (lf 900814489514475564) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062970472097464460) (lf 1130507969201946632) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023651) (lf 7010510420318724866056) (lf 2023651) (lf 2023651))) (node (node (lf 117108257235091) (lf 954865384644313146) (lf 7453340380972290916390) (lf 117108257235091)) (node (lf 101717107957911) (lf 918834386655871030) (lf 101717107957911) (lf 101717107957911)) (node (lf 2040021) (lf 1130491477735243802) (lf 2040021) (lf 2040021)) (node (lf 14093884496544902398014) (lf 8781316788803793485836) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6241394715) (lf 1144030862041055243) (lf 6241394715) (lf 6241394715)) (node (lf 140200551833775) (lf 8412634141893413404744) (lf 140200551833775) (lf 140200551833775)) (node (lf 1585320401323032608) (lf 1130511270018580522) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3440941) (lf 7305604288900155785236) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11074084997) (lf 3457383) (lf 7453376400973216923670) (lf 11074084997)) (node (lf 1035927981061849222) (lf 9150485864056349065240) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874311) (lf 9372062998708729348180) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315497005) (lf 7453151213295266594824) (lf 7315497005) (lf 7315497005))) (node (node (lf 1433739) (lf 83572212711448) (lf 909815092638990368) (lf 1433739)) (node (lf 4228243495) (lf 8412670155297269645356) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 1130493675819008012) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 828759097586614280) (lf 8121147447) (lf 8121147447))) (node (node (lf 100615582834835) (lf 102261695397899) (lf 8191264189316566958122) (lf 100615582834835)) (node (lf 12416639129) (lf 8412724203990356328502) (lf 12416639129) (lf 12416639129)) (node (lf 16711753881) (lf 1130494776672829472) (lf 16711753881) (lf 16711753881)) (node (lf 3449251) (lf 6125039685380314759180) (lf 3449251) (lf 3449251))) (node (node (lf 4228112407) (lf 1026943869403299936) (lf 4228112407) (lf 4228112407)) (node (lf 103366442483872) (lf 1117002666804461640) (lf 103366442483872) (lf 103366442483872)) (node (lf 57731139018789) (lf 138001461477438) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424567) (lf 720657311219318804) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1368199) (lf 3252619) (lf 6125057707475405668378) (lf 1368199)) (node (lf 58827831877675) (lf 1143997876692271128) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979639883) (lf 1026943867457142880) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503584176538181550126) (lf 6051225685288554807304) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5435957257) (lf 1008900883859898412) (lf 765702103586127908) (lf 5435957257)) (node (lf 11879702701) (lf 8486529189186280128556) (lf 11879702701) (lf 11879702701)) (node (lf 1745107) (lf 1103472078591655956) (lf 1745107) (lf 1745107)) (node (lf 206716307161192) (lf 855758702970912776) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 88520954929301) (lf 1026930675532202056) (lf 909835988728627270) (lf 88520954929301)) (node (lf 102816351084699) (lf 900822187169611834) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321749) (lf 134702523777060) (lf 6510321749) (lf 6510321749)) (node (lf 3293455) (lf 828755799320117260) (lf 3293455) (lf 3293455))) (node (node (lf 6509830169) (lf 126453166194790) (lf 6509830169) (lf 6509830169)) (node (lf 14161633475) (lf 9372062992111659581512) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 1130534361105285182) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162439) (lf 828755799856988180) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473749) (lf 909808495569223700) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 774702705905336344) (lf 15235063971) (lf 15235063971)) (node (lf 125908377215173) (lf 9150611993433217990732) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755045) (lf 138004682096720) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1400971) (lf 3441023) (lf 1071957876719599642) (lf 1400971)) (node (lf 59926403915789) (lf 9150404810258172526636) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 1103464381204840456) (lf 59928551661581) (lf 59928551661581)) (node (lf 1007699) (lf 6272631650169745866760) (lf 1007699) (lf 1007699))) (node (node (lf 14161191059) (lf 1035927978913873974) (lf 828759099599880230) (lf 14161191059)) (node (lf 1499191) (lf 7822320307239519846454) (lf 1499191) (lf 1499191)) (node (lf 1827015) (lf 1130496975025029142) (lf 1827015) (lf 1827015)) (node (lf 2007229) (lf 6051198665889813790732) (lf 2007229) (lf 2007229))) (node (node (lf 6789122479188201341064) (lf 116557561413716) (lf 999910174259544138) (lf 6789122479188201341064)) (node (lf 12819325103) (lf 9150593969139103825978) (lf 12819325103) (lf 12819325103)) (node (lf 17114603743) (lf 1130511269750145062) (lf 17114603743) (lf 17114603743)) (node (lf 3522845) (lf 7305586274501646270484) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 6272631657866327261206) (lf 7158066364012550996100)) (node (lf 125355869642914) (lf 8412553050711841521688) (lf 125355869642914) (lf 125355869642914)) (node (lf 12027736546106338197510) (lf 1008922871877861460) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 58830516477995) (lf 8190984947447971807240) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 647185) (lf 83571944144920) (lf 7453277327278972731424) (lf 647185)) (node (lf 8707655931444491223180) (lf 900814490588217388) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465227) (lf 137997836746760) (lf 5436465227) (lf 5436465227)) (node (lf 2056403) (lf 747672310303211528) (lf 2056403) (lf 2056403))) (node (node (lf 116558434312338) (lf 102260621656075) (lf 891803992664358950) (lf 116558434312338)) (node (lf 135802102669479) (lf 8265096208204882935862) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843353) (lf 1130500273828397082) (lf 1843353) (lf 1843353)) (node (lf 1148555360443678910) (lf 7453160222693544607756) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1279072873855795220) (lf 125351037190155) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 12819341489) (lf 9371864833728054919240) (lf 12819341489) (lf 12819341489)) (node (lf 123709958095008) (lf 1130525563669954602) (lf 123709958095008) (lf 123709958095008)) (node (lf 3178801) (lf 8781343814799604269076) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221601413) (lf 3457387) (lf 909809595080851478) (lf 13221601413)) (node (lf 2617548809) (lf 8412634115505134338072) (lf 2617548809) (lf 2617548809)) (node (lf 44535120437257) (lf 1117015860944044122) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941677) (lf 5682272789415183171592) (lf 1941677) (lf 1941677))) (node (node (lf 1695879) (lf 1143997877296545816) (lf 828753601907441700) (lf 1695879)) (node (lf 11879702695) (lf 9371900847131911159852) (lf 11879702695) (lf 11879702695)) (node (lf 1071978770998051014) (lf 1130507969470382092) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17114800375) (lf 792708308187611144) (lf 17114800375) (lf 17114800375))) (node (node (lf 12282175639) (lf 1116994971498381370) (lf 909828291610361904) (lf 12282175639)) (node (lf 136351858475160) (lf 9150611981338590085174) (lf 136351858475160) (lf 136351858475160)) (node (lf 52232909905947) (lf 1130507970812559392) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178761) (lf 7231844329804901122060) (lf 3178761) (lf 3178761))) (node (node (lf 10805829783) (lf 123154631311456) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 1008916274808094792) (lf 5033746499) (lf 5033746499)) (node (lf 13134550210374361710628) (lf 138003608961118) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3440955) (lf 828752501322055700) (lf 3440955) (lf 3440955)))) (node (node (node (lf 40133852274697) (lf 3449251) (lf 6272640667264605274138) (lf 40133852274697)) (node (lf 90068884478223274941366282) (lf 8486529178191163850776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385855918090) (lf 9150621011627589025888) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 17114718415) (lf 7010456377123196321800) (lf 17114718415) (lf 17114718415))) (node (node (lf 9731940489) (lf 1035922481624170540) (lf 792723701350400036) (lf 9731940489)) (node (lf 11879686289) (lf 1035922479409578028) (lf 11879686289) (lf 11879686289)) (node (lf 1728659) (lf 138001058529300) (lf 1728659) (lf 1728659)) (node (lf 136905708437688) (lf 882780300735184904) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 88520954929289) (lf 109958276907019) (lf 111063023091786) (lf 88520954929289)) (node (lf 9224218816401005428890) (lf 918836585679126586) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 761941) (lf 1130511269615927332) (lf 761941) (lf 761941)) (node (lf 3227927) (lf 7453277316283856453644) (lf 3227927) (lf 3227927))) (node (node (lf 123705863954585) (lf 1144040757645852683) (lf 123705863954585) (lf 123705863954585)) (node (lf 55530505150531) (lf 8486457149184428113996) (lf 55530505150531) (lf 55530505150531)) (node (lf 108203214782563847118798918) (lf 1130525565414785092) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293511) (lf 792714905257377812) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 6051225692985136201750) (lf 1335429)) (node (lf 12013887651) (lf 7527091320773662916632) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311429) (lf 9371981929517390020684) (lf 125907840311429) (lf 125907840311429)) (node (lf 8121032807) (lf 138004682096744) (lf 8121032807) (lf 8121032807))) (node (node (lf 5167489029) (lf 100064618266635) (lf 891797395594592282) (lf 5167489029)) (node (lf 11068532859376786243596) (lf 7822257251347178405932) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100344827939109294114897932) (lf 1130491476527284232) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 679987) (lf 7305649318299359805448) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 100062672109579) (lf 855785095410728998) (lf 12013756563)) (node (lf 34638307581975) (lf 8486403093894271664182) (lf 34638307581975) (lf 34638307581975)) (node (lf 1630359) (lf 1130512368188047382) (lf 1630359) (lf 1630359)) (node (lf 1126034063100707004) (lf 828743704692031500) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 6107389979) (lf 1035944471588290644) (lf 6107389979) (lf 6107389979)) (node (lf 12819292319) (lf 9371972912422530613306) (lf 12819292319) (lf 12819292319)) (node (lf 17114587343) (lf 137999850012710) (lf 17114587343) (lf 17114587343)) (node (lf 3227943) (lf 675621314945531924) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483101701) (lf 3375461) (lf 747680006884605974) (lf 2483101701)) (node (lf 125355869642884) (lf 9371783742546483036184) (lf 125355869642884) (lf 125355869642884)) (node (lf 15503794375) (lf 1026937270387376212) (lf 15503794375) (lf 15503794375)) (node (lf 109412288167125515646877738) (lf 5903624711100845686792) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 647215) (lf 1008889885857349643) (lf 7453340377673756033056) (lf 647215)) (node (lf 1433647) (lf 8265060173910305767468) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 1130534357481406472) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 6494019600652427411464) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 1008908580441292858) (lf 8781559997477323096102) (lf 1237015)) (node (lf 135802505322647) (lf 9150539923744552026166) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101239497) (lf 1130512368456482842) (lf 15101239497) (lf 15101239497)) (node (lf 3187075) (lf 6493947545257412608012) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 126453166162010) (lf 1302559) (lf 1302559)) (node (lf 12685090993) (lf 8486457146985404858440) (lf 12685090993) (lf 12685090993)) (node (lf 7181492323) (lf 1130507971886301232) (lf 7181492323) (lf 7181492323)) (node (lf 3375413) (lf 6493974571253223391252) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 6125039693076896153626) (lf 7231862348606289805445)) (node (lf 7046750217) (lf 954846689926742040) (lf 7046750217) (lf 7046750217)) (node (lf 13490512069) (lf 1144039658134208602) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 7010438362724686807048) (lf 1957999) (lf 1957999))) (node (node (lf 7600842271574581133446) (lf 837764098019508268) (lf 747687703466000420) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 94565114265644) (lf 12819226795) (lf 12819226795)) (node (lf 101553310987325458780586000) (lf 1130525561656688652) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114783975) (lf 101164197216264) (lf 17114783975) (lf 17114783975))) (node (node (lf 6715326495144419672198) (lf 954873077803057159) (lf 891809490222497840) (lf 6715326495144419672198)) (node (lf 11585104751532957909034) (lf 1116992771199942710) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825608357357961242) (lf 1130525562998865952) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326217) (lf 6125057699778824273932) (lf 3326217) (lf 3326217))) (node (node (lf 12819095707) (lf 1144037459715145824) (lf 12819095707) (lf 12819095707)) (node (lf 6644392003) (lf 1026930673317609544) (lf 6644392003) (lf 6644392003)) (node (lf 1099008066820260036) (lf 1130511271360757822) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3211583) (lf 738671709728833556) (lf 3211583) (lf 3211583)))) (node (node (node (lf 684626317392527492) (lf 3187075) (lf 6494019610548032061466) (lf 684626317392527492)) (node (lf 6862972516324592599178) (lf 1035911484293300248) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 927853687049044106) (lf 9150621013826612281444) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1144045712428351662) (lf 8191047997842755108872) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 11879456905) (lf 1116987274916986924) (lf 7305793448880598712356) (lf 11879456905)) (node (lf 483379) (lf 1144008871808679980) (lf 483379) (lf 483379)) (node (lf 12544200348022960848916) (lf 1130514567077117972) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1007707) (lf 8191246156226359771144) (lf 1007707) (lf 1007707))) (node (node (lf 10268893321) (lf 1144024265575612488) (lf 7305793463174249873470) (lf 10268893321)) (node (lf 1548461) (lf 8265096210403906191418) (lf 1548461) (lf 1548461)) (node (lf 14832804045) (lf 137999715794980) (lf 14832804045) (lf 14832804045)) (node (lf 3408153) (lf 7453340366678639755276) (lf 3408153) (lf 3408153))) (node (node (lf 15100813457) (lf 139647037456490) (lf 15100813457) (lf 15100813457)) (node (lf 55531042086981) (lf 1008918473160212556) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526567) (lf 138001997496390) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244363) (lf 101165002719252) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 882786896194338836) (lf 548869)) (node (lf 3422855203) (lf 6715389545532692463640) (lf 3422855203) (lf 3422855203)) (node (lf 112713432342723) (lf 8412724216084984234060) (lf 112713432342723) (lf 112713432342723)) (node (lf 135805189808295) (lf 138002265931850) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1138699) (lf 3441021) (lf 8191120065332397817882) (lf 1138699)) (node (lf 1417261) (lf 6863008545114027376684) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 1117019159479009382) (lf 44535388921925) (lf 44535388921925)) (node (lf 1949872) (lf 7305631303900850290696) (lf 1949872) (lf 1949872))) (node (node (lf 1812111379) (lf 918834388870463542) (lf 891802893152731172) (lf 1812111379)) (node (lf 12550824099) (lf 837769592289312822) (lf 12550824099) (lf 12550824099)) (node (lf 14832804037) (lf 1130534358286712852) (lf 14832804037) (lf 14832804037)) (node (lf 893021) (lf 909801898499457032) (lf 893021) (lf 893021))) (node (node (lf 101715094446217) (lf 1035940073541779532) (lf 891820483728162884) (lf 101715094446217)) (node (lf 69823216705567) (lf 1035930175722438714) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825498701855) (lf 1130534359360454692) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277083) (lf 8781559983183671934988) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597575) (lf 3162463) (lf 8191048005539336503318) (lf 1597575)) (node (lf 368677) (lf 9150404799263056248856) (lf 368677) (lf 368677)) (node (lf 8412670170696942895236) (lf 1026937269984641108) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121032777) (lf 6051162634893771505672) (lf 8121032777) (lf 8121032777))) (node (node (lf 774698310208405636) (lf 900803497418096664) (lf 7453223284083444187168) (lf 774698310208405636)) (node (lf 97318390243469) (lf 9371783753541599313964) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062970472097464516) (lf 1130500272620437512) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2007251) (lf 6272640657369000624136) (lf 2007251) (lf 2007251))) (node (node (lf 5704458261) (lf 900822189115768890) (lf 999900283486847014) (lf 5704458261)) (node (lf 11437512784544503578646) (lf 918834385582129206) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108007568218308758) (lf 137998776467478) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 69826438225983) (lf 666609716033650700) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 837756402512576650) (lf 1117009263874179083) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 140200551866551) (lf 7822338331533634011208) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332555735073) (lf 1130500274902138922) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244331) (lf 828747003763834900) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483200005) (lf 3539301) (lf 7453340372176197894166) (lf 2483200005)) (node (lf 127005875298467) (lf 8412616101106624823320) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120453701) (lf 9371981933915436531796) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742765) (lf 828743704423596040) (lf 7315742765) (lf 7315742765))) (node (node (lf 1433745) (lf 83569997447175) (lf 891800694129475616) (lf 1433745)) (node (lf 3154468903) (lf 9371864818334892130348) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 1103466580496564236) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 7453250292487068925960) (lf 2023543) (lf 2023543))) (node (node (lf 10256632912558071889926) (lf 1035930178205564986) (lf 7453340383171314171946) (lf 10256632912558071889926)) (node (lf 9076626847213796245654) (lf 100062672404534) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711852185) (lf 1130534358689366042) (lf 16711852185) (lf 16711852185)) (node (lf 3326211) (lf 7453178237092054122508) (lf 3326211) (lf 3326211))) (node (node (lf 2080595991) (lf 136348770959450) (lf 2080595991) (lf 2080595991)) (node (lf 104466222612640) (lf 1026930672914874440) (lf 104466222612640) (lf 104466222612640)) (node (lf 15504007331) (lf 1130525564072607792) (lf 15504007331) (lf 15504007331)) (node (lf 3522869) (lf 7453205263087864905748) (lf 3522869) (lf 3522869)))) (node (node (node (lf 581639) (lf 3424627) (lf 7305631313796454940698) (lf 581639)) (node (lf 1333122667527847972) (lf 1026904284635807768) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1663051) (lf 139646433312858) (lf 1663051) (lf 1663051)) (node (lf 69826438291535) (lf 8191029983444245594120) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5435957261) (lf 954857684640038919) (lf 7010528450110397169700) (lf 5435957261)) (node (lf 1450033) (lf 1008900881645305900) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 1103466581033435156) (lf 6107603027) (lf 6107603027)) (node (lf 2023607) (lf 7305766411889671651336) (lf 2023607) (lf 2023607))) (node (node (lf 18143619751945) (lf 109960491647048) (lf 891820490707484740) (lf 18143619751945)) (node (lf 105015911276715) (lf 8265042167208377647162) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241869909) (lf 1103475378200330276) (lf 6241869909) (lf 6241869909)) (node (lf 3211535) (lf 6272640659568023879692) (lf 3211535) (lf 3211535))) (node (node (lf 8191210140627843104918) (lf 1117018059967332363) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624729795) (lf 9371981927318366765128) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 1130525565012131902) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 7453232284685629177876) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3375445) (lf 891794097059708948) (lf 286739)) (node (lf 11208532131) (lf 7822194189957278826520) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182403) (lf 9371954907919625748556) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108012517094375590) (lf 138003608223824) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 614411) (lf 3359103) (lf 909828290133966874) (lf 614411)) (node (lf 59926403964965) (lf 819749696221659180) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132727140421) (lf 1130480481410842632) (lf 51132727140421) (lf 51132727140421)) (node (lf 974931) (lf 720650714149552136) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 100064886997046) (lf 6494019617145101828134) (lf 10134659219)) (node (lf 20669939732) (lf 9150422830154240180278) (lf 20669939732) (lf 20669939732)) (node (lf 1827027) (lf 1103472078725873686) (lf 1827027) (lf 1827027)) (node (lf 2056381) (lf 5534689831825006821388) (lf 2056381) (lf 2056381))) (node (node (lf 10805780617) (lf 1117004865827602443) (lf 8191264204709729747014) (lf 10805780617)) (node (lf 11732696719070564040734) (lf 8412724206189379584058) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 12913288357932668928030) (lf 101166210834470) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3391773) (lf 6051207677487115059220) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335443) (lf 3318163) (lf 7453205264187376533526) (lf 1335443)) (node (lf 125905692565667) (lf 7822257240352062128152) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027628456416746422278) (lf 1144030862041104468) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61030076801099) (lf 7305541231908302716936) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 918828891447050372) (lf 954846692946640920) (lf 747685504442744864) (lf 918828891447050372)) (node (lf 130303739076749) (lf 8265042159511796252716) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 1130511267736879112) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023635) (lf 7231871349203642138632) (lf 2023635) (lf 2023635))) (node (node (lf 117108257235077) (lf 954865381221548043) (lf 7305793449980110340134) (lf 117108257235077)) (node (lf 105015777091751) (lf 9150503894947532996662) (lf 105015777091751) (lf 105015777091751)) (node (lf 1745049) (lf 1130493676758532122) (lf 1745049) (lf 1745049)) (node (lf 140204310257855) (lf 5682272791614206427148) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1812111373) (lf 123154362794074) (lf 1812111373) (lf 1812111373)) (node (lf 140200551833759) (lf 8486421118188385828936) (lf 140200551833759) (lf 140200551833759)) (node (lf 123710025212065) (lf 1130512369530224682) (lf 123710025212065) (lf 123710025212065)) (node (lf 3457325) (lf 7453178241490100633620) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221568645) (lf 3359083) (lf 891795196571336726) (lf 13221568645)) (node (lf 1035927981531652230) (lf 9371846792941266337816) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535120453641) (lf 1026943867054456922) (lf 44535120453641) (lf 44535120453641)) (node (lf 13429720636300764741676) (lf 666607517010395144) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1695883) (lf 1116976279532273688) (lf 87967910199328) (lf 1695883)) (node (lf 7449468967) (lf 8486457131592242069548) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 1130494775330652172) (lf 14966972615) (lf 14966972615)) (node (lf 8523800679) (lf 7305703361494888349704) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268893331) (lf 102263910383674) (lf 909820590197129258) (lf 10268893331)) (node (lf 16711622839) (lf 1008906379203444790) (lf 16711622839) (lf 16711622839)) (node (lf 1117015867118911640) (lf 1130496975696117792) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3514795) (lf 6272613637970259607564) (lf 3514795) (lf 3514795))) (node (node (lf 6375596055) (lf 1035951068658057312) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 1144024264971337800) (lf 1597507) (lf 1597507)) (node (lf 59930162274341) (lf 138001998348358) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522871) (lf 8781370836397368541204) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1630343) (lf 3375481) (lf 6272631660065350516762) (lf 1630343)) (node (lf 58827831894059) (lf 8412724187497681911832) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979607107) (lf 9150612004428334268512) (lf 58829979607107) (lf 58829979607107)) (node (lf 17114718439) (lf 6125012661583527231496) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288604689) (lf 1026915279751708683) (lf 828759099465662500) (lf 3288604689)) (node (lf 11879702701) (lf 1026915280154820652) (lf 11879702701) (lf 11879702701)) (node (lf 14295916739) (lf 1130493676355878932) (lf 14295916739) (lf 14295916739)) (node (lf 25233924214) (lf 7305793433487435923464) (lf 25233924214) (lf 25233924214))) (node (node (lf 84122774184073) (lf 1035937874518523976) (lf 108863999836230) (lf 84122774184073)) (node (lf 9224227824150620029098) (lf 9150485882748046737466) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321741) (lf 101166076616740) (lf 6510321741) (lf 6510321741)) (node (lf 3326223) (lf 7453250294686092181516) (lf 3326223) (lf 3326223))) (node (node (lf 53328528744465) (lf 1117019160485757030) (lf 53328528744465) (lf 53328528744465)) (node (lf 15235375299) (lf 954875277229064268) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 1130512371275055172) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211591) (lf 7453250299084138692628) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3490133) (lf 81370840432660) (lf 1106053)) (node (lf 11476983971) (lf 9150359763266782461976) (lf 11476983971) (lf 11476983971)) (node (lf 125907571875973) (lf 9371972922318135263308) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273498697) (lf 138003608305758) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1663115) (lf 3506559) (lf 7453340374375221149722) (lf 1663115)) (node (lf 11068532859376786292772) (lf 9371765739143089799212) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100344827939109294114947140) (lf 1130485978969063432) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1007667) (lf 6493992579054663139336) (lf 1007667) (lf 1007667))) (node (node (lf 10403111059) (lf 1035927976698888203) (lf 7453277330577507614758) (lf 10403111059)) (node (lf 34638307680295) (lf 900819987072614454) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023647) (lf 1130500273559961622) (lf 2023647) (lf 2023647)) (node (lf 1941725) (lf 6124985642184786214924) (lf 1941725) (lf 1941725))) (node (node (lf 1269787) (lf 1008922873824018516) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 9371954898024021098554) (lf 12819325087) (lf 12819325087)) (node (lf 15101321375) (lf 1130512369261789222) (lf 15101321375) (lf 15101321375)) (node (lf 3178785) (lf 7453160227091591118868) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1089541) (lf 3490145) (lf 7453223278585886048278) (lf 1089541)) (node (lf 1026915284114751620) (lf 8486340027006813945880) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 113812943986883) (lf 9150593983432754987092) (lf 113812943986883) (lf 113812943986883)) (node (lf 109412288176133265261609034) (lf 630578721601978376) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 385035) (lf 83568923705355) (lf 855785095008075808) (lf 385035)) (node (lf 8707709976289488486540) (lf 9150485875051465343020) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465223) (lf 1130525561388253192) (lf 5436465223) (lf 5436465223)) (node (lf 2056371) (lf 8191102041038283653128) (lf 2056371) (lf 2056371))) (node (node (lf 954846693886673028) (lf 102263910252602) (lf 909818389563260966) (lf 954846693886673028)) (node (lf 105015642841255) (lf 8412670160794827784246) (lf 105015642841255) (lf 105015642841255)) (node (lf 2040009) (lf 138001058578458) (lf 2040009) (lf 2040009)) (node (lf 1148555360443547838) (lf 6051225687487578062860) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1279072873855795212) (lf 125353654517850) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 12819308721) (lf 954873078205808712) (lf 12819308721) (lf 12819308721)) (node (lf 1859683) (lf 134701583761450) (lf 1859683) (lf 1859683)) (node (lf 3211569) (lf 6051252713483388846100) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074183301) (lf 3506539) (lf 82470352060438) (lf 11074183301)) (node (lf 7046750245) (lf 8486421091800106762264) (lf 7046750245) (lf 7046750245)) (node (lf 57729259970569) (lf 1144037459110920282) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676941) (lf 6124994647185017716744) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433759) (lf 819749699509993516) (lf 7010510435711887654948) (lf 1433759)) (node (lf 12819243183) (lf 1008900880974168108) (lf 12819243183) (lf 12819243183)) (node (lf 53331750412361) (lf 1130512367516958732) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130791) (lf 882806691161735176) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671546515) (lf 1144016569262653498) (lf 101166881767472) (lf 10671546515)) (node (lf 1531963) (lf 9371972910223507357750) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 1130512368859136032) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 7305631306099873546252) (lf 3211529) (lf 3211529))) (node (node (lf 12819112095) (lf 1117015861950873696) (lf 12819112095) (lf 12819112095)) (node (lf 5570617411) (lf 9150593976835685220424) (lf 5570617411) (lf 5570617411)) (node (lf 13134568224772871192612) (lf 16443179112) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3473723) (lf 7231862348601457147924) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4899086345) (lf 3473785) (lf 6494001596149522546714) (lf 4899086345)) (node (lf 90068884532267570048622602) (lf 1026904285038542872) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291233317385788735498) (lf 1117015860944126048) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114718383) (lf 7305604282303086018568) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805715085) (lf 94565113888779) (lf 909828290805055524) (lf 10805715085)) (node (lf 1450129) (lf 9150620983040286703660) (lf 1450129) (lf 1450129)) (node (lf 1744981) (lf 1130507970007253012) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 8781532959386884407304) (lf 2056315) (lf 2056315))) (node (node (lf 101715631349911) (lf 109960491778120) (lf 999910180299456586) (lf 101715631349911)) (node (lf 9224227823600260169882) (lf 9150503897146556252218) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761933) (lf 1130512369127571492) (lf 761933) (lf 761933)) (node (lf 3277079) (lf 855785093665898508) (lf 3277079) (lf 3277079))) (node (node (lf 15100813471) (lf 136348502524010) (lf 15100813471) (lf 15100813471)) (node (lf 46734412161093) (lf 954875278302806092) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118798886) (lf 134703328591940) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342663) (lf 855785094202769428) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 6272586621870053474326) (lf 1597573)) (node (lf 15235113123) (lf 7822239225953552613400) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182341) (lf 1117004865827848268) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274569) (lf 5460866824533992112136) (lf 7047274569) (lf 7047274569))) (node (node (lf 5167751181) (lf 774702707851493400) (lf 909811792493494298) (lf 5167751181)) (node (lf 97318390292645) (lf 8264979109117012951084) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 1103472077786349576) (lf 112713566560397) (lf 112713566560397)) (node (lf 13651140118577370775602) (lf 7453223270889304653832) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 14161240211) (lf 100064887128118) (lf 882806693175001126) (lf 14161240211)) (node (lf 65425170161703) (lf 900819988146356278) (lf 65425170161703) (lf 65425170161703)) (node (lf 2023575) (lf 1130514567211335702) (lf 2023575) (lf 2023575)) (node (lf 2089087) (lf 7010429357724455305228) (lf 2089087) (lf 2089087))) (node (node (lf 85232590957989897410068490) (lf 1035944469373550603) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 17114325175) (lf 9150620990736868098106) (lf 17114325175) (lf 17114325175)) (node (lf 17114587295) (lf 1130525563401519142) (lf 17114587295) (lf 17114587295)) (node (lf 3260711) (lf 5903651739295679725588) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630585349) (lf 3391845) (lf 8191102048734865047574) (lf 4630585349)) (node (lf 1368103) (lf 7527172385566955733016) (lf 1368103) (lf 1368103)) (node (lf 15503777987) (lf 9150611997831264501844) (lf 15503777987) (lf 15503777987)) (node (lf 109412288176132714901618730) (lf 6051198663690790535176) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 81605370723245044590002182) (lf 1026904286984699928) (lf 7305793446681575456800) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 8412634126500250615852) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 1103463281961631756) (lf 6375989323) (lf 6375989323)) (node (lf 9224480056518695862450) (lf 828755799051681800) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 30238247673875) (lf 1026922976333217799) (lf 91266445082662) (lf 30238247673875)) (node (lf 135801968320663) (lf 9371900852629469298742) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711950549) (lf 1130514567479771162) (lf 16711950549) (lf 16711950549)) (node (lf 3195139) (lf 828747003226963980) (lf 3195139) (lf 3195139))) (node (node (lf 2214846491) (lf 7114276875) (lf 2214846491) (lf 2214846491)) (node (lf 12685090977) (lf 954873079279550536) (lf 12685090977) (lf 12685090977)) (node (lf 15504023779) (lf 1130512369932877872) (lf 15504023779) (lf 15504023779)) (node (lf 3391797) (lf 828750302298767380) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1105927) (lf 3309935) (lf 6272613645666841002010) (lf 1105927)) (node (lf 3288637449) (lf 8265096191712208519192) (lf 3288637449) (lf 3288637449)) (node (lf 110514274869385) (lf 126450951569498) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438324327) (lf 7231799291609604079624) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187857) (lf 900814492534374444) (lf 747687705076613156) (lf 1187857)) (node (lf 16040452267) (lf 1116987273641672748) (lf 16040452267) (lf 16040452267)) (node (lf 12396576851988690042896) (lf 134699570495500) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2089207) (lf 999900281473581064) (lf 2089207) (lf 2089207))) (node (node (lf 1253401) (lf 954873081225707592) (lf 909823888732012592) (lf 1253401)) (node (lf 11585104751532957909018) (lf 1144014369366818870) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608357357895706) (lf 134700912672800) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178765) (lf 6272631652368769122316) (lf 3178765) (lf 3178765))) (node (node (lf 14966579355) (lf 1035953265466703883) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 9150611991234194735176) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820260004) (lf 1130512370872401982) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3244351) (lf 6272640663966070390804) (lf 3244351) (lf 3244351)))) (node (node (node (lf 7379382255801213173892) (lf 3219847) (lf 828755800259641370) (lf 7379382255801213173892)) (node (lf 783720904639398026) (lf 9150620972045170425880) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 113263389532298) (lf 9371981942711529554020) (lf 113263389532298) (lf 113263389532298)) (node (lf 16040960177) (lf 693629116385280008) (lf 16040960177) (lf 16040960177))) (node (node (lf 11879587985) (lf 1144008872681259052) (lf 882795692287361060) (lf 11879587985)) (node (lf 3959873587) (lf 9372062976718496792620) (lf 3959873587) (lf 3959873587)) (node (lf 1531274456545656852) (lf 137998642053140) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 1007675) (lf 891787499989942280) (lf 1007675) (lf 1007675))) (node (node (lf 12416393367) (lf 954875280517398604) (lf 7453376422963449479230) (lf 12416393367)) (node (lf 1564735) (lf 954865382698156090) (lf 1564735) (lf 1564735)) (node (lf 123160135106764) (lf 1130525563267301412) (lf 123160135106764) (lf 123160135106764)) (node (lf 3424537) (lf 891789697402585100) (lf 3424537) (lf 3424537))) (node (node (lf 1008894837821472912) (lf 139647305891946) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 55530505150469) (lf 1026932871938129996) (lf 55530505150469) (lf 55530505150469)) (node (lf 127008828350631) (lf 1130525565549002822) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342667) (lf 7453340371076686266388) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 155659) (lf 3244369) (lf 882786897804951572) (lf 155659)) (node (lf 2886000675) (lf 6862963498122637312024) (lf 2886000675) (lf 2886000675)) (node (lf 125907571876035) (lf 8486511192379956658252) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108016365720846534) (lf 1130525565817438282) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 106507) (lf 3473789) (lf 765696606027989018) (lf 106507)) (node (lf 26941055131685) (lf 7379517379178834346028) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921869) (lf 1144040757645885542) (lf 44535388921869) (lf 44535388921869)) (node (lf 1933488) (lf 7453205256490795139080) (lf 1933488) (lf 1933488))) (node (node (lf 1812127763) (lf 954863185621057590) (lf 909817291662245924) (lf 1812127763)) (node (lf 12550824083) (lf 8264979114614571089974) (lf 12550824083) (lf 12550824083)) (node (lf 14832803989) (lf 1130488178931875862) (lf 14832803989) (lf 14832803989)) (node (lf 208915397443676) (lf 74773770665992) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 10268876937) (lf 1035940071326973963) (lf 891820485338775620) (lf 10268876937)) (node (lf 69823216672815) (lf 102261695660090) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364451407) (lf 1130496976098770982) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293467) (lf 76972793921548) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1204363) (lf 3211615) (lf 828750302432985110) (lf 1204363)) (node (lf 6778363941) (lf 9371765728147973521432) (lf 6778363941) (lf 6778363941)) (node (lf 8412670172895966150788) (lf 1035944469373599828) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030211084363) (lf 6272523563778688778248) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 918813498284261508) (lf 900803497686532120) (lf 6272640670563140157472) (lf 918813498284261508)) (node (lf 103915728511117) (lf 7527172396562072010796) (lf 103915728511117) (lf 103915728511117)) (node (lf 990904631520952460) (lf 134702523547656) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007219) (lf 6494001586253917896712) (lf 2007219) (lf 2007219))) (node (node (lf 5704458261) (lf 900822189384204346) (lf 101166210678822) (lf 5704458261)) (node (lf 11437512780695877238806) (lf 8265060179407863906358) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843413) (lf 1130534358420930582) (lf 1843413) (lf 1843413)) (node (lf 14093884496544902529118) (lf 8191020978444014092300) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2214813717) (lf 1117009265149542484) (lf 2214813717) (lf 2214813717)) (node (lf 140200551866543) (lf 918844281186779208) (lf 140200551866543) (lf 140200551866543)) (node (lf 1585320401457348688) (lf 138001058709546) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260715) (lf 7010456383720266088468) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9463472261) (lf 3359079) (lf 8191210135125922136086) (lf 9463472261)) (node (lf 819750800901554310) (lf 8486403077401597247512) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259987013) (lf 1117009263874359380) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693645) (lf 7231790284410349322248) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695889) (lf 83571944275992) (lf 909815091028377632) (lf 1695889)) (node (lf 4228243499) (lf 954857685043019820) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 1130488178260787212) (lf 13893198023) (lf 13893198023)) (node (lf 8523817079) (lf 765686708812726280) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256632915856673923078) (lf 102261695397895) (lf 7453376411968333201450) (lf 10256632915856673923078)) (node (lf 9076653869361651826838) (lf 1116992771199811638) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950537) (lf 1103472079396962336) (lf 16711950537) (lf 16711950537)) (node (lf 3350935) (lf 693631313797922828) (lf 3350935) (lf 3350935))) (node (node (lf 4228112411) (lf 139647037456474) (lf 4228112411) (lf 4228112411)) (node (lf 104466222547104) (lf 1035937872303833160) (lf 104466222547104) (lf 104466222547104)) (node (lf 1876069) (lf 138000521297968) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 720657309608706068) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122439) (lf 3473779) (lf 7453205266386399789082) (lf 1122439)) (node (lf 1333122666856742920) (lf 83569997987864) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 50032947060803) (lf 1144050653250650202) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826438291503) (lf 675614717875765256) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2214731785) (lf 954857688331354156) (lf 7231889378995314442276) (lf 2214731785)) (node (lf 3288719405) (lf 9150593961442522431532) (lf 3288719405) (lf 3288719405)) (node (lf 6107586627) (lf 1130488178797658132) (lf 6107586627) (lf 6107586627)) (node (lf 2039929) (lf 7453340364479616499720) (lf 2039929) (lf 2039929))) (node (node (lf 1261025489527685140) (lf 1008916276754251848) (lf 107764488208452) (lf 1261025489527685140)) (node (lf 105015911276699) (lf 8412616119798322495546) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241869901) (lf 1130496975964553252) (lf 6241869901) (lf 6241869901)) (node (lf 3244303) (lf 828753600296828940) (lf 3244303) (lf 3244303))) (node (node (lf 1318945) (lf 1117018061242564708) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 1117002666804592712) (lf 14161600707) (lf 14161600707)) (node (lf 65428391796839) (lf 134702925938750) (lf 65428391796839) (lf 65428391796839)) (node (lf 3178821) (lf 8191102047635353419796) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548883) (lf 3391829) (lf 909808493958610964) (lf 548883)) (node (lf 11476967587) (lf 774702704831594520) (lf 11476967587) (lf 11476967587)) (node (lf 117111747322053) (lf 8486529206778466173004) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108016365720617126) (lf 16442523728) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1155211) (lf 3383707) (lf 101165405175834) (lf 1155211)) (node (lf 59926403964941) (lf 8412535047308448284716) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162629) (lf 1103463281693196296) (lf 59928820162629) (lf 59928820162629)) (node (lf 974899) (lf 8781370829800298774536) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 1008906381149601846) (lf 828755801064947750) (lf 10403094675)) (node (lf 169328146415636) (lf 9371783759039157452854) (lf 169328146415636) (lf 169328146415636)) (node (lf 1728711) (lf 1130493676490096662) (lf 1728711) (lf 1728711)) (node (lf 2007277) (lf 5682263784414951669772) (lf 2007277) (lf 2007277))) (node (node (lf 12416458905) (lf 1117004867103031372) (lf 108858631127110) (lf 12416458905)) (node (lf 96114251522628260181950494) (lf 8486511182484352008250) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12913288357382577569822) (lf 138001058676774) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3440925) (lf 6124994653782087483412) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597587) (lf 3342687) (lf 720658409120333846) (lf 1597587)) (node (lf 125905692565637) (lf 837753099614896152) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217785703672605851654) (lf 8412724220483030745172) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076801067) (lf 7453115184498247565320) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 253969) (lf 954846689523597323) (lf 828755800662294560) (lf 253969)) (node (lf 6936768500368374268044) (lf 8412616112101741101100) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062970472097415308) (lf 1130512367248523272) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023603) (lf 7305658325498614562824) (lf 2023603) (lf 2023603))) (node (node (lf 83572884127876) (lf 954865384912748602) (lf 7453376409769309945894) (lf 83572884127876)) (node (lf 105015777091735) (lf 9371864823832450269238) (lf 105015777091735) (lf 105015777091735)) (node (lf 1843401) (lf 1130494776270176282) (lf 1843401) (lf 1843401)) (node (lf 140203773386943) (lf 6051207673089068548108) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6241345549) (lf 123151745499147) (lf 6241345549) (lf 6241345549)) (node (lf 9371806279240076607646) (lf 918844282260521032) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15101321377) (lf 1130514568553513002) (lf 15101321377) (lf 15101321377)) (node (lf 3506477) (lf 693635711844433940) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10000375941) (lf 3391851) (lf 909809593470238742) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 7822338305145354944536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 1035951066443415642) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941733) (lf 8191020976244990836744) (lf 1941733) (lf 1941733))) (node (node (lf 1302663) (lf 1116976278524854283) (lf 6272640672762163413028) (lf 1302663)) (node (lf 7449600047) (lf 954857686116761644) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 1130496974353940492) (lf 16040714439) (lf 16040714439)) (node (lf 8523800631) (lf 7453277314084833198088) (lf 8523800631) (lf 8523800631))) (node (node (lf 100615985504407) (lf 1116994971229945914) (lf 882806693846089776) (lf 100615985504407)) (node (lf 136901614297241) (lf 8486529194683838267446) (lf 136901614297241) (lf 136901614297241)) (node (lf 52233044189211) (lf 1130500274231050272) (lf 52233044189211) (lf 52233044189211)) (node (lf 3547567) (lf 828750301761896460) (lf 3547567) (lf 3547567))) (node (node (lf 6375858207) (lf 1035951066443415563) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 8412724213885960978504) (lf 4765294659) (lf 4765294659)) (node (lf 13134568226422340206660) (lf 138002266783818) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3359035) (lf 6125057704176870785044) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3408249) (lf 6493992588950267789338) (lf 1122313)) (node (lf 58827831861283) (lf 1008889886529028120) (lf 58827831861283) (lf 58827831861283)) (node (lf 99739700883462732043010058) (lf 9371972933313251541088) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911055) (lf 6272586614173472079880) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436088337) (lf 1026915282369413164) (lf 7010555471708161441828) (lf 5436088337)) (node (lf 1450159) (lf 9150611975841031946284) (lf 1450159) (lf 1450159)) (node (lf 14295916691) (lf 1130494775867523092) (lf 14295916691) (lf 14295916691)) (node (lf 25233924200) (lf 7453367386077380771848) (lf 25233924200) (lf 25233924200))) (node (node (lf 101715094462613) (lf 1035937872303685643) (lf 108864000032838) (lf 101715094462613)) (node (lf 9224227824150620029082) (lf 918836584605384762) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 794717) (lf 138001058660388) (lf 794717) (lf 794717)) (node (lf 3162391) (lf 8191120057635816423436) (lf 3162391) (lf 3162391))) (node (node (lf 10625756950164884619280) (lf 1117019159478976523) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8338874188302428700867) (lf 8265096220299510841420) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 65428391780423) (lf 134703328395332) (lf 65428391780423) (lf 65428391780423)) (node (lf 3227975) (lf 8191120062033862934548) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3539285) (lf 999880488116797460) (lf 1138821)) (node (lf 12013854883) (lf 6863008534118911098904) (lf 12013854883) (lf 12013854883)) (node (lf 125908377247941) (lf 1035940071595622476) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274597) (lf 1130534363252768862) (lf 7047274597) (lf 7047274597))) (node (node (lf 1155085) (lf 3539327) (lf 8191210137324945391642) (lf 1155085)) (node (lf 11068532859376786292748) (lf 7379535393577343860780) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 100344827939109294114947084) (lf 1130488177992351752) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 811091) (lf 828752500516749320) (lf 811091) (lf 811091))) (node (node (lf 12013723795) (lf 100062672109575) (lf 792724799251415078) (lf 12013723795)) (node (lf 34638307680279) (lf 8265042165009354391606) (lf 34638307680279) (lf 34638307680279)) (node (lf 1826967) (lf 138001058545686) (lf 1826967) (lf 1826967)) (node (lf 1941693) (lf 6272559594774731063308) (lf 1941693) (lf 1941693))) (node (node (lf 3959676955) (lf 1008922874092453972) (lf 3959676955) (lf 3959676955)) (node (lf 17114325179) (lf 1026922976736215098) (lf 17114325179) (lf 17114325179)) (node (lf 140202833862863) (lf 1103492970520854566) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244321) (lf 675621313334919188) (lf 3244321) (lf 3244321)))) (node (node (node (lf 872488965) (lf 3514795) (lf 828753600967917590) (lf 872488965)) (node (lf 125355399856260) (lf 837753100688637976) (lf 125355399856260) (lf 125355399856260)) (node (lf 13893181639) (lf 9371954912317672259668) (lf 13893181639) (lf 13893181639)) (node (lf 109412288176133265261609002) (lf 5534689829625983565832) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 385031) (lf 83572212580376) (lf 909828290536620064) (lf 385031)) (node (lf 8707709974640019669132) (lf 7822338316140471222316) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6376005711) (lf 134699302060040) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 747672311913824264) (lf 1859795) (lf 1859795))) (node (node (lf 116558232961156) (lf 1008908577555300359) (lf 8191264187117543702566) (lf 116558232961156)) (node (lf 100617327796375) (lf 8486457137089800208438) (lf 100617327796375) (lf 100617327796375)) (node (lf 1646745) (lf 1130507970409906202) (lf 1646745) (lf 1646745)) (node (lf 1148555359906676926) (lf 6125012663782550487052) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1279072873453092876) (lf 126452897726554) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 12819308705) (lf 8265096218100487585864) (lf 12819308705) (lf 12819308705)) (node (lf 6913040483) (lf 138000118644778) (lf 6913040483) (lf 6913040483)) (node (lf 3244337) (lf 6125039689778361270292) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221666949) (lf 3539307) (lf 999881587628425238) (lf 13221666949)) (node (lf 3288653833) (lf 9150503878454858579992) (lf 3288653833) (lf 3288653833)) (node (lf 57729796874249) (lf 125351439925338) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676909) (lf 6272568599774962565128) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695903) (lf 837764092583575559) (lf 7231871364596804927524) (lf 1695903)) (node (lf 16040468655) (lf 1026915279752085548) (lf 16040468655) (lf 16040468655)) (node (lf 53331750395977) (lf 1130514566540247052) (lf 53331750395977) (lf 53331750395977)) (node (lf 2040055) (lf 891813890416492552) (lf 2040055) (lf 2040055))) (node (node (lf 12282159251) (lf 918844284206678088) (lf 7453340386469849055280) (lf 12282159251)) (node (lf 34638576050203) (lf 9150620988537844842550) (lf 34638576050203) (lf 34638576050203)) (node (lf 50033349713947) (lf 1130514567882424352) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227913) (lf 7453205258689818394636) (lf 3227913) (lf 3227913))) (node (node (lf 14966595743) (lf 1117015860944044043) (lf 14966595743) (lf 14966595743)) (node (lf 6644359235) (lf 9371954905720602493000) (lf 6644359235) (lf 6644359235)) (node (lf 13134568226422339960868) (lf 16845832296) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3506491) (lf 7453223277486374420500) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4899151881) (lf 3506553) (lf 828753601236353050) (lf 4899151881)) (node (lf 90068884532267569981440010) (lf 9150611964845915668504) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 113813212455107) (lf 1144037459111002208) (lf 113813212455107) (lf 113813212455107)) (node (lf 140203773452495) (lf 7453178234893030866952) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11879456909) (lf 94567328989228) (lf 101166076461092) (lf 11879456909)) (node (lf 1466419) (lf 9371981911925203976236) (lf 1466419) (lf 1466419)) (node (lf 1531274456545771588) (lf 1130512368053829652) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 1040507) (lf 7453376393276635529224) (lf 1040507) (lf 1040507))) (node (node (lf 10805780631) (lf 1117002667811340360) (lf 111063023288394) (lf 10805780631)) (node (lf 1548475) (lf 9371864826031473524794) (lf 1548475) (lf 1548475)) (node (lf 15101305045) (lf 1130514568150859812) (lf 15101305045) (lf 15101305045)) (node (lf 3293463) (lf 909828289194442764) (lf 3293463) (lf 3293463))) (node (node (lf 10805780625) (lf 136347495776267) (lf 10805780625) (lf 10805780625)) (node (lf 55530505183301) (lf 9150539935839179931724) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214755541699262988326) (lf 1130534361507938372) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3457353) (lf 891813891221798932) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 828747003898052630) (lf 1138823)) (node (lf 8338730055520019054755) (lf 819738701105381400) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172896167502018) (lf 1144026463994724428) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500738633) (lf 5534653800828964536328) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81000834017446539126980612) (lf 819738704125280280) (lf 8191264180520473935898) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 8412553061706957799468) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849485) (lf 1130493675550572552) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023669) (lf 738665111048454152) (lf 2023669) (lf 2023669))) (node (node (lf 7748434236364146507923) (lf 1116992772206690358) (lf 891813892429758502) (lf 7748434236364146507923)) (node (lf 65425170161687) (lf 9150485880549023481910) (lf 65425170161687) (lf 65425170161687)) (node (lf 14967005383) (lf 137998776270870) (lf 14967005383) (lf 14967005383)) (node (lf 69826975227999) (lf 7231790286609372577804) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 86871821664394) (lf 116555346771979) (lf 86871821664394) (lf 86871821664394)) (node (lf 17114325167) (lf 1116994970223198266) (lf 17114325167) (lf 17114325167)) (node (lf 1144037465621381278) (lf 134701315325990) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3309863) (lf 6051225691885624573972) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3424613) (lf 7453250300183650320406) (lf 1409392645)) (node (lf 3691372583) (lf 7822320290746845429784) (lf 3691372583) (lf 3691372583)) (node (lf 15503843527) (lf 9371972926716181774420) (lf 15503843527) (lf 15503843527)) (node (lf 1941613) (lf 6124985639985762959368) (lf 1941613) (lf 1941613))) (node (node (lf 1187979) (lf 1026904287253135384) (lf 882793493264105504) (lf 1187979)) (node (lf 3288719399) (lf 8486421102795223040044) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 666609718919331852) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 7010528434717234380808) (lf 2040053) (lf 2040053))) (node (node (lf 30238650343447) (lf 1026922976333217803) (lf 7453277332776530870314) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 1008906378532306998) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101239449) (lf 137999044706330) (lf 15101239449) (lf 15101239449)) (node (lf 3227907) (lf 7010456379322219577356) (lf 3227907) (lf 3227907))) (node (node (lf 2214846487) (lf 9329000538) (lf 2214846487) (lf 2214846487)) (node (lf 12685025441) (lf 9150539933640156676168) (lf 12685025441) (lf 12685025441)) (node (lf 15369789635) (lf 1103492971191943216) (lf 15369789635) (lf 15369789635)) (node (lf 3424565) (lf 7010483405318030360596) (lf 3424565) (lf 3424565)))) (node (node (node (lf 73735) (lf 3342703) (lf 828750302701420570) (lf 73735)) (node (lf 7046832165) (lf 8412670144302153367576) (lf 7046832165) (lf 7046832165)) (node (lf 13490512009) (lf 1117019159478976602) (lf 13490512009) (lf 13490512009)) (node (lf 61030076833871) (lf 7305586267904576503816) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1140957193) (lf 900814492802809900) (lf 8781397866791225835556) (lf 1140957193)) (node (lf 12819226791) (lf 1144008871808548908) (lf 12819226791) (lf 12819226791)) (node (lf 12396644407632502292496) (lf 137998105378828) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17114783927) (lf 101164197412872) (lf 17114783927) (lf 17114783927))) (node (node (lf 18143619768341) (lf 954873077803057163) (lf 96764003221552) (lf 18143619768341)) (node (lf 11585104751532957843482) (lf 7527172404258653405242) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584816600607743361050) (lf 137999447556128) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195149) (lf 7010501415318493364236) (lf 3195149) (lf 3195149))) (node (node (lf 12819095703) (lf 1035953267949748324) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 9371972920119112007752) (lf 13624713411) (lf 13624713411)) (node (lf 1099004218327990436) (lf 1103492972131467326) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3277119) (lf 6494001592850987663380) (lf 3277119) (lf 3277119)))) (node (node (node (lf 900799099506311300) (lf 3375485) (lf 7010528444612839030810) (lf 900799099506311300)) (node (lf 837765199746654346) (lf 1116976278525526040) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 112163810721930) (lf 1117018059967381604) (lf 112163810721930) (lf 112163810721930)) (node (lf 1949932) (lf 6272613635771236352008) (lf 1949932) (lf 1949932))) (node (node (lf 792721505079361672) (lf 837769595577647158) (lf 882795693897973796) (lf 792721505079361672)) (node (lf 12550856883) (lf 7379535399074901999670) (lf 12550856883) (lf 12550856883)) (node (lf 14832804051) (lf 1130525562193559572) (lf 14832804051) (lf 14832804051)) (node (lf 2089211) (lf 8781541966586139164680) (lf 2089211) (lf 2089211))) (node (node (lf 88520954912905) (lf 112159514902604) (lf 909831583702794302) (lf 88520954912905)) (node (lf 34638576148527) (lf 9150539925943575281722) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826911) (lf 134701181108260) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 891789699013197836) (lf 3490073) (lf 3490073))) (node (node (lf 1335331) (lf 1144050653854679160) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 112157300310092) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726941383) (lf 134703462809670) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457357) (lf 8191210134026410508308) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p40314 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21c29afcd3724d634629aec1d103414d6e18693598f8a1f9443c86eca6af076c0d053559a2e4d4e9358d34901f220c407535185f60c329a7c6c70dd94d3638683c6a69712046f05349850636a29a3c3b51a694d1617d830aa687378425f8deaa67f0244380933ea683076c1d7533f850209fc01680d524914cf60e8810f03494cee0e8926ea673184c8d6526b83b249aa99bc091266b1c04999c10f03454cc617e838106b94ac607a92b0911b223c4469238a65f0bec1ae87cf111e21b4375532d9a6218c469e532b81f205cc03d5329a376325a993c4d10b3d4be626084bd25f14c963018524a6471bfc38081df065e0eba990c0f325594c7e0879282a63b0834118531b84c6350a933c0c30192499a982d305263633040d38cc6a63706c40d48ce6a6330b9498bc7090d0d4c5603481df065e056a925c18b24954bde17d92f6a5d74bac68381bd1a154c4e0a081070206339a332c0630ed21e7405e866504854c46139930f817a4a443d1530d90f21baa985c0f300f54c266d791ff1b594c1e435879aa60b332467481ad1a554c0e0bc807aa603069c678475790d61d5a97fccb123fe32ba97ec3130f714bee0308142a5f336648ff8d948f7301843dc52f7861648a41ae52f5911e1f3a979d1ff1bf54bc607680e919354bbe18592eda46e1baa975c1bf038a34aa974c7010dfe1ad435481d5076e0d141d752e79b3217c46fc475f90fa1d7a972cd2f1a7a17c48ff8d3aa3671a7438391b310c54b8e3a89238a5c337ec2918e0ca4f31a7493c883aa5bf21f43d152dd8ec621ec3ae52db80a602a2956c08f25594b6625f84c31bf11d1e3fa80bd0e8e1db296bc76701794b5605e842f0ece4b4e43587eea5a3018c0328d94a59f17c4966c3d308654b2e2f8842ea59300b4141526b812249aa963d1ff1bf94b1603d8049009633b2961c7090d054b06024807aa57f06a46a652bba57602f295cd2b901794af64358772a5771dcc4358766a5731da48f481408f7302f43b387418e821dcc0a44743817a1dac17487430f714ade0e281c91a414ad6044808b1a614ace0288230a563023c93352af90f61dba956c04701494a260309288a557057403d5269a4d21d4a954c2df254f01ac1968246a54b216c3c24d739ae6327c2248d74a54707140a052a185be0d1239dc73b0ede050a94fc06700f54a7643e8780a5370ae494cc20f05054a5e43d87eaa52b12d403281c9252702f43b387410fde10b2948c87d0ec94a3e93487949a0b34140d4808f19c14a3638687010dfe0ebc16a83caa5171ad4354806900d60d149305289820e4a1e05e8767250b1d043b98142a507076c924528180a2029293fc10d02b549f60c2807aa4f71dbc43d8752a4f3223c431423b812608ea8eec09523b949de3a1879ea4eb47fc2925273808e01ea938c891109f220c427526b8e0249aa11dc2db04fd08ce119801b047549be380926d81220682935c115034949a643d87629a0b069c0d48d0519c2499e02780a4a4cb130425e92639c0647fc70552618e021bfc06780d1075d497e38086ff24bb030c06283aea4b701ac16f9259841a091a92ac06724a902060338080a4af142409a52558e1a020403f8191031a03ec1e552538e121ac4350804b009a1782928c04d00fd493e00e924d806208c23a8c88d0ea221fe43f8706a49703e403d52498e02491e04881a4a33b1c2433f47cd8d8e46723e4c66d0e651d3e3a787cc8e930d743e787d10ea21d243dd886d0f920c2c375924584aa0c8a914d2290f9d490e10b82190d79490627c88150dda1d363a68876a44f15bc913523f82a60d1291ec6c90c321ba291dc19b036548e6363922aa46f21bc91ac8830f7948ce1808032a463477c019522f8d9e1caa3e3c88f0f8d48b64078883106148ae37b872aa453223c3dd51e1861a1efe38391e10f7d489e0f585a890cb219434e52258f1e20464398810a4471bfc36987328eff1d343bf52218d7e1b5437983b50d09487e4068819911e20623a5c74b0f960c9290ec70106de0dc4182827ca4371e3c90cc8730f7d485e17a82ef01b5485610e82dd04f9484e16c827ca42315ec32a84170949483e2d3887110e620ca906c019005e1082905c36f23ee4826049820f05b609f2903c39706dd4816291851f023d480e033920181f601ea23cc3e508f147fe04a84c707ca12028fec16b021a04ba8fdcbf70c422fc28fcc12f005a08da1b9c70106f20dca8fbc70106e547d637f91f386f61c6a8f8c0c701ae07f28f7c06d0dc211028f6c14323d71fc48f4c85b0ee9479e06680d3006547962eb91e38e0e20fc8f0c8731109477e10882130d7947762648480a3b7060409751d98cfe1a1c16b91d789a2036a8eac5790955474e25984dea3a303e40e9817303f9473e07c8067031601ea8e6c0f900ce0634230807ca397060c2a6482590f620928e4c579095d471e37f87011741471603391c381f601fa8e0c4db237f1fac8dec87b100511e604a84c708f146ee6588555196946e62b386fb08d2190c8dbc559236b1c1c40c91b3911e21fa8d8c2dd04fd46be37d864308d218e28d6c6eb0ba246ae437883d910620f28d4c7070f5a218444351a78d661a948d2c659234715e438d51a18df6159c234855ea33f158c2ad519d8dd61ca48cdc86d2333223c4465197823a067a8cac6cb0dd913be27684ef0065) (ReplayFast.packedGroup 6 0x6040d08ce7122e048c94649178302068437f87cf0e56245c1c08ce7025214b462449178e1a245c0f381810342339c395837d078a24640be81911a0e4c3464b49198e1a1cac1be891703ce0f1c0d08181260a03dc67387cf251a4d9c0b28c9683431c04048891903ba068248cc72b0f9e060448b89fd12321c341be81e7078a252467f815f261a288c0c889fa92932d1437f8b5d03ce25224fec6ff12322d745a2926b03ce49bc0ee89491a412466935870d06fa079c1e389190dfe0e044fe93571a2233cc9348d0ea6af27f493780910e1a0df40f383c70e02068c061926b19c6024400c93570362330c15280a4a6af343c12a8d2493fb27f4937535585a6091a375c6eb25831c1c4378883110127f618d809112321c0406a89fd034600b41238cef036233324fec0c301aa0c6c1c080910e1a0df40f383c712321a8435886ff0e121c040d1802d0032091c05280a719de0a946b182290252320462484170bc11e8643087a0922f1cac3e7891906fa1c3437f8917070227f41e38d2b24d6342c18d8d4b19e63524934c22505e22bea4fec18113fa4cec67349fd8dfe1f3c395838113fa1c049ae87cf0e560e0437f8d35031e4b049348c48a5831cac3e78d35031e049c94652698a560d4a48dc6a90d6605dc292491783021f3c39586ff0e02245c5ae891b168a24741c1838526ae4da4960815d03e207e40d08b4d19ce160401c8d410b3e12c42668d3f1a7603ac22680bd24d201e2960c91d03021c04960935d19cd4b0639587cf251a4da40b0935507824b0448e9360a6d34da448e870126ba325a9b4c1810f9e1cac07c818d26cf246438586a10d664a3403d804b009a494c2858b51167208a40938ceca6af24740c0872b0f9e24641be870d0e020f141e38d2b19d249ac685930d193603ec0c8933d80f64c6e00c81a2a61b040c386872b06fa0f143e786ff16ba0e141c1891b122e1bd40b08a2302820d443ba8b5b10b60bec36386ed0f4e21bc44187bd0fa20c2c1b08223044a09ca0c0c7010302024499949fb996a1bfc5ae8b45129316049428b4c83031cac1be870d129227ec1e18181078d27ee395837d12924c6c64b92c51a0e04843e789191a6a0d4498649198dfe27ec1c08918a61b1f3c37f930d16ba2d6c17d830d0f8a1f9443c889704c2096c6968cf31a5d4c363e7872b0dfe0bf41c0831f0636322c697830d19e61f1469687e504c24c3298dc70d02fe06141e249498f9e1cac1be870d1292341c946931b192e019c024807b01f603e41e3531b82c634d469583c125834c6c699528d8dfe288c1c08a80a4a3030c06792c092931f3c39586ff00d204340ad81d303c234ac6a092851a7e168c63b838116991f3e395837d0e02471c5c389490f9e4944683928d021a4b140ad81d303c235042c0928517214b16386816f02d60f12946c7cf24a2341c94685171a814a369288ce70e022e1c8e3857f0b022e4494281f9146e149c0928b7ca50b1c2c2d952518f9e1c044a6872b06fa1c3493581a10346030c0e88019021e0f1c6858ce30362330c17880a48f9f1c04585872b06361f3c928928d0e0225244a681a103460354016824719de04a4942528d8e1a1cac1be87cf24a21c044a68b0b251a063c1e3831b12921c2c35086b31a5e339c1698cf3048e34b49828129003608a407b8b7d172e029c20b850aa51b1c343808d3526ba0f12928c7cf0e021cac4a6837d0e1a49445cf83511a6a4cf41e252518e561c045858317238e1b3c920c6ed10de220c3de81210619470e272856524811d363a6881499e70b4c92c47cf8e022c2c51b872b063625241be87cf1a6a0d4c67983c1262d33ce3868d2b078e058c64b853501f6020a3e7c701129a4ccc3e78701146e25243868cef19e60d4c92883c719d20b4c0b182471922006c29a91c2a4a31c044a6935c8f9f1c0451b89490e1a1c2c35086b3024205840938b7d0a1614ac2948353078a0f0c65480fd24a11cae39587cf26be34dc380894d1b964a3467a81a10e022e1c8e381dd03a237946a9858102be2e442998a36a51b1c045c391c7021e49240ee8de50b022e440c4853106a51f3e380872b129a1f3c9ab870119ce048c0948a37250b14b45be47cfa63e34d41da93191a651cae39586a10d621bd438482fb06ba1f3c44787bb0616088411485dd16a1225e36386ea8e571cac6e588971a6a07549374897a51a076c69a472b8dfe1c0444b872b075e0b8c8ce49f584e61d2694287a48e57225c930925f076e1cac110936d03b6077c0f18d2b1a0e35043a4835326d2057c0b192c5192d1d2636786f50e91225e395936d0d9e1bd49af8d37112e36ec1e08d5324de07746f289f50e930d443a4936a93eb0d4c11080cf018607746f2936926ce058c9628caa912f0244386870105ca4d741e3481b9106206a395d36d0d9e0bf437a936f06ba1f3c3e987d9111e21cc3f287bb0f96225c18583230452094c9b889f518fe1cac9b583531b9632a492f925300f54dc637a922f0d421ac438485dd18ae16042988c6aa6df1b3c37a874985fa1d229b3d36702c2012c65553578e024d5a9b6c2fd0dea0d743e7888f0f761a8435886ff0e120c2c11082290bba32029b5c6ff1916318c2c0853318e94da637f8a8114ce16042988a6ea6cf057c0b08d53239e32aa9b2d2bd0f494d8e32d8680a6c31c049ae487190e6)) (q (ReplayFast.packedGroup 6 0x1c040ee865f122e4cd46ce491783ba49ac06b80d50dfe4d749348a67122e131425b84c124ca19ec3018dfa94cf1aa4359808b011a49d46d74917a6ba07440ee81db24d606ec02f89171b5235340738a6714f602f2533d35d01ae035435486ff0d660b3c5338db894f74dd40e8935d1a9a058c9bc4917a6ea07449358d7314f6058c48b4d73a72235cc9ba81db0376035c06a80cf0192017c38081a3005a00bc080848102821dd442d87690fe202f416382c9049237846f585e50c064b346ee53799ae64dd40dd805f26f21d9a9c8c1d124b14de64358773028d49a69ae8d7326ea07440ee81db0376017c6f28d5b1b66039c04582c726f202f43b3886b0ee649a29bcc1dd01ae0324380936126f2381a9b0c0d701aa1bfc25d84bf1bfa385c99bc6030cf535ce6b981dd0626197c6ce93911afa098470a4d738cbe035406487011ae64cd699a92851b0d4cd632f933525f24dd40e88d4b02c6076c6c893610376017c04582c7017a1d8c43d87531b4201e422b8d9aa66b00e499b8cee9c37017c01e845500f135ce06b80d501921bfc3808d73097a131426092650cf6180c9bc8df89ae74dd46b987f110b61dd499a8e1b26ba4e5c9c95399859e36e29cbcd730fde21ac3b381d10376017c04582c7017a496607380eb1ab1386e6b987ef10d61d9c18981d103b606ec02f9391273235c46a4808b058e039c05e4d73862603540678e1b272e496406b80c900be01bc6bb91ff090235d41e683df1ae610b29ccd35d2722359a9cbce1b0626035c06a80cf0192091c018848104c2382270dd35d062606544648e1b0c624e449cacd67272709846db539181aa033c92c4e1b86260354067805f048e093410685e5259a4e2c6c282611c354e2e3018d7504c238029bdc449085d4dde2f28248a6eb49ac0ee8d2126ea076c68c865f1a224d7468982c703a2342c07381bb00be022c05e876b105a21743b1887b1006035406793771a1e083412485e526f6349c3018d251a36347c22793878b4613829bdc7250cd54dde9359376a6f3120401781a2a6ef0984692465fa4d60324380865f26f64ddc9bc8cc2a6f7076c0e8934c8cbf074403793870cbe039c9788d4e8cbf4e1c9bd8195119207440ee81bb01ae035402f825704a6353c6b4865f10b64e2a9c7c4c524c94e1e06a81d104a6096c9bf937b032a23240ee81bb01ae017c9c3865f10b607449c58d5ea71b355c8ff8d54a7171dd40dd938980be058c0a353879b064e169998db6a707216c3ef53819a9a4ccc6a4537f81ce357a934c1bb0192017c380816324d205029bdc1db26f60c6c9bec25b1bd14a3e05e928f03dd4dee0e881db0e1a0f1c9359377198603243809379834649ac0e88d0b021e06c46715377a4d6094c1c28d0ea6eb12f42608d1d23fe346a942d28505054cd60ed81d11aa6058c0dd805f266a33d667a810302854cd606493349a2b36ec18d8d148cbf0b14103808b0dfe1da43ce80bd0486179432f867b24ca385a94cc6ff0e020b549a05291802602f4948873c9ad31c046b48da501264a629b9c2d70cf54cce1079332a3b701548ed5371821a4c529b7c7e30fe94db60478701053e09fa3c3c7e1105a1e1a96ed2dd01794dae1078230a6d31d9405e51bd817a13848de8762a6cf0b5c33f536181ce4cec6a5535d81261ef29abc1a9070a3342999c70101260a741404a7b82c229ea992c2f105694aa610692a8a63f352c98dc1a919994c4e0d48cc2a61b041c0a0528d80d633ca942c02d0345494e0458270a40319bc8ce4a6f81221c0498d48c984464cec46449fd85a20a0a3dec7010f7923260c088c9044601bc1a5926b0d6a1aa40c9931f06852326111926b01221c0446489fd02ca058c9998ce294cf4c9433d48c9844648040ee81db0376035c93586ff1502299c92988c914de3482464c7010446024446492698202068a464c0e714ce23243808a370dfe2a0402f82230122060418981410ede1dd443d885b0f2a1da40f78581034637940178383090202f470384b31c19494e53386ff1502356c537c581250a29ba900d26f04451f4644187d08f2f4af43cb4ce990b61e9a53dc1651a1527f69358d0b02c2245e99b8ce884474c5c1118ce7122e019c02480fb030e01ea48bcc97268e088c67381810d6a1aa437f8701122e341c1a1834906960d341e08d2b02c62a0451b8a7f05f60c343e287e510f2225c1308d2d00aa08344fdc2f10461245e1118ce7258a04344fd8d2f04a6245a4fdc181066234d24a4c80b12331f8c3b049179a5a231602a812e84470604111834b1a691cae14282e8870b023c07b82a52501088e0918385192e34d437a8701146e088c69788c51a5a4bdc1be872a918b019c114825114ea34cc9299200844723243808a371196231437f8a81070a325c69a818102420c4c198832d1a0e34dc0e5931307061dd442d87a70e5634b4111822504e634c43dec21505b20a0a395c70d0e56473c90183c6870b060469a834d02421bfc3808917150228dc4648a7f070a220c43788970c36098c130825b14f634cc6968d2f048a0bc43958230870b0bec02f818106261bd43de87d106160d741b08223044a094c1c1838504e634bc3d2833110d6341c3b99312922f05840b28d071a560cc41e087cf9a5e095c699472b82421c2c35086b300b2142c0d0c123025229820c0c72b0f9e) (q (ReplayFast.packedGroup 6 0x10bc05e83cd07a60b1c2408dae8ccb168c8de420ba62e197c10593471a6d082e06b86ff01aa19ec2f281bb0cca37a470881d503be11346af820b1a49199698b86650e76354c1e08dca8e774c5c1da81d51aa1199622780d70dfe035433d85e50376017c68b857f03c619940b181070e7647b4217473b800a1cea68bd3171a2e3794972c3b51ba5345e22780d70dfe035433d85e50376017c97281df1a2e082e083820aa5cb035c0648de30b461384403886b0fde10bc1e683d32695345e0f393170cbe07941da8d16a5b31d5c403420b80be058c0a191eb0861082610582092597192c8d952c78dfe4cda93ac2c706ae003c008819d08da09da932c031048d371e21586a90d66074c0eb8524863f1d1c21841f3897e07cc2628dc6862f0c7c18b91b29b8f130c0eb8d689b7747fc7034d8982c64c323a1d2d91c0612ec70546659bca078468c41ab8ec602f2039c66503a606ac6a580e70cbe34bc04480730376017c3a18d9d25f202f43b1887b100636846cd8d4f8b46115c27041ab83561d0c9c94a7b897a38120d5ca7b035619940e987430cbe095c129825b1abe350c6a78dc69b0b11342704d4f81ae1bfc06a867b0e161ac435487010c1a360c2d98e1123fe4ccc2d18e091b6e1554587c357170129ee33281df26f901ce06a866503a6077c0398b0f05960afc162935f1aa636a453d8dba961f035433281d303be197c6978d4b1b220b1c1608d871b124db498d41ab8cca077c0d5854f8a9e0b341678d908a9f368c1658dea83572c3c33281d303be1d0c06a80c90e0206ac6d18d611bd6385c2a78db90506083c1298d848a9f197c6a280890376017c93280bd0eca21f43d180c306ae081c13882851a0906ae587866503be1d0c32f81ab1b3a37946a0854f1b660d5c6a784bf098635a69638e069a9f153c6d982070cbe350404481bb01ae032402f80bd0eca1d9c43e886b0f461fbc13b86311c0e47fc2408dfd079a0f7c2f8937b1be5153e06a80c90e020a0c18ac20f04a635f20d5c66503a6077c38683c7098a2c3c32f81bb01ae032402f81ab119234bc18a92b51a624cb405e863123fe12043b392e51a760f341ef886b1a721fbc9bd43158cbe4ccc1298d2c83571314587866503a6077c0dd805f011202f43b3876910d6216c3f7882b03560c542a78d53063a355a2a7c4c5161e06ec02f8089017a1d9c43587ef03560c543b4885b105619940ef80d51a9e1c942a785551b5e4db40d48cd69a9f03546d48a7ba6da06a4669454f8376163a18ec7250aaa163a18ac0d701aa032402f870108ca120401883cd07be0a0c6d58d87062a4c220d5cb0f03550c562f8937a8357032406b866503be074c26281bb00be022405e876510fa1e8c3fc876910b61f7c0d58481079a47fc3b3886b0fde0c546a58d591aaa113496543158cca074c06480d703be13140dd805f011202f43b2887d0f461fe43b4885b0fbe06ac23e848323fe1d8c43d8803062a1c941ab838a862b378c6ee85a3089a136a0d5c089098a06ec37a86ff0e0229ec18a8d9124ea37842aa8631170e09cc632847308ea0d6438f81aa862b1bd437f87010e4a0d5c5c5838f174215542a9854f0c5e18a46cc831d062a46ca53dc70114f6354a677c631170d2c3e33281d324b129ee6ab83570c6215545c3466580e619920d5c64b07b20f6c0d591b28e8701cc0f086659a22096c69241f3897e130c9c6407399de1d0c0f9813b0d6a1aa41be83490cbe096c6a1825b04a6095c18d82cb0376035c06a805f0dfe1c0404480731a9e4dfc9c0820706ae2c3c1c487dd0fbe21ac42d879b0cca090c53d8d6080e7094c12b831b0596075c9c980d500e60d5c6b483c11adf369c9998d6e80e71c040398b0483e71d0c9be80d5027633bc3a192e903e54e6e0eb81e31aa54e5e3cf882d0eee05229c9c25b1c294e4610383571a2b0a1413841f384b6357a039c107011206ec37f8701161e161c2c087b9160e07cc2978a1700e62bfa3a1ccef1a96075c6ce92f901aa04ec9748d910cbe34bc04481bb0192017c3808d151b0e09fc14282f11b1203a416087429a2b035409d8cef1a964ba46c882c703ae367497c8d151b12358e1e08d8e9a2b197c69780890376030c064805f01d21d0c1428289050e33349408d6299df33bc68a9317076a363a68acd1504ae096c6e3537980aa06240975357820e050a9a4c28524cd34561da8d1504a635ba68ac65f26ae34d2677c16301ce197c0dd805f1a2a33bc12b93491a6e36ec986876f035221ec9348cd30ea601e41c2803b1ae14d260dd8d1519de058c0f380d50192017c38687010596094c12d934904fe4de49868773035221ac3ee83c707120d5c66783851acd4de632f8d42a693079c386933585e20f1a677cd150cbe058c0dd80d500be34bc6c8930d266a1dcc66681a710d633bc3ee92672692361c163937586ae0e2268ac1e70cbe058c0dd80d500be34546978d910112041c99a8ccd034e33bc93382852692361c1638357269a0e146b182030e9209c29a4d36d0542362412e8d62a66b197c0d48d2e9a2b0c6c09d92690e7600dc01d8cd31ae20e1412b8d148e77197c69b810702c6039c0dd805f00f21cec3a9527581aa032438081ff040e4d22934c1e70276197c0f28de3089a35ce2898ddc94f7179433d4a678352333a48bcdb92666361232fc0d50192) (ReplayFast.packedGroup 6 0x374a6a7cde105c64c8c6e74d058e02299e04982dd050600c426584808e3f0b746d8465f8c1a19ea1edc55500e61c2c384870106b20254265847d090200c41e683df095e0f6c2a98db105ba0a0a2a9c08901d6113494a43db8e020aec16080db050603dc6d243598e0236bc04987bd05ba082e1418d99041e07ce1298d7680e7197c0f980eb1a7e07cc075807301ae0354380820b03aa075c1ac92f307b60f642a9871f1bca381c70b835719dd1c7e2a983db03e603ac1ac92f30416075437f87010e3e2e1c5c58a670e4a4df2533c07301aa035c0f980eb06b20f64709471f841607540f980eb0aa60d5c6f1455380e607cc075935d1b610f6e1ac81f301d64bcc702820b0aaa07cc07581d71c190f669638dfa86b3371c105d25903e701cc32f80d701aa082c0f98d3b23fe4b1c98d41f38416197c039935d256a06ec06b80d500be07cc2a981d303aa075c6718dbb017a1d943b4887d10b61e043d187f91056299c9638a6723fe1bd437f8d4f0eda3414083819d06ae0d646f28de10c6247b42398c6500220f641ed85750e3e4b2c139476d9a4e1db46f54d4f9b524c246d9831d1b71299e68d8dad1bba1db6083866386ae06722a9d38b0aa6078c0f9820b0dfe1c04533876d1a9e47fc9a1835717162e1c331938e9a9f380c3a18d1589724bca3b6ca672716035406b80730416154c0f18ce303c207cc98b865f26ba4ad40dd80c300be02f43b1876510f621f43a987810f461fe43b68cff23fe3414083819d06ae354c6f0926902c647b400280789a0b346468e927523d933fe6ee83571a29154e2a9919c8edb35846f58d0506ae0a140ce800d04e11c8637f8da91a9a18bc6d98db90e4a162c0f592c514d5154e039820b1b76197c9ae92b50376035c06a805f1a9e4d8440581df0fc6338c18bc76d017907ce105865f00e64d7495a81bb01ae035406780c900be07cc0e981d503ae4e34671937f1b7602f43b2876910fa216c3c087a30ff21f7c67f926523fe4c049bd83570dea15a43908e070aa61c948e38317071d1c862b483570dea1bfc38086310aae49d4104cba104ea09dc238872104114dee69085551a394c0670b855524c549969ae937f06ae380c6fe85550e4a37e41c784810626499267fc65f00e64d7495a80d501ae082c0f981d519c606ec02f81d71b7602f43b1887b100603249638e011bfa37ec22b855509ba4c046fc4ce399c60b1c1648ddd258e37aa671d35d1b5236b49638d2483e733fc0f08ce327164dec0f98d60a6f701cc9ae820b26f602ec0cc819b262e197c95a81bb034e06a49c784b9097e4bcc68e8cfb19ae0e149338d77050a080c13893958f4a21ac3b99336a71f498c2598e12a6f74c2425f8db899c733fc0f1807326ba4e2c6718d0f9a4a4dea671ccff2716066c10593170cbe01cc9ae92b50376030c064805f017a1d943b3887d10d61e043d187f90ee6299c68a91ff19c635849cd8d5724ea18c423882750906027414280ab1991338e0cc819b03c24c5c32f807326ba4ad40dd81a703524cdc6718cc3070a343a68acd55034e06a467b8cd5070a499c68a8d7494cf01cc9ae931714ce0e149ca538b84164c5c03980d701aa1bfc33d92c71aaa06a466a8385271533fe67f919d26c34c5c039865f03ca0ed410580d701aa4b1c6e64cff80e6082c67f8dbb81ae03549cc938f1bfa4d846dd5399a58e37f425b8dfa99ff01cc9ae820b26fe077c9c682c706ae197c95a81bb00be02f43b187650ed221ec43e885b10061e8c3ef8d4f273237f470b8d5b23fe069c0d48e0719fe336c3189267050a09d29ccd38d058e0d5c2aa92630e4a0e2a6a7c20b00e6035c06a92c71bfa35547008d4f1bf54e366ee8de523fe15546f0537fa61215546d9537d8c623782105c20b23394dee6d482c91bd54d5e392858ea697035c06180c90e161c2405280ab003a014c24084a4a603120c23e462fa602353218bc6290c5e0c5a9a3c1610285343e6898cc31a1e499c68ac2031a294cde02f816302854cb6126831307114c6e039935d0cbe232497cd32d1a8947b6318847494cf01cc9ae8d4d0cbe299c6984d25858e4e6268bc313048d0dfe26184b51c25082e215931700e64d7432f80d7019201bc38586a10d621c24380820b098212ec25a8e0d1b6234fc7088e0503c6113c23e84811bc60f7c1ab84630bb637c42578b670b960e146bd420b81ae1bfc06a867b0bca01cc32f935d256a06ec064805f04160dfc6db8e11058e113405e873b0ece137443584830fde11f421783d31c110dfe10580d70dfe035433d85e50cbe01cc9ae92b50376032402f844f0e76345c6928431256a06ec06b80c90dfe1c043f787f110d6216c3b38775017a0b1c6a68d311b62074c26e8d130906041c23e81491b5e0e1c1bf85551715349602f80d7037601cc9ae865f256a035437f867b0bca082c22791ed03ae34946d951ed9a2e017c06b81bb00e64d7432f92b501aa1bfc33d85e50416113c6a68d25858e02f43b6936f1a49345e02f80d7037601cc9ae865f256a035437f867b0bca082c2278d171a4a1fbc3f8886b10b61d9c3ba80bd058e34c46d981e11a26058c9ab4d2580be10c268bc1e700be032406b81bb00e64d7432f92b501aa1bfc33d85e50416113c39d837d262e033c2bf81e5270e09846bd8dd1066233ca39dc807101621ac3f187ef0eda)))) (q (q (ReplayFast.packedGroup 6 0x15a431491b684130d5c16381c701121bd437f87010aae154493a86310411332e384868703320b1c04481c700be02f43b1887b1006082c03986ff19960b4c6828e0b09a2167c70285a11b0934160cc82c70112071c02f80bd0ece21ac3f7876510fa1e8c3c0820b24ea0dfc38f4ccb8856082c35886a90dfe332c70584d10cbf0b5c32f4ccb83320b1c04481c700be02f43b3886b0fde1d9443e87a30f02082c93a837f0e3e0b5c709471f80be1bfc1ed84330bca19ec70943db89a2384a1bfc05f07b506660e3820b01120664232871f199634141bf8d1524c5332e2329309096a36c23ded2bf199d1c7e264809509020f7c1e6803123fe0df402f87010e3e1ef468282830a9e0b4405e876710d61fbc6e48ccb08ce3652665c05f085a10cc22485f11b251c7e37f80730992167c2d0809509020f7c1e6847d090611949848dab199611243f5887b1006136c6d841998e3e066425c84bf1c09066638f82cf038e082c044805f017a1d9c43587ef03324d746d78d771b7b144c6d64d77a6ba0f4c665c05f1b620f6e226842c83331c7c16781c704161d0c0cc83db0416332c693c5131b29332e289846784ae36f21edc2cf038e0f6c044805f017a1d9c43587ef07a6119c216844d1b35119e1e9805f017a1d9c43587ef25950666049808900be02f4105870105a24ccc96d827f05060a140ff81990a2637e43b2887d0e7a1d8c43d875d0112017c6ba8cd50076119a0ccc08900be02f43b2887d0e7a332c01d82531b320f4c0cc4ccb8eca21f439e808900be35dc66583d3006e06623a1c2cf0112071c02f80bd0ece21ac3f78daf1b0e1d0c6d6852326851d0e02f92ce8e3f082c38f837d0d6a1aa43808db91c16024c3de8da326c21d0c23585230692349c18d819b16154d866dc80930f7a368c1be854f038e022402f80bd0ece21ac3f793611c06148c9808d26a6c30f4c9b0844d1c254d8602f842c922f36e404987bd1b46094c48b471f80e61bfc268859f0b424d849ae82e1258e36b49be871f1b6e1fac227887b100613846d8537da6da37e49bbc4b31bf54db625d84b51c094d869919316a6874c04689471f8dfe134402f835907a610cc21685e5089a1c7c33d53238dfe134435886a926370b5c33d85130c194c0608392c386361ee292cd3010112071c1ab92c323fe4c6c70b8dfd09860b2402f80bd0ec621ec3b3886b0fde4c8c035876910b61f7c3b2887d0f46200c1698e0d24b2371c2f28249049a07fc18982770cba0e3a92cc095079a4962991ce171bfa130c02f8d9d0be210c298dd1ff1bfa1134706530181d6383296dc2d126d94b2e2f8843288cf37cc2338198a58b378c95bc3b51ba14a5607380e901d6378c6e183b91ab149961da8dcc9b7736ec2404dc99b46095c6e4525988fe46fe24184dc9be700dc04f4dc590b61f7c1c545538782373a18ace050e161bfc38085b31aae168c5ca420ba33a082c18a809523fe132c23e84811bfa120c1e683df1be611247068553096a03ac37f867b0bca13748df8dc6862b082c18a855385ae0b846e243158416383403986ff0e02154c18a8db324b2071c95b81bd1bca356c1d783b9067237166e282571b39496637f867b0bca082c70380730e0249a46f283af24ca49646d2c4b300be0f4c6d252698dfe19ec2f284b301d6022402f82c7017a1d943b3887d10d61e043d187ef24ea371c92ccdfd258e4e4c6ce4dc780be3696226842e862b082c38080930629154e1058e071c1a033406384cf1bfa49646f285531b66371c6d292b69b8f11341058e0701d6066c044805f1b8e0af49728dc49b8f12cc6e352658626381c25980eb0112017c3f787f110d6216c3b38775017a0af41628dc51b3a0ee419c8d5b1b124dea0ccc1990025496610584cf1bfa113406380cd096603ac0cd808900be071c2a98db3058e371e05e87630eca21ec43e88030f4613742418469090a121c13a8df319b60a1496d45538e020c563de8283062a3672105c20b05c20b5c15d80d9019615541ed91ff08fa120424183cd07be154c6e0cd9b04ae370a2a9c1c90112017c07584b70aa602f46f6876308a6335e43d880309b90f6e6e082571b31082e039870b0e12335c105809507b5082e66b819b04161554039870b0e02378470293170772353c2d98d570b4624ea6a7d217076a4a2a66bc20b0aaa1aa435984cf0996353c292420b80e61c2c384820b012a132c1edc47d0902009492c420b84160b1c6e385550392066c044805f0dfe4dec70280eb096e02f43b187650ece21ec43e886b10061e8c3f7879b07b619ec2f291c71bf24b1c6cc831b040e090a1edce05096e03ac06680d319ad082e2aa820b07b6025426580250901371e034819b00e61c2c38483db058e371c04a84cb08fa120492cc0db07be12bc07b86869b8f15540e4808900be1bfc70280eb096e02f43b3886b0fde371c33d85e5238e37e49638d9904b638228e3c4b700be11342184dc78112155470280eb0392017c25b80bd0ece21ac3f7876510fa1e8c3b1887b100601a40668cd7818e133c6fc844d1b8e335c1384deb801e10b26e3c05f03fe0044103842f26ee366266bc70b0e120a1466b80a50156014c2524cd79c0a12dc38586ff0e121c042558cd7013a2ddc2c084da87b715541058d0507b64c22105c7011b5e024c3de820a9b77009406d4da5a646) (q (ReplayFast.packedGroup 6 0x1e0428d876c99c31da442d882b0eca21f43fc81c700ea0224670891699b7110c0368089038e017c05e876910b620ac3b3886b0f361d9443e878100ea1bfc1e6800f002211040ce85e506ae090c6c98917070201dc129935714d635bc0be8d208feb47fc3b2887d0ff201d404486ff0e02380c66d835717161fd46c1d1ed1bd91fd63fa83c11bb1336e8ff806d0eca21f43fc8075011201cc37f891719b61c945e68d83261211bc22d84851b55380e3b2887d0f021d8c43d88030ea6071c9624da18dfe1c046fe8e030e4a2e2c4e383571b5a360e168938499bf01d403986ff0e0202cc16b867b00da47fc9c28d8319be36846c3845706ae10ec5b14cdf838e01d4044807300be1c0416580bd0eca21f43fc92e708ae38246db846f090e0d5c66f893501ee036a973c05f017a1d8c43d880304b638546eb93870782357a6c1c1c70112017c0028d831b3a368422b8d8725ce0b1c05e53858e02024c13f938185e6036a973c07300be1d8c43d8753100601e4270938702ba16846a58df781fa07f26c1c1c70112017c16580bd0eca096c129887d1c12360c3c087a324ea4e1248cc35912323774267919c9bdb1c947034ce18e161bfc3848cdb0e4a162c26b846f18064c2496d84aa99b7381c6d9846f25b6121c66d491986b2017c03a8ded096202240e3854f017a338448c876910b620ac6fb81c70962364c9ab851b1a4133863b2887d0f461e040e3808924c6245c93a8ce09bef071c2588d9d26ae368a670c76510fa1fe425880c7019a01d4044926308de120c24284871bee338402980a6a58b01d4044805f000a003c03c819d04a60d5c6b783c1270207ac270491980ea1bfc3808dfd1b2a380c3928b8b06ae24626f6c1c70962036406680890e02132c2678df91b2a0b2c05e87630eca21ec43e875d0f021e8c3fc8ccd08de001493a8cd59b5a4b6c13f8cd5050a027a666c2cb018e03340448483090a121c6f68cd525b6014c6d6939101512c3e0e3808924ea24666d68253266635d21acc08900be10ac25a844d06b202cc2a78b0f1bca072448c4b0f88560d64059854f089a12d4044805f038e246605e876710d61fbc26947f58e1616cc03a87011c2e358448b85a3161d134e215842d08620f341e9936125ce382a1acc3591bca36440e4919d096a01d4044805f099637841e984d31b4a17b46f444d38fda1fbc43e886b0ff21d9c23780bd090e0b1466992db1b510d6625a842b0112017c0e383590a9e134c05e876710d61fbc3b2887d0f021d8c43d88030ea6071c06380cd089a12d403a808900e6017c2168431079a0014007847f00f20674241815d06ae136c48b85a103d617c40fe8d4a86b3132c0e380d9019a113425a808900be1c0431780bd058e0b2c1ac8d8707a64b6c13f842d199a0a143fa8487123237ca94ac48717f518be02f87650ece21f443587810fde082c2164629838e036406680890e0200b4080810d050606741ab862e8417071c03a8089001e0f4c0ce835706b101d603a929500ea18a4962820b24cb467438492c71bba4994343420b841646729c7c6ff0d6a1aa438082d5075e0ed428b83448417082c3148d27262d4b169629316a6870f341e993611c094c6e1709342a58b01d498d92c4a5d7065437f8701037a4bac6a9938b86720eba98dd31b05a601cc10586ff0c52167c2d0805f089a46749a1c4b50dfe19ec2f29342a6db0ee46f15361812a12029a1d2e108614c6e215862925e702cc8ce52e18fd621ec40184e09b93113402f83d3085937063808daf0cbf0bc413f462984160666268919c80eb082c039819901ba03a406f80eb1b8608241ab8cd9011e01d4233837f25e6119c1be857f0d6a1aa43808e0525c237246cd83490636349c58586311c25119e2668dfa80eb082c0cc80e701d601cc37f80750b3e16bc6ac437f80d60b4c06d40758416132403a420999b24b6c6d840b38d621aa437f865e80eb066407580df01d202cc105805f07b638146e18cd907a64b6c6d8820910fa1fb403a842c84131e043d187f90411066610580730dfe18a4264859f03320dfc2338df1262d119e10584c923fe36546e08d2708cd37068ff846524c612e46fd437f8332082c37f80730c5213242cf8709098612d4709837f1be21a1a1bfc4c91a4e37020ccc20b0dfe01cc31484c90b3e168404a848107be0f3423e848323fe066416381c70112017c05e87630ece21ec43588030fde0dfc6f692f32603114c26d4df1812a12041ef802508fa1c2416980db01ee47221bfc05f06fe10b42248df08c53082c314936d26024afa963c2e1258d4c06105862926da12cc2898dfa9a4f1ac435486ff263518a60cc82c7038e082c044805f017a1d9443e87810f461fe43148d2704124afe2898df89a4f18a40cc82c70112071c02f80bd0ec621ec401820b19964b3c7008d27257e364c6fc85231a39380637f80730b3e16841708e00a59f144c70152cb85a638061ec92c709c2115c70052bf84161bfc0398ccb0b3e16840cc82c70112071c02f80bd0eca21f43d1876310f6200c1ab857f1a4e081c13b84691b26474c6e4d2e11a3d364e0e380892601345612d8e10999713342688e028c5306641638089038e017c05e876710d61fbc3b2887d0ff21e8c3c08357041615fc37a8ccb04123414314842c9a0b113470246298f46022400883d504ee) (ReplayFast.packedGroup 6 0xebc189833907b60f661ec919c87b7022402f8db107b60b2405e876710d61dcc02f8d591b12347a1c1c199032e0044169935d00ea0e0c1ec8de319b636c43178e128707119c1c18db107b6378c66a862f8dfe1c041ab872517150f6e7098383899e37ea0ccc197256e065c00882d326ba01d4044807300be1bfc0cc83db1a1e02f43b2876710fa21ac3fc87ef1bc60e0c3318ccd0b3e37c453d8d0507a6334438f43838112017c008935d05a6065c0cc83db1a1e0e0c05e43db80be1bfc33d8db10bca378c9a18e11058e113c96a4199832e00449ae808900be06642698d0f017a378c3b2887d0ff2065c269801126ba01d40448ccb199a13241ed8cd11c09134e2688e0c8333065c008935d00ea017c0cc8d0f1bc6022402f80bd032e0e0e03a86ff0e02245c1ab8b8b0e4a384a0ccc0890dea1bfc38084cb1c0a378c6d883d3058e0d5c05e8b8717161d9431586330e4621f43c087f90c5e06720cbc01105a601ac03a80730e02134c0cc81c725d603f406d819712690666269801103320df41c192648feb168c4d84383833200442698383233a0ed42408dd287070664215801100e61bfc1698701075e0ce435486b30afe14920ccc4d300220b4c044805f0332338c05e876310f6200c1c187f52339336e9ae807500e61bfc3808cd50b3e4b3c6f88dbd06ae2e1c31892be99ab1c046fe8db31c2e47fc1ab8cef1c0d1fd69638e011bf90e0e044805f09a60044169819919c602f43b1887b10064674269801105a64d74035807500e61c0496392cb1bba36b42d183571aaa24d43fa419989a606641c1919c8cc71d9c43587ef0eca21f43fc878100224d7403a808900e6017c37f8ccd0b3e37c42168a7b001e198a666c0750112385c6d9925919a2381a1c1c44d08560044169935d09020e0c6f24481889a01cc02f86ff0b3e168498d438380ea01bc3808db324d20d5c2408e068333467422684d300220b4c9ae806b00ea0224039805f0e161c240cc83831aa603f406d808f012a334c2558de10e77121c4bf43838afe082c332419980220b4c26986ff0cf617949ae806b00ea0224039805f0e021cec07e80db012a24d44e48199070602f239dc57f089a10ac03a808900be01bc38587010b661cec1ac8d4d017a0d5c0cc8481926a2d8c23e8481080a118a39dc5a3270e26c439d44d389a60ed4666919d099e3732666cccd233933461e991ec999b1acc269801100e61bfc1698701075e0ce4354842b09a21492269c4d32339332e9ae8db3099229ee3b3886b0fde4d746bb8dae922f1da442d882b00ea4d5c48b44d380224d7403a808900be1bd437f870109a2132c267854f09a637746d68dfd1bf20d5c1638b87171602f431586330e461d9443e87810f461fe40ce92750c5f0424237454f838e07246f244d38112017c2a780bd09a618bc1638dca8c5f00449ae84d31b4d082e38581e70b4616cc105454f89a6132c226862f1b95134e26784d100220b4c03586a90d6619bc12683310a490d666a982c71a99082e37f870117023154628826d070636a20ccc76710d61fbc3b2887d0f0236946e3820b1bc1004603986b50d521bfc380819905aa0ebc1da8345002212c4269919d0166148c1ac44d3896a4e3c3b6401183324adc008819900e60ee403a870b271e16cc2698d4b1b3a168c4d88d4e89a70ee426980730dfe0ed41be80750d421aa437a854f1a9e1bcc4e489c504b61f322a7c7950a9e4b923cac3b5077235422a7c08900be0b3405e876310f6200c3ca85a303de01dc9c34011a33a06641da8dd103320ee426884d3099e0ed40088dcc89a707240de8d5a802306641da8d8f09a206641da8dd30332132c06682d5076a022400882c50a9e373c1e984d31b49153e38085ed05e209fc6db44d3876a01d404487ed10fa1fe423784871b4e4b6c6684011889a01cc37f82d50e020ebc189805f017a1d8c3b3887b10d6200c3f7879b09a6371c008824289a70ee42f693871abd0d6625880b323fe29ec7064199833234546cd410b97160674237862b0c661c8c084c575021604248d941f38bda38420ccc3590a9e07cc1ac80730dfe06642cf8d270b4235cc22692e109a52c3e3f6875d90fa1fe20f9c35903e6153e25884b5097212cc693926283e70d640f98d270a9e144c3ae491981260b4406d475d9a4e02240e3805f017a1d9c43587ef09a636546c985171a351d0e04a847c89a7017c22684d28b170d5c49a41f3838e0d64044805f099a1344264854f017a1d9c43587ef03e636546e48d9883e702240e3805f017a1d9443e87f90f461d8c43d875d0992133406c80cd00ea1c040f9844d199637e4666847308de18c40028cd483e702240e3805f017a1d9443e87f90f461e0426884cd099201d40f98df9199a2c3c23741f38112071c02f80bd0ece21ac3f7876510fa1e0403a81f306ae37ac0ce41f38112071c02f80bd0ece21ac3f789170e8617c49998da503e50d66044835912321db42c58de51b2237740e4806d233a01cc16b93851bd236a422b82c525cd1db625b84b31ad1162e0e3891906b201d4044807300be1bfc3808cdf0a9e02f43b4885b10563684036876d1b3a368c3928b8b1392162c1ab85a31b0e352c16887f581fa036a3b6d1ff0112071c02f80bd0eca21f43fc80750dfe1c043fa8cdb19c20d5c5c58d83038e022403a876510fa))) (q (ReplayFast.packedGroup 6 0x18a41388277033a11bc39186450c66042218ec011193603bc65941f380d20f6495a8011194636bc6c380630cc636e425f872102e607cc3a380bc83e736bc6dc84bf1b0e018c3b3876910d6216c3f7882b063a07cc6d9431d9b5e36e425f831d1a611d1e3ba8db08e4336bc3318db9097e361c0318d3107b24ad46a687210e8d1fd60b6807a8e4336e425f8d8700c61d9c43587ef0e4207ce2918dad07a607cc21947218ed2216c4158db9097e36cc2aa87208e8f02f40778db0863b0c746d446638022328c07d80690dfe0b5c33181730e8e02cc33d80db002e1f3e21d807c8e8f36bc6d884b31b0e018c0088ca307b24ad426884cf0e8e02f43bac0e5199e1db6023930a8e8f36bc6d683d31a6236cc2aa84b30022328c95a876510fa1fe42378485090e36ac667804d2615198e6d882d70022328c07d8d311b5e01a41ec870b1a9a03bc03a932301b616cc6d985550fe90f661ec82c7058a36421ecc6631b5101d626792d109a212c495a80bd0ec61d943b3876910f621f4435885b10061e043cd87df07b201d2314c00d040e06746cc85551b390f6626880c700d2004438683c507b20c4c3148747192d18a60638069002218a4655874782f201ec00c815a8c5305f406380690022056c00c862900f64ca21ecc70d078a133c96884d10962031c03480110e8e4dd464b8d2f1a7e35041ec8d3a8e8f133c96884d10962031c0348011195636446f18de51bba0f660bc8011040e090c2f68d5f270e32e4221808280eb1da442d882b096236bc6988db11b6635342aa85a30b1101ce26880b2802301cc937807507b201cc37f870105be0ebc19680111a691c7e94c83b506890f661ec871f00221f3a38fc075002201cc35a86a90dfe1c0416a83af076a4d4c1a2446d80be11b405e4481896212ec9638ddc88db017c3b3886b0ee6345c0a0407580ea4c5a1ecc07324dd082604587b880eb01d48ce41f39b7217c46c34075802201cc104801100e611b403a81f3002211f41ec807500e602cc036921688fb1c2c3848091011e025466384ab0e7634f21ecc06b00e6485a03ac0110d521acc26884cf08fa01d41ec8d3e88fb00442688467099e12c406980cd12620b5c039805f0e021c7c69d808b058e49ac0d280bd1a360404087876719ee21ac0b087730282246c18d8d9480eb004426884cf09961aa435980751a7a0f66935852480eb11f49ae801109a2119c25880d3019a24c416b807300be1c041ec926b034a00b4080810f049217946d280750fe20b1c42d8d1319e21dd49a343d988fa4d7400884d108ce12c406380cd126234c416383d9090612142438d39198e014c17880a888fb00442688467099612c4066893105ae01cc380847d1b321d1c69e82cb0116245a23ec01109a2119c25880cd05ae01cc380847d034a00b41418481058e198e1658d8689030f4c046844d1262017c949447d8022134423384b1126234bc16580750bda350a0f9c01100e607cc104d26f1a6d07ce008807308da24c40f9801100e611f410492c724de34ea104c01104120244697825b1a85082649881f3016647fc036847d05ae0824163808b002201cc02f8d2701b6119c3b680fd017a1d8c43d880309023664704845725cd12064988011119211a48e984dd08ae38542d18d5e88fb1bfc16b893103e619ec2f28209058e022c008805f085612d422680b30902119c05e86630ec61d9c43d886b10061fbc8e384dd1a82381c241809108f924c6008807301d611b69378d3e83e700442688467099e132c25880d3019a0824163808b00e6017c38080bd0ece21ac3b981f3123611b469f926b034a347c080810f268e33f248dc01100e6017c3808d3b24d6069468d802d0202043c67b816102820c4c9aa446d802201cc02f87010cc634f493581a51a3a0404087934719f507ce104808b058e004426884670962017c05e876510fa1cf426784cb019a11b448d8d9b03e63812236c08b00222324039805f0e0234ec6ca8df9034a081c2368101021e004c01c8cf6923700442688467099612c406680730e02198c69e8d99122f49ac0d28d1d02024b0a104c01100e608249ae926f1a611e5694b87528413082416b801100e61e54059806d08564e149848db11b0e36dc04684b30596115c289846725cd1e5610482d70022033426584d1099e1e5438f874708ce0b2c0f9420981be03ac10441f3811a12c402f80bd0ece21ac3f7866303e64b3238fc01100e61c0469d871f1b591e5600880730e0234bc38f8d868e8f004403987011a7a36bc38fd2c90349198e00888c908d20f62233c1cb039e34849358d4087b30234226805f070702f466b876280eb017c04687471b49004600880e901d6370c03a801101ce1e5203ac07300ea004407480df01d60f6435886a90dfe1c046e18de31c2608241ab862f170e2e2c70686310cba38145c291ff09920e0c30843dba53a1fb21ecc01101d6037c07480dd00ea01cc3808dc31bc6336410482d706ae023c49880db09a2133c00880eb01ce356403a870100e2246c517419980ae495a0cbc35706362c12008d31700e600441698197096206641ec8199096212ec26083838dfe38347028df10b3d066625886ff096a12e4259876d24c6167c9638df11bf1065e00882d300e6065c0cc81c726da4baa0ccc19700220b4c9ae80730dfe1c040cc83830772) (q (ReplayFast.packedGroup 6 0x1c341e2876d04e10d6616383591b6636c42aa820a8eeb0b4c25884bb27311db607d806b0eda3564070876b19b11db607d806b01de0394664876b832249ca3a3c70b0b661c040328dad1bfa37ec6aa83570b4624da39dc4cf258d09c638683c50e46153c9ae92b50d421ac43848701017a1d9443e87a30bba1cec7068db11af61554138473b8d621a8438485dd017a1da442d87df0ece21ac3f7876510fa1e8c3c0876310f6200c38585b326ba1bd439d82d326ba01ac6d98e1506ae49d499685e50c0637f4225842e8e771c042aa873b04e30d5c1018271044e2e0a39dcd4d1b6e168c9c3862318991bd63808d671afa35241ab85550de91c8e035804b24060d2c67946638022328c1ab87228cbf024c8d8455780ce012c03f45518aae15448d9462f81261c343848701253609fa2c5c0f1096e02f22a9c047239d11ae3b480bc862b05e4985407580ea4c5a0cbc04b239d05b614292ac80eb1c0403a80c901aa06ec0b68d371a7a34bc04680630596065c0f98d4526664b6c13f84bf1a5a331c1428041062a134c0728d3e862b121c69f41979a5e350c0cb933304aa34b20cbcd3d1a7e12cc06a80d70dfe19ec2f28d43016602346978011192e06ec18a80e5032e331a18acd31040e0b2c0318011192e02f412a87671a6a34b4435804b24061e6c0bc82430636341a0b6d19d02da01d406a80d70dfe19ec6f48d91002232ac18a82551ae2012c21d91c4832f011c06180cf01921c2c384819688cf004465d9329196a326c3178ca325b606a4646416d82da4672084c5550c5e0422111c7250b4631520b6c31500ea06ec06b80d501921bfc33d85e502da366428d8d1d1b820c6c08382cb00c6081c111416d80ea035406487010cbe1ad4354816d069201d418a80890186033c06480110e161c241ec846703ae154c331835708d632840238197832e029a235c1d701aa035c37f867b0186033c008846b06363254023843b00fd11ae103806301aa035c37f867b0bca06ec38587090e02162c5858b0504861294235879f00a620b43b580bd063a11748e2466383ae36c46a68d871a2612cc0778d928aa71c2c38484ab0f7a0d5c2c5855306364c7a2a9d3131a15119e35a86a902da0d2418a842b00ea079423382f12695119e38587090cc612ac23383570b160c6c6b144679b62361c667937f090e0c6c592416d80ea035406180cf01921c040e9846725b60a0c00d855300f605b49824553802232340d48c9a88cf01d40f081d3062a10ac2a984670e760d5c39180c3019e0544939473b8e1616cc37f87011b6235349bf8db30b462cfc62a83811701119e0f0870b03a6035c37f80d50cf610ac06180cf0e1212ac23383570e46054421d80828e471c2c2d980110e024ca465a8cb319361bd62d18b808b171c045858b0508d22c022a9c15900e9119e38585b31b623534667937f1b66168c94a431580ea035c9794075a33a1c0403a809305a20a0c00886a90d66119c06384d1099e0c542a98c96862b01d423384cf09a2031c380809305a20a0c00886a90d660c5465585538b161492233c70101260b44141802327090c56044846700ea024c168870104fe0a1414192db26664b44059937d018e154c2c583148cc71c2438584ab0dfe1c049bd8d1f1986121c5b78c0307022c922a9c0110aa632c22c5c02d00461ad4354858b068205ec0ad458b8046006c9814553802232846598c9f191a0b2c020848701ca134e96e809e80eb01d48ce84678aa634dc0e5846709a6341a2a9c1c7038a153c68c84d38a4601ca23ec049008e4c12111d397048501d603a919c832f129422e807e80eb1ad4354807506920044385870905ae065c1118d371a7a325c6978d071a7e019c07d831b062a133c06d808f09a611f20cbc0750aa60c54036842b099e144c16b86b50d520d243858709032e03ec06d808f0956162c6f0938d1bc61cec669458b8e020d5c47f8935129a24a49bd8469063636620cbc6b50d520d240088701194232546559329032d154e16b86b50d520d24008870b0e12328c6d48daf1b0e344c03380fb06360c5426780db011e247448684d3895611a448243158d521acc03985248213385c38585b30212384a0f9d2f9044501d603a919c83db1c9418a41098e020d5c3178b810b46358203ac1f300d2004437f82d700ea03f408480b30cf6036c291801709a607b464b44d381fa01a40b987ce83db004438093290b1632aa084c07500d2004435a86a90212325c0b983c10682042e0f6815a8213134403a855302120f046e94109899e4b44258807503e60f6495a8555021221f43b287ed104e02f408585890b4247420f6c0192655042e2aa84cf25a212c40088cb3195e0f4c33185888213155426784b100d21fe408581730212378c6ee83d308de121c3b68cd2821312c4268810882171fe43d187810aaa004437a86ff0e023284655820706ae49d4085827680eb0b5c03483d900221c2c38481ed044634f464b8d3f1a5603ec07780750166036c291808f08fa16cc6a084ab08d2168c4c041ed83da146c05941ed83e60f6495a84b109a2133c03a86290e4207b46ad80ef09a51c8670280ef1aad07b61ab831d25a21c2c2d987010aaa04245c0887d0fda05ec51781ed1aaa35641e9866389b210b2314cde301de354a084c7f90f461e042aa86f50dfe1c041ab92751716) (ReplayFast.packedGroup 6 0x58c85580f50e8d1d8e0e3805f05824c343b9886b0fba4dd23a3c15d0c511d063dc81490b0e1ddc202838e8a9f017c04587830f0a21ac42d87730f4e4c3413a816302c20a1485592b11fc910d621a854e8e77013c097454f8a9e0b2c04481c70e760d5c10382770f4621f43ed93748e7744fc331c2571d8918a60eb85af03f90e3637a838d086a44548888eb120f23da4160808b06ae03a414482750f4621f43da82c105d1134e074805f058202f42c3838a871b18a437a84d30112071c1c6911522223ac481c8f6905820d5c02f81070512198c13a438d838e022403182cb071a44fc8208357040e1c8e083872184ee198e3a087a4871b0b2c03181c701120e341ab820704ee1e94435877304ae39840838148871b40fc76280e9071a198c8a5438d820e0b2c03181c7071a0b2c2c38d928e3f141c09c46f5a256455c350c2571dcd134e2698629a0f2153e73b82572111134e2a78089038e134c0e38089059618a489f904106ae081c0838481833a120413b46298596095c314438d871a1d043ee4663859645242898d93096a451a314c1c701123b14730835726ea041c3c3819c8a9f153c83c831b2045153e04481c7086a134e88a911120723da41608357020e0a240ce8275090333a43c244358636410412b8e60880b20b43f043ef8e320f0a138d153043f095c76c414ba242042618d9042816701d435a86a9016649ac38f40b380ea04241da81f30296011c930925f00fe4674023807505aa1bfc38083af01ae032492f870b0e1202cc22e82f104e1052e084807507720ed416a86ff0e020ebc0f99305030e4942084c0750d6a1aa4084928b068a082c07d814b01260f6400d815300f5052e10580750d521ad4084834502960ee407d8480829703ec03a86a90d6a0d1494592ad00ea077c16a80fb011e036c02386b50d621acc152930b00fe087c0a58033014e10d420283ee89034a2c24044bf8fc61ff2240c31d260911f60259202863b01243fa420b83e604261da807580ea4cec3868109078d0696081815f0281042603a933b021201d40d28dcb002232ac537847c834b1c341e2810900d601d40ca820b03024d5400d802d2492030c18e810926ba01d40088cb1194606943188cba8417082c03a8a6f021211f603580fb063b064403d420b821201d40088cb1034a32ec008935d194612fc163926b192a018464d81c1011a0c7405e876910b61f7c163801119360704189838d0e4a32d40ee926e834b004464d81c1011a0b4c9ae806b01221bfc380873b0416179433d824901ae00b40d243d98e0227f2084c075267604220f9c0111951042603a81091bc20244380847d002232ac537806701f601ec0468d53032a4d7c0df926b03e60f646f18629096602f43b3886b0ee6372c0ae81bf002232ac0c28cf488fb0b449424271894a02a2084c07524d61ad435483490e1a0f14084819101f6019c0488701267907ce03080631a2104260ca818124d6024400886ff0e0232846588c9b192a018c165808d03820c6c0848cbb097e18c4651933f26664b6c1688283050a327c646802d01c20104269924908d207745a4872519690426046806300221c0416b8cb3063a12cc05e876710d61e6c084824303fe081c1418ca282130b5c00886ff0bca19ec2678cb90bda32ba03ac07526ba042469e81f30e7634ec03284bb04e24d346998d371a6a004464b80f926ba34c416392b500d6062c0cb807b1a5a006401a8047009a0a1c1118cc71a72341c07184890396134a138c1091a7a01d49ae81f30e7634ec1e984bb05c234dc69882c70022325c95a8d3f1a86112c23e82711a5511f603286ff038203bc05e87630ece21ec43588030fde10bc2f2867b09a24e1c6a0422380d6074c198815a82134c5c03a8109044609c61e080fd05a601ac35a86a904e2006c00b935504920d0c900846783a6036a138c0fd00d6063403d422380220f0465441098e1a0f1c8ce810900ea0b4c03580110dfe134439d867b0bca088c6558de10902378c3148ddd1bd203ec03283d3089610bc3f5887b1006137424282711bb5088e03a82d30dfe0424268867b0bca1cec9ae92b5038e088c6d78e050e4237e470482c700ca12d4225831e84e30134230807e844701d439d847d26ba4ad437f82d30212134433d85e5038e082c38686a10d621c241e282f10e461774111835708ce09c42a786631ab20394664466381de038466c454f81f64ab223ec4bb26ed119e3808065127a235c1138d7484e30b1c07d81c700d602f43b287670ed221f4435885b0f021e8c3f787df24ea4dd41899355003600a403f837f088610bc67f422381f61cec9ae806b1a9a36c49be8db71b5a03bc225806507a610bc3f5887b10061374243876b199d082e0088ca3063a32cc6578cb9058e12cc03283d303db112c96a410980ea4d7495a854f021237846f28555233a379425e8d5326ba1cec6f186291bba082c2d18065017a1da442d882b0b11042603a935d0212381c6d78357044607b47054223802232c407d806b0d521acc39d852502f611f403d410980ea09c4233854f26ba4ad438683c50e4604241118d5b01de12cc33141099c1a04246d846638e1616cc69287010dea088c70b8db306ae18c4101894706b34c3c13b42238e1616cc37f8555021236e41118d4c84e301d49ae866326ba0d643ba873b0e8e))))) (q (q (q (ReplayFast.packedGroup 6 0x21323f1c88f108d19363f1864c90b71f8c42f482f8fc620ba405c7e3101520b6416885c9057216c415479990b61e6239ec87d0e791fa643e87e88e0f222c383488191121c1a434c8810e0d219e443870690c72214383469d90d21a7242cc8670d391d16431869c8c9b216432640138e8a004a39fc73f00251cf639e801299430d5c0e382c70711327e08380612545326e0798047253d325e0359354992b019c99547c98dfe1f22648c093242932360499212815b023c05640a9811e02a22eec6c10bb9091e035824688f7025423d447f812a11fa127c06b049d092e035824a849301ac124424d80d60932141c093050509ee049827a84fb024c13e427f812609fa140c09305011ce637f87388e6f1bfc39b47338dfe1cca1b7c70106dd1cc637f87308e6b1bfc39a444180da11020adc06902b501f6033807c8107019c04140a7811e029a052c08f014902ae04780aa8bb71b042ed45e38d82178a2efc6c10bbd178636085e08a171b0c285407f80ce01fa379c6bf0de50dd6380837486e31c041b8436d8e020db2592c091232d067e048819e834702440d140b388ca02ca1ecc09307b12c1600892fe960305bc9b84a7b80964712537c04d239927f60088cb493eb00446594947802232c249ec011195d24de0088cac91af004465248c98022328a3d1c01119411dd60088c948ecb0044648458b8022325a18ac011195509c60088cb8817b019c25880db05c644ec25c913480f701ec05e912b212a09c485d877522ae09c485d9095037a451404481a71ffa0c540b79160862b0434034815b03c246049a48207057e018c13987a310fa1d942c5917e84e342540b58ffd04e206b47bd427184e205d48b0427183a6377c138410b80d2011c99540bd80f6042c05e88c921123dcc18a91530fd601a40e9817502b5232646488d7122e095c498ce87035238ba48bc7812155232646488d7923641e2464c16b0e76095c3fece4b035a38ba39dcf69035a3f920b5c1d300d205ac93f40bd80f602f484491530ffa42cc0d38ff102de069c39d8ff08ffb01a40e981750ff902f608580bd0f5b198c888427180d2056c00c8142843f21843d640bd821601ec10f80bd122e246c46b88c902de09c248bd0792156069c7f2816f224102f605e89171237095c73b473b821a1cea48bc20700c6022c160806906ae09dc3d1887d0eca235c464810d02b6095c0f081c705823c0c2c58f0091af069c12b8e869193095c72540bd81160b040348eb120f242ac07481c706ae069c7f2810d02b6030c0f09137017a21f43d18766817b017c3b280bd0fc3130428d912e843f042c03d87e1119205d410f48c983a601a43fec15b003204343f7414381ea023c05380a502861fe632c87f586f60ac23f7c0f5011e029c05281fd0cb215e41bd871b0d86068467c47e1821601ec75887e102ea44823f0c1d300d2056c00c8d9704ba43640a1c0f5011e029c05281fd0cb20aac8d1410b80f6042c84481431ee60c543f087eb835242ca3f0c06903a605cc0ad4315821a06b47f84143862a454a085c07b0216050a3efc1a91ed91ece32c82b08217042c3c387b30fbb096485047b38f661f3e7bb87bd835242da3d9c79f00d205e40ad92510f351e7e086879b8f3606a40d38f228f373d5c0d68fc48f0f1e1c18a908c8f0f03cc0348315063a1e1685b81a71ff1042e03481d302e6042a0a1d079028642ac3b7878183523da23b7d121062b011c0348314828701a40e9817302b6009c00c810d1fca050c0d68f68828703e46cb91d1255a029c1bd91a480f7050c03d912b22ae42548a290450ed242ec3b7877583523dea3b7d095020e0714044816d008e03cc03392ab0edd05b6079816c8edf081c15f806313e91da612890f900961d8e8e7916080f701ec8449115227e4104390c089038e0d5c08380630596081c18d872080f71cac03d876321023db412890e90ed206a4858476980961da23b1c76320463ccc821876f0ee706a4816476f832e094481a4763840e022c16087231e8a038c14482730f4621f43da82e88e931c8c1288763009641c2391c31b0396081c045806305820d5c391407b80ce41e47b481a9035a42ac7f280f9009205fc03d472b80ce03cc02384d30e92420481f92ab0e551db632c84a48e57011c07982c10e8e1dbc43d87b30ed242c4076872b25591da68e791408e931d243b490228ed7011c079806725551da618d81cb040e011c07982c10ed2419c3b6886b0ed642323b6c08b01e61e940b682728ed7018c0338773034a49f47d64769808e1d8e033924b21191d26103808b05820d5c13b87a510d61dcc02380f300ce4aac02380f300ce1d1c8218553205a069c93e8f948e8f071c031831b2619134e26990788deb01843a444d3808e03cc03392ab2072041c03081c722220d5c07982c10e921d9a0a1c1430de91206018802f0472484409b44359006137a1c6c0890901050e1c68435222a444475890792072022c1ab81c7020e1d8c0ce81432156069c7f29395009e022c160827704ea07fc1018285046243620a1c05f01160b0407a87670f4a21ac3b984d3226e1d1c0a144d38f4621f43ed876509a51d9e045808f04ee09d41018285250243623b1c35701160b043c2885b0f4e09dc13a81ff04060a1495990d88a9f041c0e380e900be0d5c04582c10a9e06743a091370ec6) (q (ReplayFast.packedGroup 6 0x4da43a384b11e66074c0b980db11460efc1b847eb858a081c045806326420a1413992df008e023c0338c9b192a07c406d84b126d2071c0e29044854f050c162820700f6245c3f58ee71c5e3a1c1ab8cb9034e09dc1538e4b0f4a0dc495e8a370e8e39840b78ed88fd70b5c162820700c633643f58f8099b30bb49904cd7838e06f485d4cd5a2fe431c3a381a7209e0c748074cd38f360d5c18e82771e661e94664d2bd0e8d32e699080a51d0e013c664491780f60bac1e08f7726423b623f5c08b1ef63e141ab81c709720d620a1c7eb20f23da403d81a9028642aa0a5c3c119420c4c0b5814a8fd701ec05e8eb1070a436413091388e7744841e0807a82870f0489040bda0f202f448b817f0e7502f603d9079028642ac05e912082db078c0b647dd879e10b205ec067110a06140d38fe480f701ec05e91528f5b0164210418b87c610920b6c2e323ad02f605e8cb900f701ec0b6818b21123dcc1db87ea831705b405e818b0f5a1f7265dc2fb06b532d623080808f5b09640d48f82831701ec0c5807b19760edc85840bda0f202f4888416d82da1eb488a8ecf04b645723d6c16d196a1eb2156c1a721610aae15682ab0e35334697a887e996b33440b68cb48f2f1c5c343418b876e419a0b6c18b008e03cc03d816d21020edc858929f030a333a37ac79725f505b602380f3057a33441038cd30aa6419c94f815d030a05e47d6816d2046040c13981bf0de9334e6688cbb04b2326c0c281a72025334605e90788317422464d818b030a42cc0d38ff0999f069c7f64ccd830a4a7a665c5231cc133260d38e4a997702f465d807a998f3ddc661c1ad1ff132ee12c90cb076e32e612c9176996b095c12c8f04996715ec38d4cb1899e32be1ee8440995b1d143dd4c9f8bda246e1e7842e8fb71b743984749821a056a331c1c50567041c97d42af85661c5c15740bd80f6198c85580bd0e911e0640c8558817b44843c0808f01e602f464d47b587ba109205ec15d01da06f415e808b02f240e40308107250e02f40f19137096e44d23a4c7491d610f8e1f183e10d791e7602882ad094602a23c3c1c903551d2613191388cc744841db807a8a9f1b742c9873084eb0c2c19187c70f75050e2a9912080f701d403d82750286422489f9157040e0b1c1ab83130a9d05fe07c817f068f012494f41438286198c1a38f6d216206a484043478cc609d415f8143040e0d1c96f87b50e92419c7a280e105120ba23a4c27500ea01ec1898207057e050c1a387a72706198c3a48ca10ed306a485d474999423dea1a3c273068e0a247a2466384ea198c128825721d245040cb8ec48e471e748f481488cc709d40a1807500f60c4c331872304a2095c838908d032e39da391c207057e0d1c3d3938304a2095c6508ee721f2012c64a466384ea050c03a807b06260cfc331909520461d2448d4663840e0afc1a387a5257a095c33187691dcd198e12b8251038e198c2698e608cc7065c3919034868f09dc139835705123dea0a1c27500ea01ec18983470cc6455c844913f1d9e0b1c1ab820704ee1e9495e825322a643c402881432166069c7f886a120821dbe086816f025d1a860b18c9e82873b3c18991572112094c878805122a636fc03a86a103a605d40a187ee8d43071c89f8357058e081c13b87a5257a134c8204663868e09d435086628287013c0a147678dca0d22350c275068e01d403d86a1040e0afc18982571cee1cae1ab854f994209dc96f87da89034af40a44347868e12048599089034e3fc464d818522a512061a3878704ea1cac12c9182868f011c03a807b239e325419fc33f0d5e0d1a13ac07500f60c4c83c912b222244541ab82c709023da414482750f4e4e0c65044d3820e0522240d0792256071c88882c706ae445403a807b0626023c2698eb10a9e40e4034876721560e240d387db1fca4b7c027810d04ee09d40ff8203050a00cc86c848101591d9e83c81c706ae03d416387670f4e4e0c1c444d3a25644543b784d288db01ac2364741839e1d02240c01d090132ae365932e995303ac9804ca5896e4e1a651c2cb1b25223e25e92cc91171bdc971488980aa47e2443c701241506960df81a4910b03ec9394883837e4cda43ec4b51b8d21ee0438df290e71bf497b486b8dfa4cc2434c0112651219602a82308f9b1bdc3e648618dee48ba42fc701240d217600891ba80f3017c03c463d8df218f231cc6f90c7118ee37c863a8c6f1be431b46358df218d22aec6fb0ab9156637d8558813f021c04f4273811609ca0cec089033910be032842e88e30234238442d80ca10b2219c065086510c603284308487018c121414980c205220a2c0610289051e0308146828301840a0446f811a11ba239c08d08e509de045827688eb023423a47278dee1c9a1adc6fd06b5157e37d855e8ab71bec2ad48538df6467a1b0c6fd06c10d7e37e835e86bb1bf41ae47298dee1ca213ac08b04e90c76034831c844705d4111484990e6219241fc87310911f2e43987ca8efb21cc3be483790e620fa3f2c88310d11e36441878c8e7f21ac39f41ab90f606aa3ecc7e50fb11f163f287c48f631f943d847938fca1e4a41ac8371069208641b8820902b20dc40a4801906e20023c8c8370f21213643088529097218442547ff90c21ffa3fbc8610fed210643088408e8b223c3a24847911e) (ReplayFast.packedGroup 6 0x7841ac917f217646042c3c4b70b4606ac401807709c10d66103806306b2146c2c384b70982462a2c3d193096a463213bc2eb04e6335c10380630e4207941ac858704ed0e362fc85ff0d7909de10382c506ae09dc3d292bd0f0a40b2139ccd7058a018c045815d04e604340ad83130a2e0e348bf90bb230212dc2d181ab0a36200c6c2917c871b0b14103872a84e7335c162820700c6022c390835706b21dcc139810702c60c6c1c6874121911dce103872119ae018c1ac87730b0f058c82784b50b0d1dce86384b50a264302390d0bb02c641122c3c51320950bae162820700c6161c1da82ea8b0f3fe40b290b685d71dcc0ae8cd70f3e0d5c1ac82eb04ee07843d3938307161c840828165071a161c86447218e42403a3cfcffd02ca42ea175c06906ae0d6413b84b10f4e4e0c650831302b6009c00c879f01ee036c17580a48ee71dcc81681651f291dce0b081631f89042603d8cdf00f605fc05e80b102120b1410383b90ee51e16083831b02911dce1e08c9522c10e2607e92b1009e0aa405381390af61b0c0d2410987720f0466383c122c200440ae8207058a0d5c13b87a72706071c1c483130212074c0ad80190fdd1c8625b901084e7413c25b905082ff02f403d817f04e63a1c73b8ed91e021c841da8ee68e4306f4103806306b212dc25a8f031dee1c84665427380f609cc058476b82ba0d1a139c76b02ba09ca3b5c76b20ce3eb40af9023211a1fac48b476b8ed61e6a3b1c15d00ce22143cd417f80f602f416282070e7605fc73b83b9192a3b9a39dc07b07823b6403d83c1211a01ec05883c10ed6331a05ec0b100f641e405e8eb100be1cec85580e702ca058c8908fe520722c0428b912b226e1f843b143e787d20f9c35e4763a15606f41ac820321b20e143b9435981160b1c1ab835884e703ec1a3414b8af21292058c07b029602c41398ec501ce42c4159c3c1228109ce058807b04e60acc3de9140856742c4667908084e702c40a582731eda03948a442738162154c8a04143876a42da058c14b016203ac07390c7029602c4075814300f506961df871a82870f048b940b18296050c03d80b11cee06941599094834b06947a280e5213902c60a5807b04e602c23a3c849103a1562139c3b9076a42dc0779172821705fc76c40b180f6050c0a5810b02421d1c3b18ed901620374090874719aa0c7413947638f7a3a1c0778f008e8f1d8c1e08ed88217050c0a580b100f6081c085879b12620d5c13b87a5257a1d1c6708ce30fd61e12085ccd3078209cc7bb810b1db109ce1038273040e3b9c73083570e8e4d9413b42739eee4c8414282730f4a4584664904299c7392c0d38e8699c340b40d38f9492633ff40d390ba82e719cc398414b829645040a59081028605cc03d825321d20e147b681a9078242c23e7c1ad03523fb40bf90b0855b117c03e4173829601ec762914121021ef47f68173035a3db20b9c7bd1fda011c8e782ac8297050c03d817302960acc49883b90f9d333625b81aa8f9f0ed43e74cc38f7e0c3a498c253076a0e1487a414b82e6052c0a1825b21411da61dd871a854f1b742c98734829705cc0a1825b04a601ec153814b22c23dec1e08768829701ec0a1817304a6096c15382c5040e0d5c13b87a5257a1d1c0a587738f361dcc49887cf0edf01543b749319ec206a485247738ee63cca0a5c143058a081c1ab82770f4e4e0c03d817304a6096c153814b0782331a153c385220d05ce0a1807b054e05cc159491783623d123dec0fb19710ace1da908c82e705cc07d80f701fa24c20b9c173076a3b620b9c17305661ef404b8ccc85670edc0bf8cc282e705cc1598917063a1e6a48bc1df05aa0b1410380630fd642dc0de891685670acc7bb8ccd8f3632e60248ccc85670ed467082c5040e32e414282730f4a4af4159904299c306f40e2902c82e733840858f7702e6473c00c931499c3075416a83b720860b141038063038a3ddc48bc0670116023c99080db050a12c498842a780f60a9c07d80f701fa24c473b42a7828601ec15390951cee337c83381a51e8a245c81181b1063a3eb248bc1a51e8a337c833891703623eb248bc31b034a3d1466f90670382245c838847d030a423248bc2c5040e0a2c13987a5257a051a0d2ccdf20ce0b141039321050a09cc3d292bd034a408c3f5908c834b018c18d81a51f5a245c8464cdf87824232153c14300f60a9c6698cd499b7158c4314cd982f211f266ac097058a081c0d4879b1d0e42ec1ab82770f4a4af43a3831d2059334e04b82c5040e06b43b18ee70ffa32561ab82770f4e4e0c0a54763992a3ff40248762992b0b14103835704ee1e9c9c183c102963fe23f5c06702f22212153c07b02860b14103808b00c60a9c3f58cd7192a3b9c7178357011e09dc3d292df257a4da43a384b11cc201a406d81e11e0612dc7804c95858a081c64a8cd31ef5325666b82c5040e022c0319321050a09cc96f9369192a42ec0d38ffd22c2245e0338916992b019c04784b101b6081c1629321050a09cc3d292bd0e8e32540f08cd5063a12dc80881a7219132561c2903504aa414a48bc18511091fae1538143058a081c04580630fd63b9c7178357038e023c13b87a525be4af49b4874709623984233c06908cd1fae0a182c5040e022c031807b00ce1fac7bd8357038e09dc3d292df257a))) (q (ReplayFast.packedGroup 6 0xbec8f04d61804e005c36181369abf16042ad474d8e9a13e26adc8ff004e03240ad853912a61b2c299852d127624bc49a856f09ca1bb4437880f025213e26acc1b1034e3d1a449c8491125355e1bd82f1079535562728cab9956218a6a9c94309ed35462b487069a9f3e9c0d88f3e9a9b069c0d48f1c9a97422c7ba81ad1fe935267ba81a92169351616c82150491350e70d927b028135061698d38852748d43f28293062134fe322826b10fe4bd41ad4d3b8436087435e4d39841a0922587c4bb07a610cc58784749a6f17c42184d3584c6449a699c1db06d2491a698c6cd0e5134be07e8d2d83aa036a695c0fd03ae036a693c2d1053a3496107827a9a43012c03e488d911a21b268fc5b90ba9347624384851e3d346e960919483d307a42164d1980aa04d268bc8351101345608181071e1d344e03092869a2301640194d0f84060a2c9294d0b81f2063403e4d07898617a42174d0581b2031c124801b00fd33f62638cfc99ff3e642898f9293df06fc95d8146939f149c2978420933b03dc054496f87220bfc1b648c38b6e174241cc5770e3504e636c86f2826704e400c8132836b34144ce81b513de20e429889ce9073341c04480870f9e06d44f7883903d633fa41cc79310721e3c408877d1a0e06d44f785ab0a7214d4461896f024a13f422981689a0b06d429589ee99ff14e44614cfd87ca110266bc793036d331e41b885093e7193c34344298c9e1c6a20fc41f003a10a24f4c053093a0f7c21049dd85f226e63e2830a930f1bdc4a1c815110124562c085630b5106d60da886f122906d60da89dd109e27a431cc6410ec50d7e407883d0b9e1a5c27b41b592862454437881b19fa273c1af8cd7130e18e432786c1036a1c6a31cc089011a34144dc841719fd06d648a886f0fa2341c0da89f30dee18e466387e49a0f15a44dc4cd78aea245443881b513e61bdc66b88629a0b022404686b30a1626e467fc73b133933f648a886f103606d44f98089011a33f466789b899fb158c4dc4cfb882e142a67cc15319ef1b942924cf58dca0d0a679c867109a18ea1f0c6b70bba176c02c83e108411ea642387a89287250c4dc4cf1882e17824a1c569128533be3e9921926a133a6361871a99c71b940a9834299c30df41b74cdf8f22220266bc64313d133562e0803299a71c5c33f4ccf8b021572665c089011a1cec664c4e5103a32ae40884f8928704840448087122a21bc3c681b6922b06d49a789f291e320c4419880f0fdf21c427c868d0dd91dae2e085bf006506d60da89b88c73022404583790fdd06d60da89cf0b2618e23a0c2ed270118e631c881f109a06d44e787410af2261c3ed808b0cb646bc4f447418ed61d044f4476b8c72207443889150e611d0631c881f109a1dac41187d90dfe0224046808b0cb61d0431e86450c821a6447889dd06c21b044a18ca186f21c6a39dc5650e75325633a80da922b1b7c3698915232a27ba31ccc95133a15cc31c89b8992b06d429389ce8ed718fc3b547cf825206da3e5c84d10cd18e60da89cf0112023439d852713390d7e044808d0ac215dc66441b58c721c143e7835f0fae20840438791011206d40f588c303ce1f4c3e592190e321c0c64a837d072e0e744a1891519420bf447882f107960d444f78cab06161b2c9224cc993721cec4ce4c958c721c1436e8089011a1cd42bf8cc886bf1f3c31c87050dba0224046835f0e6a15fc64a878b103233262ae89b8992b1c643828089010e06dc0da81e7078e04a44ce857b130e192c17888f08f9f18e43e78c9513b91f3e3e786c1194247d44784ca1994218e2663c8f1194319144f44c958c8227a231cc56f13d21be436e808d01161c1c43f87d9108e18e432d835f0e652c0638386890dd924c643f82fb25ea0d821afc08901160df41af83971285221617886828fdf250c3f5c2fb06c11f3e31f87cf0ed6211c4f486f910fd1f8616e87df841e09f23b1c08d01161d8a3e7c63f011a021c045856d130e196432a88f113d227742dc863b10ae1ec43d3c22705311e9643888508f3f4b043764785903a1dce43886ec8e830234045865b0e811dae046808b0c9e27744f487638b7218ea3a0c63913d11cee272855e8e570b6c1b493408e43023c07a80da8bff006411845878e2e1c64252455380a6029a1c7c357071d0d663a1936107be4722175c359038a0baa1acc3592042073484b43598396071c0e7902485d707240e390468567018444791eb029109de360823684e700f4224842f03d31e5403c417f808e029a0a1c021033d04260ec8115248d02f62f4866881631b74399407b83a2491a038c07b016201c488880bd1d8a0acc858816502c645047f6903f04a61dbc87440bda10202f4858815d00ce22143ef40bda10245042a987cf1ed901c605880bd00e202f4058815d00f604240a18e7720ce019c07088851e89050e08480bd016201ec0a1817f1db202f406e876b016105fe3de81e91d0d050e3b18ce282131cec084807a821719f438d41098782042a05ec0bd016205fc084814320ce427484681651f5a058c8118b01212a070428b909f058a018c0458586828704240bf80bd016201ec13982eb058a018c045827702862c048ba90b722e6070c25b851b035645ac401844d194909de28b82730287050c0b183b5208509ce17582c500c6022c66b827304ee) (q (ReplayFast.packedGroup 6 0x122c0384dcf9b0e032c1e083b50052091c46a82fd0dfa0c9409088e90ad247826e6d2190619372e2ba856912fd1d2e0478017012600a411b82b6864b34a43a58357064937262e88dc390821f026e0c90511b6361e1bd808f01260bc46c34dbf85f2048c186493585f20c32482cda102e236dc0b580cb0052241447f824719ae24d46d5c93b0ade465443787e50df2253266bc645129924d666b8d69125e36fc49a8dc1050a005c0148dab0e3615e4494809d0462089404a808f01223cd47b08f130aaa069c7b185ad1e91370600b802904ee08940948cea9b7f0a1400b802907620ef4118874b044a04a47c6831b1f9d335e142808f002e00a43618577126a36ac38d83b1077608c41128cd71b7e36e4494809d1e5e0c6c7ad4dab850a025404780170052193c328894d128208d449482271b5302742348f609b2748649a24ce59f6a06a47894905920a00a414280170462364c0658029048e024c8678ce521c209648754ce58122024c83683c119c9364e0658029048e023c0498d931b5236ac7528f6504ba44341e081a9214d36ae047809304a6370c71383c1035239fa6d4c0bf002e473c65c8d289b27024c048907304aa421a66bc093012241b467283b71b5124461c087cc920b24140b580cb0052091c1358911076a0f0466b4d5b8c3618844ef4d4f9e5a3cdc18d8f3e99af158437e891d1a9a0c940908d690af6262c325809d19ae1c1a192c08f01220c943a5491184d6241438c8715019600a41238285019224441e383af1ab637046a78865123a364c12089eb0cda1a026adc26b1a992446142808f002e00a41db891106ae356c1188dbe92230a1400b80291b5524160b58da102e2241448881f906a5370e12982511d75356e14582871ee124461db80cb0052091c4888d5b1b85244637e89111ace15bc1128dc78f7e4d126e1c285002e00a41188093044a36a2482c16b1b4205c41428db7002e00a411889051ab608946724d5b84d608946ad4db1833625fa6adc91d0d961bb4662c86f246a4d12482cd5b120a09ac6624dab9b8208c46a74cc5850a023c00b802901223314328864f131608d46d889e2920b356c0658029048e0a1404a808f0126024479c901d20e642046a5906d052241ec1da8cc520fe1944841831b090e24126adc08f012602441dd8dc31b56356c6e0c08f01220a2c1438f3a9b570ec40cd8dab1b8234a26e1c3b107760a1400b80290462353c0cd8ce51b5637061ab874a9b7f3d7c14490ee9b570a1400b802904620eec1d880cb048e02fc65c8dab121936f61358cd09b73025404784aa9aef16e42e84d65937e09ac694c0931aee34a40d481ad1f7134a66bb808f01263c5c0d38f4c99cb023c0498f5d0352428a662c017012600a438d8d6104ee33144df822504d63592662c08f0122066c6628ce5036234a26dbc0cb0192025437f83af00e936ce04780930122066c04e8d4f1e760a1c79c4db1813a089c79a47ef8ad6220443188150fdd36be322898a9b5b11a431a4dab812608946a78da906ae435474c825721dd36a687290330636433a6d0c52b06a222c46d088ff12120bec18685730f86205427c84e5121922c60918129116136866d485731b4136a60138351002e04bc0658029048e05ac06480bf1b5214c40fe4da986a222c405f8017253e369c0f58531132d369e7db8e3b1f160c6c12b8fbf076a3eea6d0cda105f20c343e18815126a368e27284f89b43009c1a88017025e032c0148247017e4a7c0b580c9011e02446d0853103fa368c29a8da7033638e40b18f9c9b4f26c44b281eb00ee38ea6d1cf891e1a06a47c54da185fa024445b830d03361eec7c48fa125ea0c6c1ae4d9d9f6e38ec12d8fca82e305ac4a98171033627126cdc5b904d63666234863a9b2f13e46cac30d1b071f1440b4d5b9e720a4483d4d4f811e024c0488f3520da0a2483741719a9e05c411288729a9f05c449180cb005202446a78247044a35226a7c2851a97005c014823082e3248c0658017005223ec1bd81710702280c1238d4b046e195c6a78d909a97023c0498091056e195c4f382291a9341ac18d901a8faf0c6c729825320350c966c9831b1f1240640d88f2c82e30dec047809310e6088411482b70cae279a0b5c0cb0192356c0b88d8302d60ebc01386dd02b614e449189c505fa15a40cd835d0fae2084192868d0da2156c4f8857f0cda1cc2192cd5b1b0605c4064802702b614e449182fd064a27120b5c0270192056c6ca808f0122352c845816b1a9136560ba816f0e95364e047809120b63e840d88f369b070df40b88d5b004e03240ad85170a72147439a8d8299a31bf466883609b230dec0478017012600a48fa8d8984ee0ada6c3c6530569361613589f89b07248c1c08a029afb219c42085ce9af7145c39a4d77811e024c0488f3920ba06c47d14d758b7a1af26b9c017005208da3e5c7cb0c6d35c63a786e89a9f1c6438a808f01264c926a6c19b137d352e04780911a9534fe37e8d3e8e97023c0488d4d1a9d0c9609d874a82e3356c01380c902b605c40be832502ee35c2192c51d0a2e356c09d890d05fa0c941be83810e6a2722192c6cb064935366a68fbf035a3d426a7cd4f20c135c60cd8d6f811e024482f8f3d03623e92192c3250dda1d3e3a788788e97066c1ae874b0fa535a60138017026d359e322891c9ac7) (ReplayFast.packedGroup 6 0x3a7e28a86f3069a3a7a768c52b1da13da606780c103f93b4636b86f3112a1b5c03680690a4a1adc035860d1ed23b440ae8021002a04d47b58f7102c2058c7e44f6b80d2019c7328f6b1d153da6768815d00da019c0108015076e0d3409a8f751df63c2c7b48f729eeb01b47b881611ffe405c805831b1ee717b44894f7180d2096c82b4f6b82be393a7b4c06900ce399418d8ee89da30574035806900ce008400a8eb5207a058409a8fe6912b14e414b8ed111a622e4378834d113e1b3c7b488950e4d3da6036806b0cb6183c460865d118d225644a88350ade169a7b2c2511da53d7e0b181651f2d3d5e036806b0cda183a7a8c44f20a93d3622790149e7f049c7284ed19c2e14e429a834d0da63cfc74fc06b00ce00540118e7f046e08c47098e9f1e0e3acc12c82f11da13a7e035806900ee24044b68241227a40ec1318163222e0f0474f4f3f8da601ac00a8023114a227c73f8f3f046e3d14709913d1e8f09044604f4580da01ac227825b22613cfe036806b00ce3be47838eb30bda188c4608f3b9c2622f2799c2591d293cc61cb8f2f86ee0f1a6e0c1231b81367603580671b393cb67f98e4304b63f7a782cd8326a13b3e17f83489d3f01ac0338e89215a096c8664e87802a008c4fd4e7f80d6019c73f8e8721b6096c74f4e8780d6019c12a82611d6539fe03580671e0e44f4129910a9c2f1b4c3794e1584ae094c8764e1380da01ac708c5bd0c1936263898d889c1b1d643f8844d085a001403c4e0b850609f417f8e0986f20dba703c04701e601f265ac04d196938168f384409c07133c2204e0185be4e2a6fec0c7018a1cbc33d4dfb87be11ea6fcc6df0e6537ce92182469be315540ce44d3838a134a6f6c0f5014913c627883ed0d7937ae16282429bd3072c0a44de581e601fa6f1c41d00aa17826f0c1fb0b65377e26583ed08f53776433884d0c69376e426881e9bb3211c3dd496f86ee25ba6e9c4650c693746091812914bd370609488ac9b7b01ac124802901b536de437883d0b9d36c638083770e3536be33686db0e6136ae36486e89b4313ac37286bc9ad3191c6b44d9b809202026cbc5b90b9d3616346868f1b2d35be36f839d0e6935a61fb861f0b9d359e2de85da8937219c3ff849a9acb158c2c08558880f101c20a80329ac33aa488e8449223d353688791210c6244a26a4c5bd19af10ec30648ff9b0e0a4a475c6d50de5236e431921906150a4e14988eb12a623fc46d8cd71b560a4c475895311fe032c014824700e2236c0b580c9011e2284494809d1e623de47b3861b0c420c6c4a289411eea193c1d78cd18cda19fa475c071052f1b5c3794293852e14c414b829300e223ec450898f013a361404780931ed50a5e14b82fd052623ac4ec89f9138a158c47d864504d627140cd8cd099730df43e4c6db0f91262e1be8732923b0e0469f490d844e175a475c52b00e2032405f8027002e14e40fe81311ade066c4754905833641f2475c0c9017e009c00b88e90a5614e40fe81311ac923563218d9a8faf00a412346f59a2e16a214bc071121a066c14b88d4852701c437a82930fad22862bc8db88faf24340cd829781260244450907c852705ac03886f505261b2c14b87d7136215dc475864b1b7236ba475c57711d636e46e548eb8dfa1e7a3ebc0cb011e024c01480910ad2066c17e86fd20fa3cf480f828f0e0e1f641ae831b048e41da14bc6f5052601c414b87d711d624142ba8db912f92416135864505fa33440cd899291d709ac32282fd011e009c00b80930ae633444758f6b035206b48578feb03f204c2475c2fd0c8a09ac2b98cd1033626c23ebc6f500e20a5c04780911b72262c04e8d4d1e790a5e03886f5052623ac2bc87d705fa09ac32285610dfa34fc3838cd106fa1ec414b8db08faf1bd4149807111d615e44c58d4d0fad23ae2b089b10336274c17e86451b791a7634e881509ed0c963258dae852701c414988eb121224340cd852d06492286135891c864b168406480bf01220c9445048eb85261bd42b786fd11d6192468d429787de0274172829691d71b2c2b786fd0f3e0254047863f0c9619146d789e3134215ec20b84ac85271bd4038856f11d6205427a86fd011e009c00b8129026e13e434686ed1e360a4c43748eb8dfa21dc44091951acd239e7de8fa503523c6a3ebc095011e024479e908d090e423a37ac071019600a4474824711aa05ac06580c9012a024c048819b20fa423480f907704820c6c479908b075e19b4849863111ed0c960fe81eb20bd05c637a81ee80e336dc0b58da102e224146e08d8711aa0bf406580bf002e00a4048824700e235a447383b1077a08c4192812119720c343dd88e925ea066c1ae8d490fae41d412e8e6c91cf0bf437e8095002e00a40488d611ba223ac47386c30e3623a40cd8db90c9e238c47b823508d241e48388251211123ae475857311d2066c17e86fd0e0e1f64435835d11fa0df41534db98ca236e26e8c095011e18fc6a784ab11c53586365856f1a3618fc6748d6111cd373e43786ec9ad30bf436586fd0e2a15846b088e70af623a4471819b1a9e1f94383886f0fb21ba4435861b11fa1a0433688f29ac304a49ad4071819600a41238d8711aa0ed41dd83c100e2373a6a7c64311ed01c631f8095011e024c04883251ac235a438d857b11d2238c0cd86431a9e)))) (q (q (ReplayFast.packedGroup 6 0x1ac03680671d5e3b3c14f8e9b04a23b32767c0c1002a0a84052489b80da019c0348e5f0206063c035806d00ce3abc0348e5f019e030401086291df60f041db81cd1d9a3b9477c82bf01e20c6c25b8ca30f7239d444d8ecf248d3e1601280150aee3f12778c6b70a153bae322879e8b5315341ebc57b09d6142a18cc31907ae01b403385a91f4a3b5a2d4c3d706323bac2d44e4d80da019c7268eed1df2114477e4e4d99fe3bcc2228f069c8f01b403586e10c1933fe2258ef08b53019c7238e4c863316a422a831907ae01b467f806d1dd640327b5c6e10a493d36148809e8b5301b41eb831922ca3bac800431987ae01b467f83d70892113c18c8189200d0c661eb8449089e3e3c803405d80ba039c0b18899119a3e1418c88d287af16a401080151f4e3dac1eb8f4d00ce39327b5c3d700ce11342258e5087af01b47b583d69fef0c5c40584de9ed73dac2d44ff580da01a435b86ab0a4939f63e283108b5301b403385a90a1239f472245a980ce3fd42d48edb089e45e22d4cff500ce11342d48e449feb01b42d48ff69fe71abc2924feb8dd23f9e91b830c86330c643e64fe581a600949b083b700e9175e6e185d69f8b15e42104fbb80ce3eec46b4fbfa5da24d27dec025002a1b0c36084249f77034c0358067004a4d847dcc0b3128d368e2b28da29f574d649a84f6b8a1206247b54fa78a1206240984fa59dbe111c76a4ecf8dca3b3a7d1c68f06193926437923512690f5e0338e492012115c80643d59f563f0c0d48f20864317dc4e543198be20b3496b92d30866003c1eb83d50f720c8418c8f998dd21d144364f918fe24b4c8f492d7000e4bea778c4471de13dfe96984329ecb16e432085d09e772334376923d0dde1b14460861f1e753d562de85dc9e873d9475b4eeb83123e3a768c4492311183e91a83108c17183c355860a9cfb3fdc2278ffa99ff33fc22a844922dd33fe8b2844f22d127f622491668b53008400a813689b301b40338e7d09b23b5c22b916e8b4b169483281ad1ea916960d881a71e85136677584531cfa110c039806d00d213640ae85a51ed23e448248163217910a636084288b4b13640ae8eeb1cfa033c06080690b5207f42d245a982ca058c67f45a580da01a481581611f8513667758e7d09ae13642d285a908ae01b40358069002a008c899904d201a063c08190c511061dc43af825304ae44148ad8231050a0a9443d8f7e8b53114c22b8e7d09ae110c039806d119a22a4377886f10ea21b441e884b233216a44fe88bc99f713ac2bd8cfa93fb461c20b854c8bef1b8470945a98bee23042d4865b0cda234c463c6c70e4d17de36485b70bee094c2e945a980da01ac37086110b6a173c32088c68b4b3bac22984571cfa135426b84d913fa01cc0c488cd11523b44377886f10ee203c41a85a50ade16a22d2c899024201b4035806900ba169427e88ad0d8615ec2849049225a3c2c8bd8f9787621c6a785c31b059627ba775ce7d00ce01b478584d509b23bac0ae8189031e3924742806700da01a472f81bf020601ac7578d1305960afc77283b51d993e560d38e749e17019c0368089028639d2775c06d1cfa019c06780c11dd607f47424eeb888601cc0368e7d00ce15340348e5f09ae3bf42288eed1f2239240af88cd1152187c20b88bc9cfb1114226844b09aa136422180d3019e01ac0338f0b12263adc7798f930b3e19fc0a1872f1cfa328c7754f93804a0054328864f08453e460c485090a993d5e36d8f569f1f008400a812e9f1b0f4c2374f89838a4a220a1c0cf02853e1602e831b0596226c4f749fd81a6033c03386ff0b3e27f27c0c86f1ef748d41854e6984524d1271cce231c7638740d48e389c473dec71181ad1cd13dee0d881a71c413dce6d38ed69d0f01b40338ed708963b7a489c06d00d2019c733844b1cbd225603680671d1a112c742407392260a5c1a880730a6a2292039c29706a2244c45c88950d7e01b40358067004200547688f0b09ae1a1c33f88a907763a1c1788073113a1c6c112857b026a370471e84571fb53cfe32785da921b19244864ed382522572768c8b909ae1944454413f826a07f409f4e4780da391c22684532001391e03680671c921114723413f80d2019c768413d827e04f49484da7889a114c8b24913930a14d448949858db20d343794913912a369c14b80691ef61134033844b1cce1114779806b1d6e1bc401280150046244c7098237084a3a8c28482511ca23b4c0af83c11d19244e0338f7b089601ac2268eb702ba008400a8f7309ae244c120852b026a3cfc483491380d2019c733806b1d6e244c4c2865106361a1c1da8eea9ef701b4035806700ee3abc77e825504b23a6c7438ecc9e1701b40338f0b2322115c77d4f0b889a112c7854da79b4e24027bbc2370cae1c6a6d3cda702ba01ac0348021002a1b5c295895d026a049c7bb8f8e9b4f0574035806900ce008400a86d70a561bcc4ae8135024e3ddc7f48e3f04c6058c7ef83c11b4d3dde0338015004609044b68e1312d208dc1148e3d04b63f6a139c3cf04e53dd66e1830a9e8f058c7a34f73921e09044e64f479e8e227a768ce9f1da2391403480671cb3057c72c4ed180d23a7c0338e829d3f3a7c0b181651f213a7e7de8161204d225644a85351d3e3b42391c72304853dc6731815f1c993dae01080150269) (q (ReplayFast.packedGroup 6 0x3e3e27e8d8306213e1e008895c9f0b085416c82829efb1b4c39a4f69821e04da7b0c2d10d0d33ce37c864119e53d7614182dd0d053d4627c8f4d8d360c32498c6fd126133ce2dc8cf29d9b1bdc759c6c70f3d383696086ee8287184c0a14d898e1e3622700c0eb1c190ace0e682b2871f0b1c1c740bd898602f24e7c641139d37c60e8819e808301047a64cff889e33fa6f2c1c91be136863618da09a6f130c69b4d2f85aa34ba667c563199d353e3288686994b03bc652488f80ca223a1e8c4b307a1347e3208d1e9997077c70049478aca332a43dc0df10f5217e1bb885e8eeb1c040d1802f24da035c9b081db00e90346380802301a20a0c01080cf24924ad403480670eea162c083806d127a00940699361128e12ec7dd806b0f460afc37f81c500ea4ba497892fd075d22ce0ee88b292e7192c6a748ed808e37923d7c1dd164906d64b981b5010e0234329864f0f5e08cc7b047af8c9e194c476476387be142a0dac1b512e6021c04586530c9e08cc4768f5c836b194c44a87af0ec6120c75980d905ba11ec1f281b49d6722543b1848304fa00c423d84cb098e06d637c863f011a022c3058ecd036925ce7598973018a194c3b184830c9e023404580ad0036014413e88ed21d13ace3b1848312e6031c23d801d0ca602b24b9c7630906194c05548ed8452089447647af8ec618fc046808701163acc32789e104560a643d7880109320fec1fb899f0a5225ca79dc08901161faa780c4d105ba036a766c5bb19e53ace32988f49d0f1abc1b6498982420c42470c20d048d1d8e32787630ca2260a3b1c6510ca618fc043808b11c208ac4c482990f521d8a742c2ff068139fe1ce8df89c9b185c11386491185391e169824c9c6b00b400c82369c63002c2164deb8d7218326dbc6bb068933a626881e30e5e167a646c2071bd5273e1fd8d1e922715a452d48d3889a38b2460d1f7053a221a45ec129177122ce08e924682ff03cc0bf48a98ad248ea2e2c5c500650f461e8848508dd22761d7889986ee47da44ac21519191fde00e812e8f3b1b8430345f785a609222c4c2c101e246f226cc05301491166969842c82e3191c2e741438d9216dc6db86e8802300440a1806900ce244c731414382860044034844d1ea100460a1817108921134227801123110c662bd850a82e30044726405d8aca139427b401182e2110c00881430632019c02e845902c213642938f691d1113660128015084a17dc035806709b216242f68eb28b13049c4cd44d980ce3c1a22cc4590a563a1c22c86f100ba05c41f8801100da01a44568531117201cc2b5857f0a4a138c27b880f106216aa22cc0110b12004402e81710a4e22e479d8877106a3d1202ec3f100220c64090844300ce057c26c85a10f3a15344668f3b0a0a21bc41e805d19f622f430f8271121a227432c837b19d1017626c831902be00443ce8f3b10ee20d443a87f7119a1684221854d0a0206fc0b883f1028601b40358069115215b42d3857f09823fd42928e470dca1b7446088d30c321bdc22c805d22791e76008852b0b13370418c44d98632057c00888b90a620c640af80111172110c0df83f10206050c0128015119a149c21288ad25f61de4417879d09b21bb4260858910de15942728f7c8f3b1b143648e1311811366008831902be233429388ad113206fc0b883f10206050c036806b0dda21bc43a886d101e1fdc8cc84d911a648ac393865b09860b3c3058d131182039c2f4845889b301b403486dd0b26149427188b30aca13da0c7c72723361bb20b8c0110632009400a817102be136445c89cf00220c640c784171b81063e18c817102be004422184d91172009400a8527084905c60a1844d002205c40a184431d0e3e140c78fbd1f263f94766418f889a22520b8cf69112900460a183191d0e00443ce8e31031e05740818895037e03bc26c81709a2f345c2d54e31831e0574081806b00ce3c047598e8909760f4c0df92fb0ef24dbc21985ed1e0d1e763ce8443004a0054718852d084138c63ce80111d0e063c18c8067093a38c471a81b11d1138d618c80111d0e063c0d888949c6300440a180671c62112c71a46a58d4a1a7c2924def846217823cece4d0023050c227844d06323a1c0c7806b1d0a3e3c7c3913d0022113473f401184ae110c224844d1bde113c00880c123121e743b4915e9f0f11342278f869f1f113422790cc9d0b050c743844f089a063c8668143089e113418c84431f1e3a147c3c1b11f0d3e3e0a1844d08920c640678021033e069c84c4f7d901e13da6f7cfbd1bdd3d162b785aa9d0f019c7a28e871db53a16012801509423a127a2c143089e11348bc4ee5837e3b3e08192fa9137073497d4143913601b40a1916f08ae45b20a1c89b02860f04036806b1d9e44cc12b915a9d9f115c7a24ecd877a1c6a716ce2d08a611548c74e2da30a115c8c341439136050c03690c508ae430a26cc5a109b1050e44d831900da01ac0d8814322623df4716838504a6440a716c06d00d644c412b915882870c6444d8457028638b2742c505084138b60d3806d2135226e033806d06323b5c44d8e8503623b3471644d98b461362766c06700da030400a80a5050a3b3c7668ec29d9f019c03680691cbe06fc081815f25f61dc496f806b1d5e033c01082c5040e494c1aa92471f293b360608015014a) (ReplayFast.packedGroup 6 0x9f44b787a51856312c61e8bf70ace422c32e904518851e9626588852166119406c896f01ae0ddc37c819f23ee1abc8a390470d961e942b4879ea08f2cd45918b3115162cdc2b3861322793d8e2488f628f4b309461687a5184d35562c08d54910b194c442503d8ad215bc6114ff3a0de11fa743d20f112d359617f83748f4b190486486130f493556864927121891e16664878499e719243f24cc9872e304439b8c0b09961d0a608c377072e1cdc74384cb0cea30449b04c0b8ca240324c3d1e31b2d1e168ff89870e2e194c328874308fe0364018827d0e2a1e142d983eb005e035c4b781f9033e056c7f940bd8456440487d90fd21ce479422582c91a0e02f4416c82d0fe51e164c387850ca211fc3a191ff01ae40f23c2c9870ca2332432786530c7e1194605904f0dee45042728785181244ec6354c0b88ca261c31f86530c9e19446aa86f91992411c853913120f244fc6b28cf3181544c6600913115b9429e66490a6a28f091c3085047a08e33247664d5588ca355281ec5392079451609384f8a003170480051418dee450456d8c5718c619247594de18f8a3782827d0b7228231946408c1f0df6139489d47858f0a413a8a0c5650ad6314289dc3fb1aa544de123860ca20f191444050c58cba1b3439350bd89ca354a83cc6410df246d2823cc590aca411a6f0c68f061533262b285710ad62fea655c12720a5261e8069139201a41e44c34c11806209f2576cc6519022bec85e86fb220d261e094857308ca32ac37b8cc91bc21d0c23f90b7130e0364018886304fa4864576896f126a30445a84cc999924312655c1290ae631946408afb0df613943248caa99931bdc89b8adb19922b9289bc22b0c922b02862cc57199231aa83cd137201a378489c90789bc30ddc04a85791bc236c42d980d901ae402c35383b9243a0db40cf90b5805a09f283cc1290df215cc2328d5520f21914431887f1022211c33f865b216a18d283cc1290ae6431489d4d5582521be42b98d550c8a218c43f9219103224d48658b5518b641e485d4d558df22bc456f86411aa944fe56e8d6515cd411e37c8c6d15de31643229046a27b08ac847513b95ae33245704de1a6c200742bc83591bc2029286fc24121bd424e88a9092a27337bc8355137a0ca1d0a89ac6af0d72181a899c21f109a0a6c8708634982304a42b98c10930f15cc4c34fcd9b2a13f2421cfcd108544c62b886f919e544be17c86d10e8944b634c863499ab178c2ee841b19a944ae32086211f79445e6e18310a22b4d9c3435111a6e61a1a3bec77d02d135d63728d74a21b08ac885cf812329441e32487bea20b04cc6755103844a0c4287cc26912dd43d63698730a1e308ac36893389823027460850ef825243ae2b99052a1d3014405650e58c421ba2870c65b05ca1a1286dc22b1cfb0be41854cf387f6190c440886319e6200441b84990516273a608c22b07f6427424c830f0ffe1a544334aeda16e304460f822b0dee2b0673e8706930f42dc0948ac115da2bec1fd8986a1b32bf48648af4a1ab1be45618c2118321914867c867109a4322866c3772011432e1158310a16719048594def806200746f750c98b76197431a50c5a03e422a860c2e50d0527764ee8706a17b2bec5ae822b01a5261e4c384fca1770ddc17f839106dd42de85b86490c8e2b0285bcaed0c96304285ac69709f142ce3228643157942c67b0827ca15f46a414c4def87da0f7c6f74bef8ae615bc2ba8beea15b014405350ab8aea2fd2852c843108a1f1440a90a5061d36ae3098daaa14f1b1c37c879ea14b1a6c27d50a38c8619046094fcd902a13f27d9cfb31f9a06a479550a18452230a42fc6af10bd42763e187c5102a1c1c34984faa1370e9484cc6df0e69425e7a684faa12b04a48294943928613f2829cd8520a5424e265867a9d0f3a1c39a4ff39fe647da847c6f90b721904846d1e30ba13e0617c8f80a1171be42dc86411bb942262de90878dc21af2650c7011941420e9a8830d05f22c22840d03b0dd941fe91b86eea0fb07ac68b4763812a00cc097876292ef00444bb47eb83361faa069c2f9061d009601280d2a0f7049c8e15079832a1cea069c0d326c141d61f693609f331be42dd86c91f31358e37e8d62a0e720544215071a6a248dc44b506f87da0f7c2ed506d843a083c2ee506ba6c24196265867e8f0b1b1c3c28d64a0bb10446b35057868641560ec8115033d414e3768f5190de48d44078f50a0a3360c27c504f9916318c37b90469f471f94431886f24323e8c37444f1899613c49b0504d8b7a410a664ccc91ac9412e29c8132a093250c27d5047a36a3592822c2470c15410e36a8606a0834864188503f8f760c2a81ec3eb005e1afc38086d70a4a13c417f815aa077183c4374d6589ca359281cc6dd02e540d627986bca0671b4c0b9502d8c16181c19c902b8d6e1492813c4f302ae33da812c6b702ae047a811c4f3023d407e32d867ea03b118c80dc54b253d405e00e8236a02b1a7c38d500d85e21a1a805c4cb0d05402635f871aa00f1fac9149344911b22343765001841e1782724ce4923293f9e17c81291fce46527ffc41b1ffb08bc2f04ff9909221427f2c1d101b53f1630c8c6893df01844f74fbd8dee1f9443788968f4b1e946d54fbb8d8e46b27d3c86f0dd13e9609483109f2b11840c94f938252))) (q (ReplayFast.packedGroup 6 0x102428552158d36156a907c649241d2cf6437886d1036466459e855aa42703bc1c1488d8d8e22327bac3f11a3f3dd468f520f8456479c431517b8afe45ea8f3c83724320c4418581210d32479c2854d778c8235da905c2f90d9e2122903c651095d47e6324864115f146ae3248641159d35de37491ab1aed47b68c887ba995b32b418747818f0220ea867c2ff219e3a126ddc0951b750d3e1a786f2a3cf0fc42ea50098ca240228f2c5b90c6d478e11491c4930f1be44c351d78456243414c91cd8f6221128e3c56b0ac62ed28e2ce7d1b8635da8e1c6fb0df22b6a8dec22b23773dd46bb51b58df61be462b51b3a46a1dea8d8c2410be946be6ed863491b708ac46d51a9a432314285bc0f9010542ce85990b6a34b1be48f189cea33f0b846f94d9585f236528cec1271f99466e2ed919780b208c2648c7011921441e37c91068e531bb48cd8728a1eb196c2bf90f4a32713243a151919032156a6cac1271b2a368a8c6c57f0c6a196c87a518b80b246269268420a30f22548c2c32d06d9460e3f288910e4d44261cb9108a3031bdc37c8c8aa2ff132423d517d8b7a45928bdc65b0e6145de339867e99af1b8466b517585c2091a8b9c2f923c145ae1079130a2cf16f42ef516588761e728b0c57f0e69457e3278f54a2bb193c2ee44f78dba43f224ac4e508d20fd426b84f7092a1ffc409515ba41e1bb25facbf50c96190c5674bf597ea191455b515982a61d9a8abc96f112a3dee1c88f7aa2a7006c01884209aeb1b046ba4c6b8df231aa43cc8790f8a0c2c34a868f0f3d357e2728d5e98133024321864515753026604864b15c9452e30d86251775452636586c9166d451e3678728a283089446d513f85f21b2c191513d8022229289dc56b09f944e6182836c96b31b1c36586c916b10dbe1b7837101260c12899c09101260dc2182c305060e00ca884c37106de024c357910890bf217c87e4b018df61be4631487990f22c02898c2d104f944261cb921d06e2440616e873299230db464886bca1fb0e5c39a50fb8f8a15b438350f1882e37ea85ec6c726b5417682e86430c8a2b1282ecafb0c96307a7a6cf4d0ab5411e82386430c8a2b0a823caf90c9630727bdc6e51d093d8e112830a9b9b195482e4c6b8dee1bec6324c51844a39f2608c6fb21792ffe86a81b8969b048c1884aed8a56322a4eec3df08fd1e160ca90ba8ec73734344869526b5184644b80bda35a21bc34c8f7a81531a3c7ba40258f0a00943b190470e86132c442904708fe0f7c1e6801d00621d0c26580c701b247fc30887850f4a02a411c827d13ba3044576852b01792bb62958c74817b2ffc85b8c6315f231fc60e8c8b0df608ac05e85811ec644224eed0470c2211fc3d290b700621d0c06c827d07be0fac2658785182225bc4ee8bff15da0484853850a95db2bb437b8dcc93bb42dc6288ae518d630245a686fb0456159c4ee4bff8ada158c5ff50d983d606ca86ac78f0f2648643838695061940ee32785e2a073370c46150338c9243c280ec701206518463c2852b0c21355616986808c231e1401286110ec715dc29f906f08fe00c4017801d07d61d8a308d0470e8640e4823874309962214823903b08fe00bc3a180d7033e314c3d290a30062036413e83ed099647fc232837712de18446aa86f910ce4354426901d21b143c611589dc9aab31646418c6d15de355463d50e798b2158c6364c538ade15a462950d780ee05a2867c89506d9184686486af0c22451c44a82df06e143268fb836f05b609f281dc0250f0a41bc23f8031005e00741f5903b0aee16cc0fc8762a1172d2c2b18b40a07741bc7f987430996221423f803101b209f41ef83ed07d600bc06b837723fe067c85d91f705ee1abc8a3903b0996221484590a78e2a19fa845d06f21661be4285812123c140ee8598c050b7240ea837c6c30ca215ec6d8504f89ae169a821c64515ad40ee2b4856f15aa2cfc8788c4ea0670bfc6d0501d8df2219c2dc809d045644ca6f7c121126937363cf88630d1e3732670c6ed044240ea664c64f1acd312636386c9183531062968a76980b15bc2ba8c049873016402a850a8f0b411c3c24b3da4720654670478588fe30e43c287a58c9e37ba3c2c7850f4a2fd461c8acf0c9630a42b3847f07da0fac37d8c3b04562cf4623904f13ba2ce259ec7a50f0a30e45678bf50c9630a42b386fb167930e63a184cb11092cf643188711b5631046d78ecd18911e9659e8cc90f492cf660587a58f4a1e143a1847f099600c400e9079110a08e48ff874308fe00bc1f583df09960fb4821904f01b200c412780c7003a4074442837720f241bc81980d7012a119459e8c3917e6429c1be819f243930e684590c91872188c5dd50c98df2433a5f9cc270ace2fca59ecc3f17f22b4c59e8bc1188a0fdc115824121ad422e37c908b219e30e489e8acca14f197486492711a61422e61f913d15a541e6327867ea0df190c3208bf0a09f1afc38082ff0db21af23d2c7a50c9e3fcc6059138a003400413e4d558c8a35527f9c64f1fe51e963d2904798163326664802523fe025462584cb26c200c401783ed208e0ddc06a839305ba067c1b850478ca219ec13e896f0d0e0bd464b90470d5e1832823c37701b6411613e839506d9312e328867e8f4b33243c291ff08ca1d0c23f80d9099600c401783ed110a) (q (ReplayFast.packedGroup 6 0x418e831825f04aa444a831d0ed04b2434a7a9c5730fc93d067a081ad034e3d4a7a0cf410362418a7a7cf4f1e293e867d481a91f813d3e7d081a91f6d3cf67a781a71e79417e0d6905e9f633f2c79481a91f614d2e1148225151d4d264f3822b11f51f5e3eb80daa66b0934124833324854c7669d827a9df73bec2aa8ef69fbb0b2c1638fdca51f0b04947502183824082968c03700f148ae04e8a149f1700647c5516185fa0d727c5c02f08453d5e0af8f1a9da7012c11b82310cae176a10ac21505b2091a416c2611c7d19a62f48433105a19a22d3c4c50972169a193c06100c60c9a3fac6530fe902f6170824c815302f434580a8817b02f43744e8d887a4a1c91f4e37896613722e1c5c31586186c3108625157e2af45538e1388761b842de8cc91c26457a2e1c52b0a6a170a709c415263a18322e1caa70c3a188c55f92d1157910f62e1843d0c19224e449922a9a6315ec2574d1f8aea3ef24ffc37b266927b602c92c893b731fc3238c1c93ab073476749d189760f4c21649cd83a605d40fe4149839a05224e5c65323e926b61be9160932b08a468f49578eb201e248fc56b20a5241e094893491bb0be4912489f85f60d721ebc2fd0645050e44f81430dae14a44bb4143913e1b8400881430a5225b20a1c6e5113e0044362852912020be40a188dd24820f5a46ec89f0dca1b740088529120225ec19089570ada241c46e891f0c7e403248fc89f0dca1b742948011064225ec480856d0dee346a483c6f70c96346a0a1c0110dba14a44bd86f70dca2404190869f0286255c2b68d1b12ae18fc325900d11b9050e1f8801101a2105c2bd89690286192431f91f311b9227e36e86e10dca1b5c44f89ed123e0c844ff89a3019e0304036806b00d2008400a89770a6e233409a812703fa24d40f587bb1f163f0c7db91990be20c6c698489f86421b9400889951202241c29b856b1956227a4cac6c50dda21bc91a8011126a370429b8ed292cf15cc27e493982c2057c74649118d721aac1a2432186422754008853512cd243e03480671f36096c71b474d8e9a1ba245cc65b11090c8619089cd0d9200444b38529132a14dc45c907b13590c8648786210641243e036806b0c163d5c32d89db13a2225c3e6886f06fa213c9a3890f122224e41bb86e100d601b4305865b0c1a384c35c89cb06da09a48f2534780da01ac03492f38dc64bcc9a1c6b906914d0677885e0a67b193c2098d66a5c71d0c32883589c170b7469d8e0aa4a7180c9424e01896a38021c7c1c7071d3b960af8ee4a453190492951e58c82479281ec57b24513ffe2b9903c9b2f19647ff4cf18c82365a071c65519e101060718040a5731bdc971413d80c204f2785c0631e153e4603092b8895301847c844a789521c54253533b88a600f403c41e982c6380422691e91106003c00181e8a67302247c45231809648c299bc5930b654cce2b38862a6634834098532f809201f233cc6db0cf21cca996c64f19a14cae0949350a477485c91d87170d054ca62cc85b2a64b22a490d9350a2031ccc16e910106e2046c0cf532383f60e8298fc2fb244b048c9ad4c958ce6325227cc56909ca049427c922511514c6e16b8d2a87430e841cf80daa63307ec1e35111a22219fa430c58110c14c564b78391053a0f1a989c04d010112b6047809509594c460ab8344a61f1aec67a530d887e19bc3ce530b8ce21a12984c2e10d014c1635686af023d4c0e2df840d0bb54c062b2857112fd4bfe2f185dd0b7e1082608c56518214bf61dc8074a5f31ae43558342a5ef180435e52f38dc61832978c47f00e918267c292f10c1141b68368282a5e319c414142ed8b82457215bc2b705720bb414152eb84d624c274fc26b05293a0e87b8f790516450a72cce9f1d06396472252e98c4a3832973c26b252a37666ec8636a5cb105c25752e38dfa1be45d04b738c9619145b950358dc240d296ec091012647da96dd27d0d094b2604a92c891af4c6446b52d584d60d6a968c64f1992462c7aa52cf80b2176a8cdc6b90422466a966d0bb06a54b2e0ec811502b517fe01685fea5930f7c01952c7848230c2962c00703554b0e17882b8a57f49f434152bb85e20ac41e392b785b60a0a95ad36100e94ace1f5847aa55b089487152ab82a648fc67a92a385be092294dc2e30cf54a662668440a5274a4c57e526f8dc64a1c35e4be58c362f9270ad26f1d2e38548695295844a4d12949cc8b04d62e8a948c44b08ae3b5a945c6e520694a265ac879ea50f0c049435233a04e48cc6d0432b86561af293ec0c5018e19ea937d27d24dd4a1e1818032a50b0b8412447298d8e1ca20c7c6c7031d4a0626b85aaa4ff30342348c54892b190c24a527d84ba094475452759dbe455412b9126a4e71b9427983030d7948fe372923ea4e3054c19f4cf999f21532937d1131c2a3b2a935c15919ed044e08881130d79498e931911304b63b2a934ccc5112d49962ca81590a49498e12c82631d5111de8ea835908ee4772930c3f9130d497e27285652321496637086088c2308ac308525784562bd2929c5b90c6936ee2658dbaa4a30e94153524b87f6492a926c5931b5d46468c8887ea4970fe45d852498b2e1cda880c3a722020db2922c5bb0c6d48ee90b83caa45f18d46ed855c815302a42e845c58dc21af42e185c4a453194420784a4a43b) (ReplayFast.packedGroup 6 0x18c433440e181c217b44ef89f10a6a04f2070c0cb0052093c070810513e104f63118970820b00ac00b85350a5625c421284471d5903860658029049e024473680c9004e04f472a815b01c2041471f816f1d5103860658029049e04f472a816b06aa024473680951d6207b43978eb50aaa072407041ed804e03240658029049e04f472a816b06aa056c0488e6d002e3aac74d81c70472038474881ed0a964d2209ec0cb0052093c38e813d1d6a1cbc0498ea5012239b47558357058e071408380951d621c7407081ed088627446e287f083db00ac00b81ed0c2a111c4f3826f1d5907b64bc89030a7214ac4538d9512c1038604a8eb107a612ec0488e6d0056005c0ce87830f124b4c25f80e0827b024473681c5012a3ac41e984bb0056005c2aa858f1052209c969875d01c310b42378443088e120c2118eac81333a943188eb8810b032c06480930122389c04280990d5e1b8c44e409981c2026409d902b010a032c014860d26ca18340428e271dfe1bcc71380e113ce280c4e2862312f23bec4ec85811db9026604c80e19c4e226406680c90056005c2cf80e10a4e14bc2128cff12f1026604280950126024404c8e6f1d8a395c764855503d9026604c8e27010a07b40648095004e04f478182eb02b614e450185810a662762175c095065e3b6209ece27010a226409e81ed8192009c0f6815b0a7227120f6c6e3065e1bcc4e2413d87a612ec2f280cb0192024c01480910dc210cc3f99277027a227435c9136827b0c4c19c8c8d1cda155475a409991320264732409b8a12109204cc0951cc20f4c0488e53098215542f2809b08ea11bc241809926ad026e2608f7f0ff5026604a8e61011e387c01580170906122472e84230a82109a042ce270bca226404a808f010a024c0488e6b130a23ac09e809b01c20bac04c8e1f1cae399473082c709820f4c731806501ca07b2136d2d3085d038606680c90a62167a04cc98511d604f404d81cb0bca019404a808f010a009c049809101323c0c7198e7b1d9212ec1ab82c704da1fb496992df25ae343c0708ea1035a3a2c8ed8e4e84db025478183d3097610ca04cc5e5012a00ac00b80930122130404c8e771d8a0d5c163826d086610c41e784431dde09be295842484db024404a8e77020e024c762808f1c5e1fb43f892df23d2343c44d8e9d0ffa057444440998bca023c048888f0fda4a7413680991c420d5c0838de484db223c3f8882b23d213040e58093012239bc083855509a60f6c1c0858e8133179444792d30982072c032808501220b1c04c92d701ca39e204dc5e5012a023c0428093012238ac7738e731d7e026c72d80991dd104f6064802702fa056a04dc0951dce023c715802b002e026c2a3853d084a33fc77184a70912256204dc0cd0192167a04cc1c5020e0f4c25d85550566223c58787ed0fe24a743ae91e91bca11bc97d826d04de026404d813c9d2739d447f4e6b9c4e280c4f38017012600a40488ebb1aca254c11b82291d3239ac1ab8e929d77279c00b8029124639d44a98237070208a474c4e758126024473a4e279c4e1f2274dc09301220de41b84e7586ee0dc2713ce271c2e27e404a80931d7a3b6433686311dc10f6e04980911cde3b2444783db1bc9389e33680cb00524a9c30542919c4e3a4c1488eba91333a6c44c8e750cda3bda73ace7513f13bfe06580c901260244196889c9def024c76180951dee3bfc31889f89ceb025477b8e7511424d5a44cc6d50de6261436a80cb012600a404882470c1a1ae444c8070a6af263c23489c49df700ac00b88a126ae118a73ac0cd0192167c0488e75012a3bec4e24eaf9dfe17ac7574e9b8196005c01482491d5e095411b8e9aa743024c76180951dee3bfc31889f9209a27aa66ac65519a90c26018802f06114e7e32a85da9de315ec20b8ef101c54e7637c86430aea1f928f1c64123c54e66382935b8c424d6a5c0c5690ade2e027fec657083a3ff28e6c56f0fc9383e65b93991c1d0a6e324829b239a175250ec12914394e6e1cb839d11fd4e662268dfe9b131a9c38980290126005c04792dd1b120a4a0a2c10302894e5e36592ed1cf94e5624e8552a72708a41128ae0a7231a6418552c18252298a3cac79513a149e69608daa9f4f19247d345cfa4f2173a8e0c4b5238227429c7c1cb1d9d4cee075933a930f19044c3538d992a153a0b9c59b02e54e2e06b870f23b14e1e1158a76a70b056c016824ea70343cc33f537f824e29f2338c6710d014df63718348a45f190c2348567245d4dee17d937784d60d829bac22924d146c636891b0a6e702f47238680a6e307446fb485f83ae074442f536d86d61ebc64847e385f21b441208f630bea1f8c3dd53698ae647829b3c2271ec9262e32d898a9f4f08ac054435f86be3e9a9b2c335048d4d7e289860aa6bb0e743e4535b845202a298dc6570bb9446607c81fca1e7134498d50dd8dba167439a474f87021b2c30d83d70e9e225a1ebc24107ad3d0e86e8f431d45437686e825704a643ca86ed0dd04ba44629abc4270a76108a72fc05f00c2019472f46118d8e192430853558b02231a9a6d2b507be01d23c0c56509ca16e41fd817108d21e0282fc38105fa0d6a79ed34d20be3cf29a9c6550bc54d360d88f3c9e6f06c40d38f36a2ab07040778316a1db0b741415063a0c643dc8aa8251224d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26fc37c864307b611d61108ac087b7193c00f915f0bc626ec2098760810b007c0428475136a0f6c312896488eb188400f40e1803e0254256903d136a187c4b24085810a14b4147408592fe03840f3808f132602140948d8711d211d404e87d7197e337a3ebc09d025206e2070c01f01c21e6e31089b481c30a3c29689bf091603844c947618c322592070c12901c119360949368895b1954256462b89ca45122e4c26b012a023c0498091013a3db479c8469033625322a5c5730aea15bc4be88a1132d0a3e147848b8ade15a46e588a113610a3e2a5801f012a009c00b87fd025e18ac147879b0ca212b481e88bf0c3e229a147c7fd0a4e048c00f8017004e04bc2a5862b1a5202fc04787d713a607ac3b18f11051e122c2e4864d0ec221ec94f8e3a8b93005c01485c70b9208dc7da47d782461fcc00f479b916e22ac23488ca8c57025404780910f361f5c48b906681c31f5c694864f019a032c04780910df218c431588811f66478443188150d360bec17c9219062208848af85e30cf60fc427d892f01c224223fec01f0a9622c43fe905313411ff600b8027026a22c43f9c7d71a5218ac3b147d7812a023c048879b1f591e260918762895b15ec20b84ac8cd32134896454b819202fc2a581fc8c6718cc4c0856312fd18ce2b3856d136116b600f86210c3623bc8af88f28a97152c00f85ad0c4a007c310896a8b5b152c00b85ad017e4a7c21d8efa8b5b356c00f454b819a005c014864f1b0e16b4149854b04623d5488845ad9cea0ee4343454b8c9e1b0437f8d6f0b5a06944f94475864a25cc2e14085a602264c2b3897c803f007c04289c4846b15fc6b74085803e08d4468847513b207ac06480bf03fa02142a588d1004e005c048812f02463e722a5c8d113b207ac06480bf03fa152c01380170aaa04bc09185131f91152e04a808f004e005c0489067025e1e6a11ac52d04690dbe2bd8db8846b007c23a8085134e08d41b7854b010a03340158633003e02141ed843b13ce185c4f846339b5e11022a5c9f90056009c00b80290a9614dc702454b931e27644e2856b092a152a24bc4690c8646bc2ac43db812a023c20884a686df144c0424235803e11d44fc89d91406269c06680c9138a167c2c084e5046a46e44c74235934e13942c086f7012a0244328823506de0f6c4a9819b213e18ac92f43db8dee269c04a8027002e024c048809906e247dc09b892306fa0bdc09486cf112618cc808436f811e009c00b8093012242147b781ad026e3fba11ac4e5012a023c38c91b90956263a00fc0850056009c00b8029003e14d4702407184b6098c7ef401f8056125c065801f017e009c00b80290122261429c88eb07b601fc123807106de14ac1da8135046a22c411883a51c7a097c72144978876021223ac5311142263c24b84748c170ddc96e44978ace271223ac4751b0e23ec450898f13f2021421d8979138a11a4321809d220e200424b8451093116961ce82a68a9710ec4bc4475805202140158017004e14bc70243db86f60ddc1494275889e38b2042c08507b609d2237cce51f3d108e7a49059035a3ed21edc98511fe007c06480cd017e032c4c287d7002e024c01480911cea0e5c44e86af0de60ed411a8231074b096c131826121a108d60478017012600a41578235046d09d6042826104b60e944a98091217639d41cb892306fa280c17c86cf04e90e964fc808504c2098c6c388fb06e7191474f8d930f55026617f92dc810b02644c28084865f06b47a54085810a27c44fc80290196092404c80bf002e024c04890bb1b0e254c47d826b074a4a7c1a588fb002e024c014823125590216042813da2be005c0148d87046102660428099027a23fc0148e75192e0cba09ec099010a04f41b943a59d8617b47524373802e024c01480910c9e3a4c47f83b323ee07b611886b90bb904f604c813d0126024447f8e9b072e0dcc1da81ed0d5e1bcc4f8413d9b0e02fc00b807f253e3a4c1ed88fe8133021409e83a5084602621eac5a507a9108e47f8235017e005c03f929f07b700a400b82310196093c06683970a964a6c49189f911f6280c4f882250cba437a04cc13d11fe0e5c04c4235811e024c32b823481330e9409e8085019a032c064808f0126024444e929b03da1abc9d089f101321bcc1db82591c5239c40d48e80874b04f404280cb0052091c197c0cb0192024c0488e11065e1b6c44e429185220e9471282871c510e96144828b1d2904f609e808483db032c066867b0052093c75785ed013104f604780931cea0a4c32b837b0569021604281ed027908d61bc82b4827b08d44f3861713e2033406580c9003e02fc04980910fae182c336813d065f1abc6f542eb9e26172c78f426f92aa27244c88db311f907b604281ed046b02fc00b901b00fd07b604289e7017e005c049802901224a7c4fc90bb1b0e0d2c4a9823511f6089c0e4c26b21c505be0d6830e81c3024c04883a51ac90216070808502de26144f8416f81c2185c4c289e6820b3ccc74840e1810a226407080990bda27c4082816b8196033433d40998196033433d8098827b22747494099819600a412780951d62024c04c40e1819600a412780950126038409e8eb10133026475c85e913d504f62f689f1020b17b404a802b002e024c29a852b12e210942238ec11dde3bd416284bb07a6) (q (ReplayFast.packedGroup 6 0x41c78a806303a63c4407781df1e3a0b2c0f08f270886199228fc44308c23ca464f8f1e871f030c04140ed9e4a086478880ef096a041c78a80630376030c0f48e1d071e3c740ed8f0f0112147c335933925ae4b4c218844301d919ae28f8f2504323c441c78f1d03c63c9c2d184b501de041c78a82bf1e3219ac22192e1086119ae79282191e2212d407781e91302387228fc10712f23c521c7cf2504323c4425a80ef020e3c54165897900110866083872281db057404140e981da03a410bcf11032e38720f2c9451e39041e06180d503ca3c3410b81070432091c00d817982f24a7a10cc1e5132d085e0f28f0d018603540ae82171c3a4a7c00d8953048d085e0f28f0d01aa3c6c236833111c1079606a82170626147c70e810703ca058c03b8f2b1e2211b40e881d7041a34e468a8f2724a61794790814909820e3a10bc0c301aa091c00d820d042e057494f846d1c39085e06a8247042e08646608cbd0a320354123801b0186041c03f8443032e3c4410a8f17011609342f281bb1e423c9407784b508621f5c3f882c723d23c7497d81db1a29147e28f80c3048a04ec79480351e32097c78d8f130096264a28fc0c301aa0924126801b253e0d2c78d41079e52387406a826104c63c4c78d8f1911c20cc41968f0d020e239a236ccbf1e250e3e3bc936f086107967948f1b0cb6035412d8f1503ca3c341988247049a086428d879c83cb058c788806103ca0b260758f2483cb075478e82cf03ae3c9c39284c503a23c3c04481bb01aa11ac18b938310b619ac2f2824d1a8a0c4c1c78f16828f002c78b84330bca3512083ce1d01ce03540838f2b028e098478988e11a820b2418985e51e42113c0f28f2703ba3c3c350877923d24dbc3ac8079000a21f47924147828e3872083ce1d020e051e1318f18820f387407381071e1e077479384c5028e06ec06a80cf0192017c6608cbd04c23c4c78d820d11c207946a0831306660ca479085fd0d7a04741f18f1f1c36350c9628752859303543018d3883cb039c26081e91e49041e0a38e1d03ca3c84261810704c2083478941e583ce04ec0ca81e5198232f428f81471c3a1624083c107011206ec06a846c828f387416482cf05863c5c78e8f19028e09847894d0f8626091a0a3d28d0746349a01acf0d032e3c4467280fb05a60c4c12485e5006a4a7c03f815d0886343c7ca845f1e3e3c9479083cf096a10bc3f891e9028d343e07d899383224a7a01acf29003a00d4025804d05d63c6c1a58f1f1e523c9422880fb0106117c79084b5079e264c3f687e90802120c23f84889a0f09847898f1b06624a320cbcf291e36065c789825f07823c62391cf1512d600364a08f188013072c030831b000e4b5c3dc9307001a090a003c00700121c8a18fc5e5088610ec7908065063d33be2898f2699cb06fc0e08f0d06723c7266fcf29018e030c06280bf197e38744da8cd984be3c6265fc2611e51148e79284b5096e148c7904c8da4f64e22587c8e91e35280e16f8cc1197a00b408d8a030d7a4a2c370824e940700b416f85fb128a093a4f5c43113c7113c7944665896e19924efcd3b0505274e78d92a91e2526d603380fb01b5269e04582c725ad268678d83311e290f8e1f18d10932f3c6c1988f0c932710bc68385e50bda3cac78a928500364a7a4c8c0f1088a201c4134981851e3c6a4bfc4451e3e01342218923924602024bec42f12f317b47944971876a3c6a4b5c3c11e35255607884e092a70cc478d494d898610c24a2c32d1e35250612c8f28925f0ba4794492383223c6a3dbc01f1e51162625c8f248a47148c79342e9858603c425a80650896098c12c825f1c3a3c6c78a8f13032e4aa47888f1d03820ba468383cd00160f4c2c483831e46168c241917f1e4d0ba63db825f1e26098c70e8f1b032e3c4412c8f1525523c740e080f105860ba414284b500ca4b4c96b808b112a3c5a3dbc5e9089612d43db92d30861245e397929a921312d479248ef876e3c72474c3b51e39239e1e08f1091a33ca412a8f1319b23c6a465c08302f305e478d48bf8be20f3c2618432913f33bc44f48938df2224a27cc4f914f122de32488b689f330fc5cd84f918b522de3238ac48a433cf447345198a32143c35e451f8a3e148492148b1a32a2d52453c1a303c922769438cf49133048c0948a0c91271bec37e8b86911f34748024489911e403c2448f24911f12442428f22884f00c410c915d084d20ae95e8ee490530074220413780ae04da413c4851c6d20063928bb28ffb057409947f3929213723ebcd1309521e6e007842c8ec31d8487b912704a63b7a3b0c76104b6095474b4761a1a6098475446d9a4c649d2305d19b046501c679680711ca2095c7f445ad8236491a038c07104b238fa1d2c189026504167a185ad074a04122d6cf4304be098412a8ea68917191c553434f8db20d3a1edc44d088a3bca147c0fb0322020a11bc0fb03db013403f41c981f6020a042c01b0062109200fc28f1b0e021432781ed05260d2c00f8017012600a4118915f0b5a27ac4a28225039107b600b802903da182a00fc61b003d03862759086810b007c31080850df60a3c00b8093005208dc4f18d8711de08940708941052609ac1a590e281c3278c6c388ef0c8a182c24582f7228102160138017010a04dc00f879b010a0484070897f0916) (ReplayFast.packedGroup 6 0x11ae0038f2112123c64074846a86eb03a408f8f1501763c34651800706e905e6074800d1e56047c78a80bb1e1a001c790802f01b20b8c78e831b0bf611aa0a6c14d1e31003619e811f1e2a003405d8f0d023e3c540bc8f1b09030c6c4744179800e1204790411f805a047c0bc80e90bee3c620bcc195023e05e401685fd08d505e60038f21017600b42618f2b05c205e41274481898611ae05d8f0d01120714168c101016a1ee208fc0071e42242405d8007032a047c170833d1e1a07140448061016a11ac8f4878309a5047e98291350c0e1adc08f400789023c5405d8f0d000e0c6c78e8f1b12f20b4412b8e1c89030b4470e8007062600b464b833885a30b4421d801912450b467928cef042e00bc168844101763c340e684b70902117c70e4481805e0b44220844301763c3405a810109024bec68991e90002255a240c007062602ec78681631e363c442408f15063623ba240c02d04950b46003831301763c3405a8101003200b406c80c709621334263824f1e4e3c8c7928f15039a023410b831b1e3a3c6c689815d05a201f41db8e1d0283058c788400781763c3405a8101000e12c426684c71e4e3c8c79281cd011a085c3dc40079e4a33bc10b802f028211042f284f301763c3405a8101198232f40e684b70f7202240038f0f1e2a046c162414188be38741688f1502820ce619c8f18828300b40a082d30b110b4622f838e828302ec7868061016a04040a082d505a23c7478b81cb0116120419e92d6828302ec78680b50202008401380ed01b626d406e80fd1e4a38747888163037e05047c891e900021d643ce45898b123cac30182488f0700b46874605816a040401687b90bfb0c4c12541798606408a05dc0bb02f23c641698f1511a20e3a0bcc17906c7387419cc2631e5105e605d80c5003205e20a6c92f1e4902ee0a68f1d01763c544a089711e31053608a8f0f022e0404016837d029a0d8c95285fd09a2132c19c8f268bfb02ec78a8027098a3ca22fdc4bb0a474d8479144c581da096412d8f19136a387219ccf231bca0d5c19c437592123c821b1c33d022a3c3c0e380bb1e2a018c04480b50a4611aa0a6c14d067b085c792433986723c5a0a6cf2b022a3c3c0e380bb1e2a018c04480b5067a4b5c969814d0a363c8445f8d371e3e110c98989e31c390cf608b8115098a130c79392051e410ce61418e0904f902ee4a980ba858b17f430286bc823300b412440bb805a091a05ac0b5057600b412380b501763cac16781e4817702d415d8101005a0b1426784d109963c947908f271e4602ec1278313059a0464786814923d6274208cc02d016a0aec05d824f198232f408a8119067a0ce478e8e0b12d50b36226897f1c3902ee16284cf1e42132c79183d309a23c9c79280b50176040401780190042009c6608cbd0bca3ca4225842f0fda4a741668355060a379415f811d1e1d0b3616286770bca132c79184d11e4e133c79080b50576040401680ed05063c5c1638f1d075e332c18982b385663c32162c0b505760084013802d01da036c16282831e2e0b1c78e8cdf13a50b1601382bb004202d40178019005a330465e830509e6092415fc5fb25ed02de704889506e902d615d8021004e00b40768f15057e0b1478c8f17016a1d0413e40b59e2a0b1478b82bb005a0a0c1668f2b09963c8c2678f2107a6134479380211e4a0b1478b82bf1e320b2c78e80bb016e02d4080802f0032009c1aa830506d20d8c7878de50f064b4c4608f1304021cfc01d8e1d12fe25f24bcc3b51e3119960e1866492d70b1c78b40058396058c0028c8d10fb085c3cec79d00f100160e58061042e00040028003007605047898779257a35049b785e510fa3c843018f2b119712e416792d690b73c8442d85e91e51216e79083cf096a110c3dbc42f0e4b4b4c4038ca48e473c7c79083cf096a019404a8443042e03b426487231e5625ac788846300ce03ec4da837f12320b5478a8f171e3a17c40e0826d134d1c8e26480ed05ae26d423144a9899e03b416b87b713690866254842c820f03b415d82c3136a3c62076c7250e46387410c84431e4a030c076815d00fa013478f84511e5103b63918e1d0432110c06180ed11963c32076cf25096e1c8c70e81971e220864221821701da3c840838f1512f2076c78e82cb0636216c2f28cfd1e4602344f749798e46387410c8443020e3c544bc82bf13023c624bccf0f1e4a12dc10b93388f3b115c79442199e4a086425b87259e4e03b42898f2084333c940dd82191e221c8c70e87251e3a077c0ed81e31e1a3454793879d25f61de44058ca48f3b03b479081071e2a030c0ae8f5708be34841478f1304a23c62392cf25042e1c943ce82191e22041c78a806303760b2c42d8f0d03c21994793485b820e3c547928217059600223cecf25042e041c78a8089016a3c3c0ec81db1e1a002478e438f871e387210bc0eb01de085a392c5e501da3c843918e1d08be065c78880ed1e423c940838f1501ae030c2208cfd003a0f7479184a700fa023468e815d02a23c347858f1d03b6078c7878f270aaa2e9a391c1070cd73c541c7c25b1e5103b60838f1501da3c340ef8f1d059606ec0ec8f0f01123c940e98f1101de07847938063071e38742268664871f03b4786866b02f60e3a350c4450fb919ae79280ed1e1a076478780890376))) (q (ReplayFast.packedGroup 6 0x41c7908273006a239a083cf1f1e3a3cac26684c708723c9c39c84a70912200205dd2430491000e00f80ed05ae036c00180b580c6387412d82611e2a35047894003803e3c940318e1d09963c8c2678f211b4a4dbc3ad84d11e4e115c10b80b51e2a18040018d0700f23c3478d83c10281000e0318e1d000e330465e8003007a00ec78f8f13251a08341f18313066e0aca05ac06304b63872031c0ed00ce3ca400f80631e56041c08f80b51e320b5c33780da816b3c9408f81070bca02d479080631e563ca400f806701da12d422580e905c2036c26580bb1e46201c1e9826c823f041c2f280b51e42018c7958f29003e019c0038cc1197a031407d8f191e4a12d4225811f1e2a180412f8f131e36012c470820d065200cc15f83e3079a0fac78f842f1e464b4c4c8411f9e52031c062801f0989041e794801f020e3c5408f80c5018e131208fc0b51e423ca40838f150bda018c795801f032e3c4403380ed01d23c6416b811f1e4a036c79184b5089613441e987b71e4d0466026929e820f018c7958f29003e065c788806701da0b8405e92851a72339400d8f13020e036c94f807f02ba110c0cb8f1100c63cac79284d11e4e168c10b84b109c220243cc81ee820f3ca407d8cd8816b3ca40318f2b09523c6405a825f1e2502d608c8f2900c63cac2548f19020e031469c80b482333ca40318f2b09523c6430180b4820f018c79584cf1e52007c03380ed01b6018c79584a91e323ca417080b584b23c52031cf2900c617a479085eb1e2a179408380c50169041e79480630bca17a479085eb1e2a117c03f8d051051018e79280631e423ca41748f191302018c7908f2905d23c642258217032e3c442308f1f0232216c9698f27100e1c8c4138f2280c73ca403180c7098e3c9479190e11e32041c21c8a7b03da3c7c2538d1d22ce0bac2288baa820f196c0318f2521c2065c78884cd1e4e168c2638107203e194c327865115c631a46038c71044e16e4244829a820f429c2d940639e52007c033800700c63c6412c825f1e2a3c4c025820d00660f741f48ed280c73ca400f8107032e3c4403380ed01f624644da837f1e2e0b5478a808b040e234478e80631e1a070418d8f250486085c98388ca823f132c16b89b4823312d4222891a8177065c78884b509a23c9c4bf85a312a902d66608cbd0a1e4cd478d403582c6265a006ce4701fa3c4479280059e360c4c198832d1e1a001478e400982fa056c288851d0655001e01780071e42002425885fa80133c940048f2b001a3c540a38f270042009c01a8f11032e43cc70e82571e3100d60048f2b023e0cf40068f15000e3c8405d8f0d00c202d40808019037e07a468992d71c3a057496981788013051c7938035067a001c79080bb1e1a02d40808019004e03b408c8f191e4a002478881bf03d238744da80fb09924a7c791815d011a344a004c1191e3202ec786800d1e2a0cf405a80071e4217c400482d082330034074c9411e2900d60068f15000e3c8405d8f0d016a0cf401a8f2b0be2002478e82d5029900d60068f1501763c3405a810105c60b7478e8f1703960c6c104400d82323c440cb8e1d006a179405d8f0d00c200341698f1901d202d416c8f1701160b7c78e81cb25ae4b4c00389eb1e410466006803505b23c5c04580b505a63c6407480bb1e1a018416f8f1d03964b5c95e81010032344c441815d1c3a0c7c0404035801a0b4c78c80e901763c3416f8f1d03960b6478b808b0c0900360068f0f023a046c05d8f0d016a04040168cc1197a0cf401a8f2b057e047c12783130f72072c5018f1c806b3c940038f2101763c34080802d006a387422681190bca10c43f891e9048e0c4c6f481e4806b001c79080bb005a091c794803505d23c620a4c5a109b5051e01682cd1e2a051c16f8d0f059a3c540a380bb1e1a07340068f0f016a040419e87b901163c5c1b48f84828f3c740038f21020202ec786830502921de49b792bd059a3c540e68061016a0cf43dc89a7028d0c161668f15062602ec003857f001a3c3c08e802d1ed6092a166c33d000e3c841668f2b0be2250478c80bb1e1a02d40048b0e859b250478c80bb1e1a073405a8101067a047c3dc82cd06363c44168c3b91e39047e017808d023e3c8a166c9411e320cf405d8f0d039a02d40808d130f7212047ab41798a3e020208fc4cb26c100360038f2101763c3403080b50112071408f8f15059a3c6423580e90bca003479384c11f120c5c0ae936f086210cc22183cf1e3e095c9898e1c801b001c7908909001a3cac1ba8f1d0e5e009c1668f1902f2008407680bb032a00bc00c82d106260ebc182902285a3022405d8f0d038a0b3478c80e905a10dd616683751e310b360068f2b01763c3404480071e4202d4010802701da0b5c19e82cd01b626d407e8e1d1e223c940b184b51f110b360068f2b01763c340e28089000e3c8403080b50962132c18b8f231e4a4dbc166446b801a3cac05d8f0d038a02240038f2100c202d478c80e909860c5c9b7846b09963c8c79282cd87a60b34216446b81763c34076800d1e563c640bc846b023e3c5418d8f1d122e3c9c013802101b603a40e280b5011201842618317105e00bc93e871d0b1e155429144c381763c3408f8f1508d60c6c78e8f1902f2003479580071e42008401380ed0962130406d8dfd1e4d) (q (ReplayFast.packedGroup 6 0x402a398c0f50aa51c8e24e817e87670ecc38d46ad8d5a36da348cf7322d90b7e16f824c86bf15b41fd835e87af1b441eb4677849235042e085dc8cd70bd44f9463785ea1a1a302c6d5209a38447aa82e111c118062b4819b232117f6092874c8bf7196465045f18d8620e22e9c5790b65174620b8cc88b1f028423b458d8b32165c90b872f192a07ec1e4417d86f605f22c4c12912cd160e20f842500a64752291c5bb0cba17d228fc4111e7d0f9e9c086868137015c04d430986120f9a27fc0570a124cc226ac2fb061d134e2848132898b141c09944c386860d1416f80ba895342a481b81631d5112062db817088db1604913431b86361cd2235c39105fe338a21cc6cb0dd510be1cb831b21f90fb625a84dc87d3219c38388410f8a0fa21f5c649045620f491a83e9a72217421f1c5390a6a28a21e6c6c721010e3e32d8cd286ff33149a743758cba49121b1c56d209d07a625a81e8867b1ae41818301080e3cfa19cc64124c10cd626a85831d0d0cce1d090dd19290cb636d85970cee1cc2195c41126a50c7e30986c925dd0c6e1e283c321e61cca182d23911221f4440d921506b9085e264821685d703d405542e98ae63e4a16bd361094d0b5636d873485a303d402780a6853715ec14d82d105aa0b5c234852b18cd0b5e2bd829b05aa141428385770a5631e4296852915062fac26b82d723e21d0c091900e85af31e454181eb17d60ba416b874285d331e454181eb218d0b5e06b80c723fe11fc017801d1f8e42fc861819f014e01f42248e2285ab14ac61042d195da0a6e27f857b0aee1584385829b18ee307c632852d150207ac1688831106614a441e878d10e22fa48ca923d16ba321c16a8ba1024622a216ac2ff203a35d42da8d6919010b46940852917d10a6e282857b0aee1c5414d927f05a2300c2968a5903d614a45d982d50dde21bc43b878d106a489c2aa8561024606ca16ac61f05ae3052168c46905d20b5214dc29b05a214a42968a4c85a315ec16882e98ac2190c3c442d98c422f7a168c52917650a6e63585050a0e15ec2bb85610e161c541688c0d05b2190460a8cc905ae312437488770efe20d42968a5903d6489446e81230b560bdc59781691b42114c14d900285b315ec282856105b2305430f8e0c85b315ec60185610e2a0b5c44086eb10421a343658c490abe2cbc2de819b203a2dda16bc6190bb616f460d42d198d60b4216ac52d14d50b46321856125d10b36325864715ad0b26600864b15b90916114824506210ace1b488b2855f012c04042ad83c61f2214dc3ed08fd09ce2bd900884db19448d1425f87f6265212cd0bb12de0e4408a8d450691093e329900c82e30fec0b842078d2246b2087c24f021e1b2462787c9049e043c3648c4f04be096431f86cb049e2cfc08783ad13620c8410386c50c922b540b987410d05097e127810f0d92313c9ad8259a65a3132127c10f040e153a087c2070d8e1a3c3458c55021e316c310822906161f0442085d10c8e312c60142459b86174a087c24f0d8e1b2c5a486c918c216f436089c9138e1b142998a6b0c0e10fc21d8bcd0c4a01dc8af864f1992043c1228ede849f1b1c3648c610b7a4962103c6c7040e3154363865b0d9231843378c6504b2457c6648059044216f436089c90d962d244e3868f0d8a1a2c127852f179a189418587c1109a0914708843d250e097c019822d15be191431b826b17161c0428c425fa5164954138424586520914954934d04d9093e363824f0c4a14bc5e6424f8d8e1b246308c6504b2457c66480590b7a1b044e486cb1692271c3628dd7049e0914301825f04db4a2c1f1425f8d760bfc181833524ca2e2c876924722c6450c1ab9090849f1b1c4e486c918c21b2c5a489c70d8a384421e9287049d09663638c5b0c821a3c31082292375093e36386cb16921b1428d8344840f19b410342438cb20abc15c871906f2299c2554223895e12ac10bc3df26c1082644a937c840f1b246278c5d0d921b2c5a1859321362e1415383ad06fa149c61389b713761a3c9c685731a7e2b6417981ef8ca61a1a0f2c02f0fed073e38b83c2832f074488c417d85e20f0a0b7c2fb0c8208ac9bd826b02de1e9a0bcc64b013a15d4857414d8cae17820a3c7bf18a10506135905e823f0df4394410f88fa1a1a083c62118dd03b637d925e81d31ae43558340816b12dc0e781aa80c70b8c696403b821e067a006c0490559001e0778ccc800b08346a08233232e3322001c0031e4a242479084b719dd000e00180b51e2a25140318e1d24b611b2001c0631c3a19ac0038f19000a3c740318e1d251a3c4c01d8003001a3c3407e8f1102c63c940e580dd00be085478b89a70eae21f2003c00500c6387412e8257000e3c4c1068f14800f000c06280631c3a095c1238f14800b001c78a80631c3a3c9419c800300c6387407e8004800f000c0068f0d047a3c7406e800701da1b9465183491e1e0bfc92340358b461632006c003006a018c70e8cc1197a02d478a800d0dc214449218c97134202d6031838e806b3c64074800300c6001c78d822301fd000e001806306c5000e78c80031e5100160028f108007000c2f280b48007018c70e800300d6096c78a4003803e018c70e800701da330465e800304b6098405a8f151e263c6c1bf928d041a0ccc95484b106520b241f18f1f08aa) (ReplayFast.packedGroup 6 0x18d45ec866d0f9239fc1be8b1905fa2214587463588d2190c2728bdd00ce16ec36486350cb639fc58c82fd10b2213431d826b110a2aba31ac4690c86159c03384970c6a15fc4288d6f10920bf458c478191aa2ad2356d24d17a515ae2348ade86432d9c5b18b6107f6191c608425d909215fc17e8d6f16250946234856707f6139402e8813101a213440c922921ea15620a1c46907f61e048bd8ade82730df41ae40d380ce1baa039d145148901b620e8de30a1501ae5df924b17b901a60948bbe80cf1bec37c8bc8804719448e440218df646da00ac36924d900460088531004500460118535004601cc2bf806900d6019c0108015028601b44c286f306a2004489e852b1fea25a44ae8105026a08a409383c11c7a09447e7406d804601cc2bf80691fea4572034c02300d214ac6014069827215ac12e8221004601b403485310a561b5c19080730afe14942718011114a257448091c7024e45146c180d2827304e4011456b8a6a008a12ec539004503461e783fe819f19444db4023804625dc06880110046033c48081318d962372067c02301a2033c008806d00d213ac67b857f02620df41ce888d12f504c6068801100461b94034806b06920bdc09892250d921f244b6413181a20044011897b0d8e4892067c01102ba3e1c37280cf124a153409882a712f61b1c09fc1271f5504c6008839d12f61b1c83d896281a3008c89e853301a2008c190856b1f0d0346011852d227903063218dac804714dc01188cd0a5243bc45640238a5e050c0ae80c106a6033c29480230ac2034449589a31b820bec7d590bd0d9226a44cd839d268d03460939053129e23844e040cf80d601a417f83910691030629780cf0182008400a80d102ba14a409f40d180461584294853701a1008e294825d0a6e008c098425184b601b40358fcb121e18347a3413180420054098806b00ce0d4c6e08e451fc2096c7fd402380420054098806d00d601a437286ad19ee1aec6e08349076a008c128425d8a5e14dc01080150262370406080cf03fa15fc190806b00ce097446681eb244e3edc71d883104a6183a12ecdc104ba15ae2b5909484bb008400a8131115a07ac6ce40d1919a42544564023802a008c068823084a301ac0338c0704ba38fc1288e4284bb094c12e8fde84ef058c0af8c8e81a30dec0688015004609dc7bb4171824a05c2603c06b00ce3f3c71e82571fa1300e1a8834d002214d47c38901227a36544b14bb387c233da5d1c4b508592e8632186ea970b1bec999495785f2255a5bbc2f90df64782057c0af00f10d7e323835e8d5b01b403580690d5a33da3d8c83b108a4bd43d887c502dd0dae35e836b263910be1bb8397226610ba5aec1f707952d0e5a18c7b0c462f8a5a1c61d0c2e2f721edc3db1e0e3b448c74b2f8d721abc35a86bb0c1a467c89a4b0f97b634fc55748d385b622a21edc8d307b63bf2581d09d061a1a5434d904895db4dcc1208eb695c7170410685dc875b0eb486e433386660e840584adf99e22b666639228839f073c3404a81a1de30ea237c39b0789108e211846e94cf299c0d681a91f8d299e00181a71eb12966387867e945305fc99085790ed9280e0488fe48847108c0d881a71e6922fe7bc81b121711f5e62c858118d9162604e80028433162409488be80171f5c0058218929312cc24384db1292027a4f7c9dd00e927ae25c84e093c73de40d88ffa93bf1bdc37e8ba289a7062426949d393a607140df81cb20c1274e4e981bd038e40a24e9d021203127262b981291581271e265847a8f0f024c78045ad81121e1a1b3c1db06ce16b24ddccc50dd126de3618cb2936b0e5c4d8c37706d926862ba8baa932f077c0e983c4932b022c15e92d69327073c99183ca908715e434384ab01ee13620b8c57107f6210c0b844d98956136425249919322304c3258aee932319243238ac2930347e4577864518fd25fe114897d9cd225e630b903892e3046c497496b9b06368a08ec1a324da415408e802f01ae110429242238e321c5c11148538fa2206c1ae869b10a5259e0ee926c92af1b2c7f542c58a5204ca08dc1a3023a00bc372811b24da415406b81dd24d6076c162844092a71b2430d86e8928b066c6114941824628c2182c581060924be35c90249247066c8f69350860b066c2b4830491d3032c94388e8923704a4581490982522382477d20d026d23a637292a11139239e091812914b51e2e2b481b30f1e1e2c90c88191e9923867828da28b57048c960449b9ea620c41fa84d7128616ac0d8849a91a33f2c49c9030858b1c4c38682c50691232e094812314590b2e7c5850a858f0b2c163910e9183088417448bf9b060c3a459d0ef187d22a635786a70d6a1aec4ef46098d721abc35a86bb1a76182208dc11b0345220e095812d006518ae2b2862a8a471b342914259860609621edc44b07b5038636180e090fb18849ba485b8dee482a3e7c5730f9d20e612b8d34906712ec7c646a1896a1a82006c187001920be2bd921c829719440a5482981be4b423fac2f10fe910f6370843c8f07194c3c141738dba05ca1d3c3a72201208603392309013194c95d42b786f60ada400c64123751fde32391a48f730dec98a47b78c8a46f23d3c64123891e7632491d68f3319243d3478386f64b0a3bcc377221112562b284948e9b15946af47398ca2)))) (q (q (ReplayFast.packedGroup 6 0x1f04426802311091e26165883686bb0bd434142cb80261b0c1ae8377072e093c16586df1ade39fc85d8781a6da25ba165c35d002641bc1bb8883072e1f2412782cb0f122034033886310e236ac44687808f13004c1ae906f049e0b2c406837711060e5c73a8067155e218c90c87890636217e6288b18859741bc36185770ef2217c592819f00760b2a42fc39706ee1bfc2cc885f0e6e042c1e3478180ce49e458d435d86ba1e04069835d0f021bfc009837b019e05c2450c0671a3522761ce8d6f0ca6361c1f389fe911b019c8198ab08f034d6c1aec35d0f022166557864517b51e0637f801306ba18fc1bd885886bb2d9c0338781179e0d74557856f10fe4bd45e2819b26f62f6a3c4cbcf0ade1e24522435d85f6004c36186ff00ce194c1bd82f113962f144db8561033621fc49892f504d20d743fa82b506fa42b407a83c6906f2f7400986ff0f02223431f86490c8e2ad441b8bb0911b2db40338bd50ade1c1c3e28e68910718fc00986ff136e05c4009863f0dfe21664db8bab0c862f6a41fc56f0dd501a62cb80689077066c5e2483786f626da418c61b17b1207e13591e486371b7c1a5831a903b20ec42391e4903315a42ba8ba6902f15bc58b48118ad22d8a406c5750ade2ea2278c57b0d861af4278850109491ede2cd80da8f5f0bec3db4787873a0a4c1d047818a4e004a3a2c1dd0e891d1e2cc87472632173a009c013060f0e5c73a83770dba05cc27b80b121ba0c7c1e383971cea0ddc1f3824f0e1e1de49b6819f060e26d23a3c2f50e8d1dae17a833382e60cca3a3c31f0b9e49223a2c7af033e0c1c648474181ee02aa008c0110f0d1c860088a02885f004421746d18022220a362c01113251ab600888e88b1b00442c6431b80220c6a1f3c01107cd0cf6008833c8b8b00442e2469d80223a32199c011066518ee00889ec80c70044031463580222272318c01124dd184e008876a8c0300449c545f5802244e21d0c0110741179e008923a8b9f004464a458f802243ca2acc011259113be008923289d30044943449780223352203c011080d122e008891887fb004469543f3802234ba1afc0110e810c86008872082db00440b6431f8022485a16dc01123b1036e00880da80670044019425f802213ba12ec65319a10946324848a82e3191c3208bae80e719648fa40238cb648a2009c0130ca2008c4c28cd100e62ee45898bbb0c2e478c5de407380e6004c011898504a205c2039c07316c109463288cd112122c545e3861723c62f220b8c25d178901ce01180130ca2019c5b38b6319a213945b48073130a2bfa039c2290b6e0be4897903e80d3004445086510b321d04341858f1929008e1278023176a2d845dc8bbf1552066c11582fb063e21cc65c8bba8047093c03380231ffe01a45e28bcb1556192443188711b562f1c3368e7f232a2c52034c24f04a201a4127825100463ffc272825d01a605c2011c013049e094412f8bc5155608ac2b9812905f6086426a83f10f86008c3c880970372079c2c985d280d32f7455a8069045601ca12fc24f1212094212ec8bd11c109465b38b6d152e08d6324935a82e3019c0b882350c0105c603388630c0221c42bf8dab1b5e2c6c5f085b902e1080614190ed05b61cca0a1c0a5003a4772069c6490c822aca039c96b09a9004e0098073175e2e9c5af8ba51756034c4c28b1081a7159427280d3175a19b491087c881a70bec32085b900ce185c19086d10286196c911837d040101ce0098073176a2d845dc8bbd130a004436989610d7e1bfc58980d309c605cc19980c51be609445dd866d26be36ba128c61723c5034e23486470ace019c190835e80e7004c039898501a609445e48b1505fa097a128c3fb0ae2094412e898516390976272806705fa09745f08cd10ca601745598817044e26e2039c5710da62f145b38bdb09ca190c23483f30afe156440e88110de60d4403943f380ce36bc6b78bd916320c862dd832086bf2eec6688daf0ca615fc55485591bb62352190c2fd0da221243a38851231909762db82fd0da21a72069cb6304a22daa009c01301a62e92100c5b900ce21243e981430c6232ea0a1c06710921d14428883b23ca3d94134826b04421fd455340d3974e13945d58b5f00ce034c6d7857f175e190430040d3976215945d58bad0c261b245d7864101a5004e1908635002619b43e48e7f06fa050c5e48bb5162a15c417e88851a7e2aaa0a1c7c906fa19b473f856702862ef458982fd0401050e2b38daf0afe19b4272814317ce11a42ac881f110a21343c041438c42050a0b8c2fd0d9621220a1c66d1cfe1b6c0a18b1d0d960d7c35640138c6a004c5da8bcb178e16dc30986c906be2f0c29981711481004e31a85670b9e2ef45df8bbb0c261b240098e7f16260bf4058837d040334fc4428aa880272ef42dc846912b6257c323865b0ad648a41f983fd10a220dc41f88c30be617d4100825d09d2004c9b7842d0982066c917425d8ace019c12e84968b9f019c27285cf17ce2f8c2dc863b0d8a196c2f38e7f110a2c7c55a82fd1ff22352362c5b908d2159c0338497245215fc4288d6f163e0bf436888488c7716e427283fb00ce33c40a1883b0d8a1b7c3a282fd163d173e31084e50b9e1b740a145cf87f6191c0338be10b6e1b242e7835f05fa2f4c2d28b1c8c6b2f145dc856717b6) (q (ReplayFast.packedGroup 6 0x177202ac2130dce041c327801f0a9a105c67d93530bb6015435886130c9e26dc1bd85fe86870d1431483428cdf007c981841719f6176c2e086d08427041c00282128c6b4aac571923e8c630b4c99a441b8c4a2f92109c2130836102c1a581530c9e007c2748635247e18a657192a284270d2c32793530bb6084c303c6b92555001637381071992457c02c85bd0dc6193c360801f09e200142a6930309d618c49a6839b121100168af834b0dc6007c66480590d3a27cc1278004871f312c328838f1085180e62586512126210a249c61f1f890e3e32d8dd2866f4c9c33f41f186be1a1a0bbcd451a720ac2083c107066e0e3c0bb81f12176041c24984d1099e409c0cf4493849e25bc16e90bb003e0c7c46a87810cf505de083814f110a1a1433f82f50ca202ac2948176871f041c0f8839112de351417f90bb03b21d9a0bbc1071cfe102437b888503e225bc6a28603026618840fc838f1ba205dc9a780030c9621bc2498acb101e44ea301c2ff07224562237c57517e11026310840883e3041c0f883378a5e053a0f8c1f1020e0e741be83370cb6188423745838dfa220a0f8c1f1020e14a40a742238c3629ca0f8c10704460cdc00f824f03e219cc1d68d6f063e15fc6a78797078e224c7ff874305d642cc099862103ce37441c784890dea4e4c1748c2e83e3041c1278223066e196c3108dd108124d3c437886d246a46640f893550ade414c6124503a1de2b2a237c729081110ee27585248813186c63e438f8c36303a19bc1071cfe19fc328814f257218fc29481768447041c29b814e83f3186c63441f1a72618849a28b8c82ef2fbc76687ee829f18843128830820f041c29981070696053c1cc839b0a0610fc0a7843b020e0d2c1cc839b0a0619bc33f865117de18fc1be935d0c0e0b64445857f0dc640b20a7c24f26ba041c1a586e308120bd431492b90876053c0fc83c50e32152466985b305b213442bf8177066e088a0bbc24f0dce42cc491838e829f1b8c083834b049e18a421d935d2572102417a82ef0dce007c303817705b2036c0f8814f078a11bc1a1930f067e1c5c38c865b0c060c0c3389267026e12bc2c190b319f215fc1c74671829e1b1c373819319f223b40f6857f095e1c9c5f790b30ea118a61bb90ce8c0f14dc0834177820e0d2c3378cd3078a1b8c0bb92f909e1140e00f831f01b61e5c5ae443b8a5a041a204c7970785041e083824f041104fe28b8348820f10ec08381330ca219fc337868705ea04fc1cd824f003e15ec2049267095d10262bd86c30dc6015c2818409269a13a43b482bf068113c6337843f0c0d10ee127843b26ba0b6436390b32572206221dc2c5020d04fe00f831f0ce2036a083c13f0ca2007c12791150d0e19fc17a866f01b6041c2bc81f50b6611dc19bc6510286210a083c24f041213c4373854d027e194488a868705ea007c33f866f01b60e6c371843b02b24bcc08381d707820cdc1a14107827e194434382f509e219fc3379115003e036c1cd843b26ba196c7ff86290afe063c4748107121e04a447892268c53056481388a6827f093c104935d257204fc12790b30a5e0b643638818871f1f94445889106fa231c1c783c48bcf07d41e287190b6513e600f8685214e0c7c0fa85b2827f13c4373854d0d1a4d7412782090876118c64d84f90bce4c9c0eb81dd027d179e64d824f0d0a0bd494f8019034618a409f44f989e21b9c2a6868d26ba093c104843b08c6409c64d8bef2166068c27c813fa1662fbc48c8233027e172c211446f803e334c23785e68fdf23a408381290fdd1a36278841f0a5e1a32491c5730aea47ea48ccdd11d9a23a462d88e117351a36127820909e24d745f783f1049e42cc09fcc6b027e1a3448c413f9d9a188409f49198d8e354c47444f983ce3b3431084f889e31b8c48c89230ca20c6462586b30d6e1aec2784923849e42cc9ae852905b21b1c37b881884130bfc1c882089233093c29485051232194420486870cfe0bd4337936109b12466127935d05b21b1c37b90b310331e7c3128818841342ec4b790550411243e3108a7892130c7c34349019f72235a474c621187d0cde35d83370a49235638786868b07301430f880c82e323540b88bda85b3189416c414b8b06052a46ac1710c862eaa466c6c70ac616048ad48c39ade134473f48ad85fe0e4482b90ba914b1bf4679489d8ad2248a09fcc3f14f204fc5cd431b873a0c6a446c6f70df23202441c6f9172d21f6086834490d715cc2ba8ba490a731445574837802620445f58b1f16da20dc5ea8bcb070221842c0819b10a62242424cbdd00ce19343208be6906f2db40098beb17ba149c5df8bcb05fa1b3c033819b09ca21ac3e988490b722f9a408c8371022220a41dc37b019d20469a7886f0fa220441c09161033621f441d481196ce20448958b6a910720dc365801300ce2f7c446852717ae15bc441864117d122360098bdf17821b2c446886f21c9223691a890691071884375487d87024d3c43787d106fe443465d8221155609a43fa483780262c8458c887d15fd1e2669d8280816f0bfc0f081dd016e0d22165d0550691004e009852b00261b0c1658bdd0f120e5c3e488370ef22f9c3c08b1f1686478a3c0c39706ee1b7c6b787811cfd20de16580130f1241bc5d88bdd113a2f2c58f8be705f211a411480238616) (ReplayFast.packedGroup 6 0x864111853b06b2180c08f88430685047e10c835904461024327867f2222133c1e6800513e6193c33f91110a92132c268927d0cb61b04373835326e64a7c280837f0e3216c408f83c488130d642048223043214ec1ac82230c061b9c49186f70f3d088e10c852904450cf685984f084470d64111833d17de0d0e82e80052512186c21b433d843219446a791110cfe10242658882844700141ac8b5904462fbc766861b0679088e002835916b208643288d4f222219fc17a84cb09b2220c2b08537068623743108222860b0144182433d86820cf460b41f98c4207e2441c32b08220e14253486b958a15b4574479fa1661e7a42cc56f0aea2c9a421c5730aea2fe2418c3b90d0920464088a8f0c822a42408c6450c922d42277c64519010d0e27783431dd62042410d1ab1596191461d43598432384c1ac47ad8ae615d459146e18dc235221acc2190f5a0d6431085730ade2b2c29d8ae086b30864310882106b1186630c886e86b300142b9856f06b214ec5a547ad84321eb441888110d96188484a88dd1596150c50848318c8a0d0c410c225221520460028621151d1e7e3cf86cb09e11eb627886cb0c421e7c37e86f9111a2e5c1cb87c88cdf1b2c310879f0df22a02278c005269621e2277c62111190d66002862116690d0e002862116a10d06325864315e50866312881104320d0c3d6834106b213c4321857509dd13c610c861b17c113be45084f08683194c3378341026213c21a1c61b0c4a08642778bad0aea001458d8343114113be00282190c4a208458d86cb09dd20865588b1b221a2f6240cc64f082e353c8e4838520750cf6376833d10dd13be408841719f604842774811843243bc8a547ef8ae604a47e647ad8432053a278c0050c362c6a10cc24f04310d860cd8360843313c410c476f8ede2a9c3218ab28edf19143258bae84331dbc10c80050c4a2044837875100ce18844d087bf0c42214a3b7c0050c4a188458c475181a621623a2c659136d1b6e1bb86db0e4f0e5c3bc90fd0e8a1cca13ac27519fe3bb42288ef8889f4a4476d844f22d91716296835289e30864664841d22be007c32785bd0d86001437084eb13e613c49468a7b21e2466c2ff85010b890e56571823085b304cc001421985b2457c110932d0c9e1b040028625049e08645e08b13177a2aa41ca8e7d16250e5632280670f761f1497a8707028215846d88b6084330b648af8cc900b20e5416c915f19921894033822107e2001488582188d1b191497543958c9e0ddc2ff936b2336221c4d88395033d086610c85730d19086610c8b0a8d1b1c9c322868c8e4f0864542468d8d1a086617d82188d1b246c4a14681a2be1256110910a80ab015415842d985b2004c30f800519a2493431f865117de46d468d8b3516a22d2c5948495168119c617c864c85b3093c16c46359c922d5216cc2d9000a18949a7862110de2c645578619a46a31420c4c18303120f120e7c6c10bb2073a20dcd450835041e1af81fb06f60f1a002c005020e007c288c3ad02e60eac33580da87570eac33a8df889fb105c9cf44ef99c24d4a23ec65723e510de37b86f9190d106e12482d3056108be3648af6800b0014297822e880f164488843cd8c9e1a1c00c84150ce2118c2a4847c845f0014293822e86ff06942d943598c362eb21a1cbe10c8a2ac219ec6f90fca4e7432285c2845f093c083800506b2054c117860308360d0c1f8837f269e21bc37b833d1d990d0e00281070c9e0d6411791150836054c81d90010c0608844b7834306ff21ac2b9861917e50d6608380050c9e08bc20d867f06b232c432791110c0616445d943598dca193c2ed903b0d1a13bc340422fa2be493c8af864f0d0e0e1437285bd09e208bc1ac8842867b0cf444c864503410d0e1e68ecd17ea0dfc0938b73140d0cf640787e509fa2fd2002c6350e4e041c00283430ea210dc372864f049e27cc33f85ff249e350423e84cb067a140428884068ea3041c327867101ae031c00f843705b6409a34ec249250a3552203c6c1003e477c410840708c519c6327801f0bc60bb42034343820e1c9c394433d803e0cf4327869d0ce20d0a394c64f222118d60838727000a0d2c327801f067a18d2393c107000a093c3278d67082a457c371823115c63522280cfb913e50c16052838525b508be3278f3f0f5a17720e7c5010d79015685682b4801313a46d04005820e193c39386f5000a106c02a86e70d82153498184eb0dca073c18284ef0d3a1dbc0ac8157045e17644f78008845f1b1c37b81070c9e007c2ed850b0c261584117867f0cb6063c312879f0c3630242c08bc68d3b007c3408f3f00b213a434e83488d03193c35c868089df0df41da93630e510c1632786c10bc6177428286b10ed21a1a0e7c6e5020e193c981801f049e1d440ab85170a361fbc0e780590bb21a7427789dd1201073e083864f0fde093c8cd85db0b82073c1be83910c4a186c5e88bc7060a2da23a8c34323361d42393c005020e193c12787268d1b1ae434647ef803e178c2ee841d0c251d4636085e30bba140435886b90d56130a393c34b0c6a084e35c82128deb0abc98985e28683186c3128a46839f0d04124928505de073a34ec64f15c64a1444282308d0317041a492851a821a02346c6ab0685102e2058f3e8ce30ed44f9462985ae41942534213a336))) (q (ReplayFast.packedGroup 6 0x17842df85c1023e26d495f808300b600cc2a583251f7a09ba3b3c37707220f0c1bb8a410ecd1eb6327915303f2169495f81ed0d3a04120c9c15303251e1e1bd82b90e620f2a3b3c2ff072242ec82a87668497190c70641f98f0e047c8af8ad9229207e43d68b2316721be45d041f995e6457c3c38ad92292047c0fc8adf11a507e63c3864f22be0bb41258ad917ea047c7de8a130c9e19ac8bb81f8942726d45fc8ad314263112579c78315d319ac2a9903a95cb2c443218b1c95b31e1c7f387ad21292aee0948d851ea21ba2544c11f1c1907e63048e9303f1284e1208225013a3d6a3c3c4090f0d282e07d82b88f0f1e1c37387830fea0bc447682150b8a385242cc6e910de48d46288f6310b21a5437547879416284c08f8a8915761e1c37d8ab89577284c544856d023e282c50991c31c192a2608f86ef10de149c55d939d15c9284e5058527023e1bbc91b8ad89417047c377886f246a2ba48af8a13157e2a243648fbf0a5a282a509c11f0dde21bc91a8ae90c862a4408f86ef10de48d45748643026214b45094ae98c9619146288b2a95bf4bb46284ad9844a314442c887883f708946d441f583ea07ea55bd3130106366c07c88310795282e0918a0a9557166406d4aa780ce203470644998aea126254cc225272d2a5e4838a8694e70b2c70440cb8196184a520cd45230926d6055927d1369289e82e8e0c94471f2c5094a21a2620ed41b648438c8e192454443a387462dcc4214a058e9e2a22501c7612406418a231c27508c6004a065c0c9017e032c0668dbd253e04124fecb7508d22e224f7c11f0ddd27b636f8d7b069127ae1928e0c93b729a42348a56903b20747b242fd85fa4dda152c0510549270632d80b09373428c4ed46798dfe34ec100439f873e19e24dbc12119f526d63a0868285af193c8bb82d6905f15bc41749a98ade31d24d1c01b014926762ba8c1880d72574035499b95a202745fb49939e823e8400149879ebe3dc24bacaf9130e2bba39ac65f04761cca278c1d50e69076e93681db03ba1cd2257c4af009e029425280c720e911be37586e908de15cc278886e916f22dc4ba4971a4e614a44b8468b8d16423246ec57311b925ee2b98569158d25de3258b8492eb30543258af092e70b345fe440f8ca2103c698496d8ade29c24b4c0d5208924c65f38bb108d22f2a468c8d11262394233dc67b0d05259653d868692c7013403e49618dee460a4afc9610c8e192455b425184a22eac3258aae92bb25744af8c3c92c32b2c3258bf091c715cc2b48c2a864b0c944b988e292bf0fd41fc8c1292bb0fdc1fc8bf692b715a42b78bfa922715cc489495996b21ba2491c70b0e1201d49a68922875f030c1d7494f8c8a1baa197c32f1c712346468816502c63e6a447c3d51c7211247a08003129e06a47d444898912223c801494f9f8211247e14939805e1092498c9391ccd108e32785c10bc10cbe2118253065d249e4938ea88bd715dc8f945e98bd217ac2f691708bd3447c2f49128924f447c22691228b9f0bbc1da827d136107ee0fd85ce8d23107c34848df944a288c5028a270c8a3ef22e4c97512b2249c46f85c912c924ae8698f670516443a492d151229e11247654923895e1d0a48cc0c501aa07f214ec29d22d523c656c8f6487b700e401b800284eb09d41ed444f889e2462348c69111e227f476d491b8caa26da48ccedf22f211348b7490f84d619da484c65923e523c66d384451da923a60cd81808013184c004406980d216ca278d39d09e123762b48c2c91a715d455b48c78aea15a455c44ad8ae615a4612412d8ad22cfa095c4ad1de2038c095812d0c25229e0948ace91431a5c27d489191da3aa2445c6451c19221e2dd865d23611d2e329874a910715b437544ed8d5e43b427687329087190c54c48318e321c5c9a0482f8ad23132404cc5115a51fde2ba84388e2b1be438a47cb8c8a190c50547b78c863ef23cfc2291cf903862de80e0804b477401247878ade38323a3c59d0f6d1cbe2248ede8e2b19148e643a396e62a821aec65106b902de1d180b68c130e5c3c3414f829e2d0a078c0f113d5109e3538608840f1a241034035896e00d2106c20d084d07a607381e8892f102c24b46c583b600522fec0c70bf91a4e0098bde881716fc20544ed86ca234a262c4ed105d060e0c184c48cfb0da49b646778df21f2a1d3c0d5074d19ce1bd88088cdf0b4c33b42078e06081a003c1c3000d00d60e18034884f006c21346038dfa371a300c5710fed17f606686008beb44cc2fa45f1824628822f3c6550bb9163632985f08147028c02b84ae8a934ae4706451f823e1bf434486930df22df42fe8a368a0315d460a44f98dc245d48be42a5854a267216ac39705a913c62b48bec88df15cc855443785f21fba08fc24f023d1026209903a879b1b2c3648b4e80ab0dec329805484331a9c597411f843214a408f432f9e9e3cdc197905a83f343742e780b0823f047c0fc801f075319ac19942d78656104428f8d4f070a16fc16b43598ae611ba1a1c3a921b907e60fc8219023e0d6400286e70a920d4c1a14359a2ee165c33987150e6e20c42d94343803e0d0c38b86c50cfa0c7c2cc84f88687007c343867f05ea0c7c2c683a10bcd0cf6397874683f30d641a190b303f215bc337833c8687047c6a7801f0ed5088e3228c16823f) (q (ReplayFast.packedGroup 6 0x7d4442446b9f4e07e45484439a46a1e7c1bd90ef167241bc3a28b0b11d22d12096c56f0259106e2b4856f15a90f2e017819e878b047c1e28099044202a4320939716550f1608f85750c8e02641108206875f0fec27d439982520c442e6909686d729b46df8b4a86b33e8c34486951fd501a62bc80688687086c276431b8ae2126a083c0bf020d0bb699f836a853703bc332405585e2015213cc7812175026608f809883f308a49cb4099849e03a414d827901d207e4176809926ba301485985830dd61c1c34786c90f8a3d8c57540999ade39fc36f8377013225bc85d831b0cfa1b0c0998dd11a010bb60fc8279068603a460282ed0d962ca4547934b1612192c30142ed81d242cc60286eb10b20bb21a1c6e7067f0e5c73a83770dba05cc1998343085e0c7c1a981f7078d07e613c85a504f2493429380e90dce14cc297835303f10bb637e8a9e84f3093c13c42dd86960e440be42b1818a0ebc1e34207840e1a2c375427984f203a414dd0b326b509e6074827915e2089445b850110f109e613c80e90536001444b886f0dee0b74859852705610b7644b886f246a1b1c37b83590dd6257c1128fa48537001455e90b31a3d09e608f80e905ba0a6c13c88b704523e9c103886b07d109e607482dd0536225c437923504f10a6e176889710de48d419f829b15790cfe44b886f246a1b1c37b833f0c96220c9c98e7d16950cfe570856d151e1bdc85984388603370c48642dd85ba0c040748fa70452081c45b8a950fee2b12180c2dd01d20bb65aa8a9915e10b7629380e9112e21bc91a82ed05ba09e613c93991f790bb644b886f0dee0bb49cc8cf285db225c437923506b23ef44af864b120e2ca216ecacb120e2a3a158cc050fc90a6e6288b2884f31e7c421426f9afe367c1298cb683f304cc0a790f71ff6374411388988327055c261415381ca252208dc6b10bc103a602d840904de03a44f983b503f20e441cc811f0c9e2ba4178906d023503a602d840901d104fe4b790bb1a8a0422074c19317de07e413780e90b7a3d5498d863f0412147c54440e983f203a46b786df0c9e457417686b90d3a04fa074c26f03262fbc0fc811f0d82193c8ae8ae905da03a435c878302a6173c3d6426f8a6e016a074c64f22ba0bb434e80e8823704cc741811a84af19742dd890e845f0bc44f941938a5e016a08dc8991ff501b67f992fc80b7457c03682f100b601b40fc86c10c9e046c37f839d2076457433780e90a0a1da208dc19300da0bd4041864f03f2047c360826f22ae054c2b081f30766069408d415384ae152208dc11f032601b40fc805b04de455c17a808305de1d04360822f078a1074206870d09fe046c4b880090052054a12bd05d0d8e095a137c64f0d820ed41dd8ff318d601d438d856104de09e43638a2684f3095c375426f87761b9414d4257a0fe095a0f6c34b08d5064e296805a829b2254084d055067d016e03682f103f201b40c981ed04de04cc0a687410c9e0bb417a82ef0bc2092404185bf01d224441dc810900b509be0f6819303f2193c17686070bc108be1e287170bc507b60a6819303f2177c355806d076a1ac436086b70c621ae41a481090b7e17041a5813307821d0417a808300b7146c0ab805a83271b9c117854d04de454c477806d03f20bd417781ed0492064c1dc927084df08bc0fc86e704f1095e20d854a845f08bc03680fd077e454c17781ed049227747dc85b1085108be906915311de053403682f505de07b4124874103460cba0a9c249065d053603681f912de44c48a9842280db457c0a981f900da195c1bd82b1057205341ce8e7f1ade230c1e382dd03ae0c820a6c14d0a4e08bc32b837b056205f43c38423256d08be1a5865706f60ae433d867300364afc053414d8cae0dec15c826f0d56053495f855280db054c0fc806d0c6608bc1ce8d6f0792149c48c851719ea0cfc1808248845f1b040fc815300da18cc3b3864f0f5a2adc46b867b07961b9427583c90cbe26d408f85c9045e0a4429085df08461ae495184c31256146c12b89248a43046c27f85208c6714b40a9429b85fe0e4485d8a410595032e36085dd0d621c6a036c1f90696054c360864f0ece1eb406586ff07560e7436f8d6f05361c6444981f9023e1b0427593350a2e0d2435c85df00da1034274863313d50a6e6b786df073a0eac37f86c1069613ac99a88c70a2e4d0c2ef40cb8c9e1d9c36081f906961eb40a980cb0535197e32f86828197047c11792b903f2032c41881210dde21bc91a841b1c1a4d445c045c98ede2a9a117c5c90d8e08ba065c70d0d8213fc20e89710196457214dc1f90696193c3b3867b078e07e40a9837d0c9e0d2c08f86c1118e177c358871b05364d8c3e648c7a626141446b84288f5b0ddc1c890bb078e1e0433dc91923e219ea3b3c52702a5172695c88c70dd6152e1d1931f1445106e94a83a282a71b9c0fc81530836153417692ab0d72457220dc6e702a607e413cc34b0a9909be4b782790cae0ddc1c882ff083629ca0a9c64f0f5a07e42f086b90b821d9c0a9837b1eba0ac20a9c6c103f21eb42f086b90d561ac435b854b0986055c3d685e10d621aac36086b703f21ae42a584c302a609ba02dc05b0066223c2e4454b8f5a07e42f086b90ece0d2c099826f0d5624bc9368595023909be3d681f90bc21ae43b385a50266) (ReplayFast.packedGroup 6 0x3dc4aa91128003448c89284b700c23d9c07980f5084e3aa48549123071a037400084ff8a3612a2000c05f100e200c3ab8007000201e2213c38d224603742704061a246449425b838d01ba021c28d903700c2073421344799d5200dc02f9113010e448c25b838d01ba0314243815309b60a1414488031c2a443c2d680b51a4a41dc1b4911a884f06ac401847909b50e362219123018e362c6c784ff224e115c2288ea9223a03ec07980f907ba144c8898f672152110428d850f224a168c0e1903700c2140416082c3057a446c894910f071a0d942134501a24612dc04380dd1fee11e6241848708f24482213c2bd084e443a27fd123223e125e225912688ab4474207c455224d0e6e3f0910e86b706a483b409f813e0a24699910e8687145c81b430f83623f8215cd0a91d5212a40b287491fc10ad65719174852b340c680871a84ff0eac06d4141828246a43e9423b8252048c51f42378cae0784360935306f60bc438d84a1057107863588d970cae102c98d85db0822078410ec38513e5078638681e100fe08dc062862f05690786835807512024aa40f94139849e04e20a5c1eb092d04e657a81e1043a30648378b9d0272025c207814b18f632140a787ae8297087460c8139012e19440f0857b25c904e60f0814b18e604e45ab81b90a5a29f20dcc56f024636fc0f581b8843b087437c8c84843b2bd4325814b18e615bc3df8af5027231445ab4201824607ac5ff41e195ea321432286f9029631cc09c863116ae15bc8b9414b95ea04e45ab82f9029631ec3249257190a1be42938c430c6215cc6614175861e42943e185d502cf2054450414b8a66317c09c8b5714fa048c6df87c3102a052c40c8da31885052e09c8b5714fa36fc90c8c5f15ea25dc60c413b8c96218a09cc13b173a052c60c813915ea192c4ce86fd0f7e04e457a813b252a2e7209cc13b173a0bec0a58139069614040be826906fa0d6c3e9921926a214b4318413982762e7417d814b133a306453e812326a21eec3e192f50f2205d409c8166836f15a4301414b82762e74642814b15ea09ac1128175200d052e0a5813b173a05f44ff834b03ce29f4091932518bd052e1cd839d0296321409d8b9d0ca206dc57a826b03c21a0c1da8c5f24da24120f0cb9d190a2bd41358c8913e249f494d816d099613640ba857918be49b46398581210906de1be813b173a1fd4110887302eb066c62f414b990a04ec5ce826902960df411d8cbb0fa61f544429219109a196c9a891e5024218c467d8c7a82971b943288f610ca204ec7c2827f050622a41bd89ff02fa0bc400d8031041e0d240ba81d323fa0ae453e91cf01ea0c840918765139a1ce43a282df0a5e052a0d9cf8507560d0c4618d6f04021cd41a481e1041e27fc190878282771b9409d4167836606dc0f3809d13fe2bd209dc25912de09a464282ff21760e441bb8d4509fe0d241a58559027627fc1e38af505ca28843228295043a1eac80e921918864dfc188413b869629f409d81e702460c443e1877f02cd15661128af51be227fa277c6c10bc21c2435e44ed9ba20f142d5447b8996377c23d8f3f09d911960948bb4887b04a459d43d983d63d1218ac2331afe091e114822515dd06062778af08167007401888830166091c480801d005e00c42328559160a24dc22382708167007444181f3003a220c3808031048e1e8c059843d112502ce00e8883006222dc12387a30d621aa498b83b507b23ee40598315119247fc58283570c1a17b4178818104d62ac2123c709192e4c24123443d847a10f245bc01d110609c2449caff04822da2441c6ff0e0223b403f80c724ba248a0c8c6a90e1209c437981910de921f63838de10dd521e62898604908748d440788428733203c91a8f530ae60e62435c64525cd216609181eb2649210e186869b228920c6322826b1bb24d423fbc0050c21179e2f380e887b7047c7dd432987b601e2170cddf099637ec79f42bf97c62fac32e8be684330b8499a82bf065208623e6c2251595081e00282068f5b380c33f42df8d820b7a3cdca1504d628e23c3c1131a311e06259848519510fb622283ec89834abc94b84c10f36226a3b3c019127117264b4819f21910b7e32a91a2817b0b7c05e9222889b3f1c7448161205d0f5671c85c9089a0f523a6c05f00ca3b5a0f2c1e5025e13a443e474181d21b8e20b93528da33bc4074468fa5da0c42345d387142919f62bb85b28cf7447c26091248ce7264c1ea84450b93299c8348a671ab23eba0c9c6e509d2064c019458982ae0694356824884bf1adc7fe825e892f24549168da2834b1b942e44051814a0064028849680db193c360806d034902ae50a8a57026616ac05585888cdf17fc462465f8cbe170427e449b8252126c90f8da28ccb192c18d42578c8a095a32fc40b0da233ea0dcd21b037118ce0948c468c6304a4621413f872204fc37188ac8c0f04a456845df8452423a2e6c123142917261819310898b0794262458395ce07ac50a454b8dfa1be451b454986420ad2252c57b094914862ba895a8a3f19641d6817303e114066ab81f700a913fe1c88e8489f71aa480a44ed8062405a261c2330131126e0cd874c878b047c1e2446b86ee0e5c899870104da1a7c87e833d0e650f161e284398c824d6a1e2c46b0dde21bc21c83c480d319642bc8d9100d2))))) (q (q (q (ReplayFast.packedGroup 6 0x42a46c58d8f00c23aa449380eb00de0bac6f6848300a6136c88e8007100d01be6c78d8b006a018415591f305523852030c17f12124c82027c03502ba326c02090a9000205740fe81d3206e075401a8ea902c23f840be92b0808700d40ae8c9b006a0104854815d1b16363c754804300c23f8416892b10cb2013c24f91f2809f4ac402782d10e3e1db2030c0611d51010e01a80412152362c6c780431fc201860b0804b8a3640da021c2d12562128425191f2806b012c0219037006a447475481611fc214243fe404b806a44740ae80010231010e7b380412152074c0ae80430e923f8496580f080873d9c0218fe1034a01048548f7b00f603c2021c035223a015c02091fd215100d60ae8001006a110c22980831d5100d67b3849107e201048548043006a01841dc804a80c3010485483b922360374754805f0922039426e8803101601841df80dd01ca021c6c58d8f00de44a416781ab0396071c81b905520ed01be2d8810a80c30104854815d077e362c1dc911b1d52017c0438d8f1bee4dc40dd9077062e06b41678fe12252060c085404ba236024404980951cea41dc88784a706ae24a201ac03500873d9c079804b21a6449c2e580610086117c88f406182ba01ba021c49100860f3c20080610fcd03ce0ae80f2822b1dec0b440dd897212dc894858f224901060ae800100823aa406e903702be0d1c7f040f380024a7a06ed12702ba010475491230a3632d428b911f223a449422387250d41028664d8f6680df0004041404180de079c0b28fe1095204340ae804120ee04bc02781a91ecd010603781e720aa12a2003d2d30fb9000605f80c300021abc05090a9000e3d9c0798ea9008205740b282b91fc2013c0f24041800e3d9c0798ea901ee444c0209125014242a4891838d022a443c06e82a11c29045602f808b057a0a6a06ec0071ece03cc754805f01ee444c0209125014242a40e191230b4612dc00086b90d5e1aec06e80c51b16086c13d82ed06ca41dc88d8089251d001e08a8fe1014242a406181a9000d045605080fd836242a2078c1ad20ed028607c80fd0db101068918041223a02840788ea926761d4c94b86a1013d028605080f1813e010488e80f3022a3d9a050c517008244748918513223e031c06180c509520c847b3849104c101068918041096a027e289911e8083000489180410a26145c88f9037014203c47548e0123d2027a078c0a1223e00041c680dd018a03ec07c9113215206fc00582bd221e086c1b282828143057465a815d00023aa40b08fe10222066204fc66306ce41da020d11b017e031c062809f21520ff488982c100823d9c07c8ea900be021c000838d01ba144c28b911f206e072c005831702c24dbc70a8fe113a20844088863b2241027e0f3809f1d5203ec1e4409f8076448a020c0a1224500ee289809f223d00de2599120800f00ec83b4001800200dc88f80f11ece001c020911d022b03ec3428065224612d4248811522360e3406e8ce90b42054e0a984da822b03e485480fb2226021c1c6912301ba0b040e08382808303c47b3912300020104241848722420f7c8bf4041800e03ec88980f11ece448c01b911f096a0e3406e811521a61fcc0204115800e00041c680c70186362c6c78461009a145428686bd0bb2004c0c585270b3d001e01b911f0002031c06280bf1d52045485483fd000d098689180dd07da054e40392d30d410456754809f224503c68918001014300dc88f80f31d5203d4854809f8a2e07a481b4061a52e1a8201bc5130003448c89280010b4642a407c80fd006b3aa4003c839222500068919125071a000488f80071ece018485480f901fa3aa48898037006a448423c82e702a500d607c8ea901fa444c01a9123096e0e3406e809f09b6201470a875f10f60a14144839a813f448c06384830922027a030c08700ca448c1c6829b006a448c25b838d00c23aa407d911305820af488d910f084e201c40292d30ebe02844e891208143448c050804121a6083c876836906b502862418491138e0f7c88e4061a24612dc1c680dd018e018440384db0906121c2489121013f37ec88e406180de079c1c6912325a61d5c414815d095205947f0810d0d42066488e4035a252018488980fd215201941c69123013e3294403880301422094333803481430e34969894c813f42a40439123071a0a6a030c08700ca448c25b838d01ba031c0618d8b1b1e0b9416180f10536201c402880321521d5c3af81ab016a16b407c8e15039a446c83b8ea908f240dc01b88292242045404f815d090612440ad911d06764acc8ef863a800f000488f9125000e449489083d301ea42a40e180f72226019489184b7071a0374030910f08b22652030c0f701e6031470a82a10fbd001e89184b7071a037427080f52152019489184b7071a201c40192d300c238c40034061818e1d0c07b9113057a443c161912901e602843f08e1480034494000806123fe4482030d123096e0e340308807100a1d5c3ae875f04c2444c07b80fd01f63d9c75484ff105109868918d8b1b1e0b0416182bd223644a488782611ece121c02090d3041e0f4488e805910723aa407c8501061e42a21e8c3d10aaa1b1483b4501818e02fc1ee845d006611048f785f90225098688780f31d52449c13090d305424822030c38d2246037426d84871ece) (q (ReplayFast.packedGroup 6 0x44743ad880b09b6120c24387311ecd004601d8037206e002c890911f00a6274400a87710eba20cc00891250aaa41dc00790a903a2110c0cf80191a15004688f800b22420f4c25d9037006e014c21985e50076003c854800103ae00fc0088045008e41dc0cf8967003200bc1bb85f4808f003c854800d1fc206b47b38047049e37b2022c4d1122d00fe88f800b22420f4c25d9037006e014c21980150ee21d7423885bb10661ddc20289d1088600ec0068fe10206019404680011b1a44a46a686610bde189c32e855721a6011439e8205007e154483b403f80ca002c890808d001a3f8408183d3008a1cf40ff800f2152075c01f911b03960e2c1aa926c807f0da495b40158016448488f9037006e014c4e8844307a612ec01d800d1fc2040c032808d000e000476781451136198c9c781bb0626449483b911b0aae434c022803f08e21fec39f8203002a443a01fc001012205b40058d8b007d014e0068fe10206002c89083d30976001c0008d8b0fda1fc43ae91e908e2051444d8663271e0c4c8929077223602440b6803f9a9a0acc39583690e5a19e201dd037223e002c890800d1fc2001c7548039124e27443f8936f23d21d6c0578ece806f448c241800b2242003c8548487090a3d9c398911c801f00040378f670076447400784830aa5003e01f9037001e146c01b806f1ece447c029892702f6381a029c00b22420f4c9698ba32245003e00791230b4603bc0059121100e474a01fc00d1fc2003c89185a301de002c89084bd09be20ac403403b806e01bc7b3800f2246168c0059121000e00f44484037801e448c2d1800b2242001c01b911f0076447401e845f1d5100ee01b911f00de00ec7b34037888601bc7b3800f2246168c077800b224200041e9803f223a2e8c9698036807f002c89083d3001e448c2d180ef097a121426d880725a62e8a01bc807006e154a007d1250a2600fc007806f124e23b47b3400fa24a144c88f800b224200340078fe0807f144c88f800b224200347f08443001f145c4e880a1206d002e01f90a9001601bc7b3400b80f6448c01f90a9001644942d184b701de120c02984348017027c01f90a900f6448c241800f223a002c83b8089037a034405c80b5012a000415d80db03c6446c16382c122260a7c4d1827c81a3111425a80652425002e05c80b52246003c88e8445096a00fc85480ef012a001c00081dd01b60aec28b9037037e002a05cc07b2246003c88e8445096a00fc85480ef090644942d18152816b01ec891800f223a111425a803f215203bc241800d1fc2001c26491250b46136c0d3880320ee130482a9036814347ac772407ba246003c88e800702fe3aa499d80530ea500fe01f912280bf03548918ea901d6017c000807b2236072c98580dd0916269c887407b85c60fcc342403f801e447400380530ea64cec754818d007d014e007911d252e4abc3508053223d00fe050800f223a00347f0803f031a01ec88f912301ca124435084b5088a06b49699077100e05240cb407b807e010e0008042807f025c007911d000e3aa406f803f0a26449402091e90eb2386c893403f9d52003c88e800d1fc2001c88f8d6106521d4c94b92af0fba02e433d8ecf0685003e01f800f1ecd018e3ca807880a7144c8928041801a3f84003851b00a500fe0009394801f0f7c04a80070002021c01f844308b6118488f8ea90e9a448c89380eb105212d40208753100e4a5c2168431001e17a407984cb206e145c892806f2152018c233403f80f6448c01f8ea901b214b465a403f801a3f8403790a901e20f7c88f80d101ca001c0068fe1007e01e43ad880b096a1d4c94b842d001e03cc81b81d90a2e44940328087012a000407e84cb01b6018e03182bb016a446a07ed11f096a001c0068fe1007e039403c8753252e10c42f4912681e7001c70091e9096a226c89291bf22fd03664f48f67001a3f8453780fc81a300347f089270e4629bc07e8f6680f70f7c263936080df0034187405393aa40da027c9f314f64572021c45f031a020a01ed33b25b21e0201dc45d224e00ec931400d801a14cc02140378906127401b84da806b3aa4003803c801b00d429b800c80833aa40038757007b20a47b386d900770e143b0400d801a04ca01ac035001a412a01ac035223a00342a691cb030e42a4754803b001a15340c38ea9006a115201dc03d01ce001c03c875b1016448c01d8ca5224900d601a800d026d00d60869037001a1d9c01a911f008215348e5818721523aa40f49122808300046c58d8f0a721b5c99781130bb21d8201ac057001a362c6c787b507ba1084241803520ee04dc01681010222043481b80410b7a40d2020c1c507ba001c67e8441253232c489080d90962449433185550ee24a743ae819d08e60d541418d4c806b003402b8f68801b14a4891800d0a5614b401a400d8a5a448c284911d001a13d4003800114864cbc754803d26761d4c3aa92af0fd203441ff8403223e003c2e380130a26293428d91250b0a4bec81b400d80021114229911f001a3aa201ac509223a0484003848d0922123c7b38e071d52114c3b18a4a800f448c0ae8035000e326c7544007800e0104854815d0002013c2d881fc809f001c01a8041215205746c781d503a640dc0b083ef07123f82021c5270265001e02785a10086447c25a80350082) (ReplayFast.packedGroup 6 0x17a057c0050dd221bc91a80a11f4a003a050c09f0a822e4c05080b7171a02bc05cc0051f4e2a746d58897171e09745ca40b7813e15045c98005267a10245c782210d921a3a050c09f0a86250204fc09f01722e4a04fc0b7014202fc5c7809f22bd02fe5b2861d0a7202fc51880a10c9e02dc5b280770dea027c75140bf81a2088406580be81a3193c05040cb81422d947aa861d171d02fe05b800f025202e45c980a116ca02fc065853914621bd403b8e508197028432b8225153902fe05b8133017214e45c940b9816e3ffc84a800e816f02842958b93016e088411280e9009a2a74358883a816f14ac5c98b650c4a02dc5c786c90dd221bc91a8311024202842958b9316ca189405b8b8f0d921ba44378b9119f64e745b840b78a562e4c0508b650c4a2e0499685d1016b2e545b887b7172102be43782290c1d02860508b9316ca2e341e2861f045202bc54e8011172a1b1c6bb8b90815f18441f58b9510de4d7437486c9171d02865c68985014101561fb86470c4608a42eb879e802b2e4c30d8b07002a2a6454e401597262c1c12086cb0c3635c489f837d1276005402a40a1878a2e4c29a8b650c462c1c8f18b90813f3ffc00782210a6a14e45b28a31055e049c7c783f1199228c403b8b8f0c3a28c4007812702663942037c2211cf9017e2408b8c80ab2e4c1e28b8d172a225c4379235160e3efc73e890702420884368800e809b038c074403d8a620134297803d0c9e01bc04f893100aa33242ed82750b7e1eb202ac03d00de017c02a809f0a6616cc2bb85ab0ac21c64297864f0d0e0fc49069153016a02846008bf711c21fbc05789fc816b16ac6318c4711c21fbc5cf80af85ee0bc42e440a1960211a432189431855027e01e864f0cfe1a1c170853300be015403785b30aee16ac099865b0ac214bc580804d014202d45e58bb1015e0fc404f8be6816b404c80784571c9502be32785e308f60a94244409f8c8616ac01e809f015e0c343e087ff09320bc44cd40af8c861a646ee409f813e18aa050c5ab149629fc52b8a6914c6190c6d183f5013f204c33487ee80f7276c53f406f849e193c037917700be013401e80e921d201ec0378609054d01ee17a80fe80df01bc04f8b59007a015405080af01d231ac110811f0dd221bc91a807b062102be02f867c814301bc04f8b59007a03a411085330a4e244c08f86e91f02237a04fc5270c9e16f403c8cc9007a03a4297918880df14bc01e80e9013e01bc664409f8a5e193c01e80e9008e25bc026853300be19bc293864f07c203a4874811f04e21b042ff924f0c16068c3d686e50d7a1764447823b1f6101ee237812717e901e696785dc809b14bc02a803d00be193c4b285dd207616fc026867d0841016e17f8a7280ab164c02a864f00b6101c664915f007a14bc037c5272315016e2c885950c9e07c202ac03d232614c429780bf012601540478017005208c402d89c5131e27e40fd88fa80cb165c2cc831e807b017c2bc9337007900fe59b8c51159900f602f85d30af2193c360806522be00f438d84fb0d661ac435a81e109de085c01f403d80be174c032915f0af20dec01f864f00de00f40a1406f80be174c327847680cb017c2e9864f043a11da031c5bb10d5017e02f864f0d0e16c42d786c107720dfc7f9807480bf193c33f86870b6216bc02f86c106fe0e1490383b900ea132c9a640618b7e178202fc9f30c9e0efc2d880ca80b315d409d4053a456295a025c6c12111011e10790b0808b08a41128af08087091c6b5400d84520032020c24721ed00fe32884ab09b200f607b92be807715cc55d40398b560b6201bc6c108f900564ff817d06a607dc199400f801e093c564401185e2194c1bd839d118635bc36f83ab13fe075c0d98548801f3ffc0078c2f0c92089c0088c35040e0f12008c00f185e19240088c370dee3ffc4c281471665003e00a8535001e00544c2864f050a2edc30e8c311992457c43c803700b2493c2ff9201256a4d84441928310d2308a007c015050a00e436a8037001e064201cc015130a2ccc62887c10f42089432792c726e614d41338001176e01dc1a88a5c806f261432786c10b7a457c302860b0a3100560088c371ffe30d400a80051f7a19146194015986a2ccc3408c35166630c430c8952802330cc0088c35023e089400a82fb268a20043dd8c2f25ea4cb496a8c3106fa00d62dd89c110d50056008828516f60e5c3bc87c9002a2ccc6b786df016e09640cf401586260cfa008cc33130a2ccc62887bb25ea00444a282fc80231b4c35f828516f60ddc393400f8c9e457c66485bd082a116c1ca860c801b0894508400b93c642e2003c8cb062100060008443002a3aa4008800b2242001c22d9123223a03ac99d875b1016209a000c0151d52000488e840f001a449400a8011008247a43ac8034801b144c0084001a24600440258007002a3aa48938457001a3f8401c80eb00f21d4c9578757003e00441ee800f215200047678663039a41dc89284cd2532017c39040158022003c02190a88023004488f800f2152002c890800d1fc2001c891801523a23aa4493803901d6018a00ad123223e002c8908d8b1b1e168400a80371ece03942438497238100de0bf8061094228a200ad1230016448488f84bb1d52249c00790a9001644840068fe1000e00e4075803d00f2))) (q (ReplayFast.packedGroup 6 0x59e12a882c82a70c0486d414b84d20d820a4c229044a2af20a2c1231439029e05287f9014d050e0f590d6824b15c4114864707f605d208ec6f910f9040617f85cf22ad03ce2cc84f1265103be9a28014815328dc0778a33023a0054054856f0bbd03be07980ef023a0402079c0ef0ba228b432a8f55044216f4079939e81df02a40038a35028628ac328814501de28cc4c28a1726e603ac465813304823fa2077c14901de28ec3668a2f023a00540778a3b0b0204944b04149823a001c2958ffe828b03bc51d8a350cba28da0a1c0070a5628b408e801501de28ec29a810b0dee0c6c3218a36823b14c400340ef81de005408e8527145904760778015000e151c085803d146628bc0548565067228da077c0ef145628dc321854b0ade001c4c28a17028e093c50340ef800e19446688a35146e16ec2b780a90bbe28cc83c82d70cb60472054c00701de150408580a90c3a28d2054c0a9146603bc00385d10a7a040600a932d22be28ec1108101146d03be00380a9146628b41f1861d146a33248af83f1118102a6003862307c5001e0778a33015228ec51c8a37000e00f400a40ef815228ec51c811f112e21bc37b8399145a049451c80a914761b1c37b883f0a4e0052054ca3901de28cc11480a8828305cc1d6827e8153047c05481258c8228da077ca3901de21c40928a17026f001437741258d961dca077ca39024a04dc01e8a1705f21b2c07790ef145903be92080ee826f049450b8a39092a03a2092ca2f11461bec01e80150ac6049428f8a0710c6191451b4125807a00542b186fb145604ec0088a06823b261450b8a350216093c30e87e3140d04662db879f0452185c6e4410182021f2c08c856f0c05046600386f91472281c51583e30a5619945164101800e1be40808a391456190c4e4852b1459040600386f902024d1432190fa8203295c9a287bb233226144428a1b0cb60402003c11f024a190c08c8007013204dc515400782320494320811d0e2a1f4491a811f0282001c519934504421fd413487eb14c9001e0928641023e047491a8715023205042d081e1023e1b9c1bd891b02860884934800682870dec0f0891b065615320a0ca11140e4d14838822102421b4444c411982820494320863f023a1c54407824f142204640a18a0d1132368a0a1c4c5082e009425241418e0204943218641023a48d408f87cb0132294c4558221045a225c8779397061621b45278a1b05ee466412f8d7514aa19749aa8a50826f08849344125823e1be4363883e823b1b1c6e741198e2a283a089c129022308a4188824502ce1f0a085ca49022201c4320810b00ce261450c852b0ce228fa088c10b00ce04441278a090c8a26140a38a18822300f42b78a42821b1904759410b9496047c033810b149a1bfc009932d007a291c52186c921de20fc51f86450c86282441d8a3c8217047c44b86c710de042c521803d00e219042dc822907b5042e9ce8a3d023e019c877883f0e2a28fc3208a0900e2041e1bd81e1123504061c0914681ff08ac324860281fb1bec4e440f387e20ba2078c22102421b42077c4170a5216a2075c2970dc633ec12785ff26f1038e4b5893481bf04940a540dd8ae20eba06cc6c30bd503564b3811c81a3030c08340cb825213940cd889d135a227a060c1230ade4362059c0b325e102fe01e80708173089482040b5964201c405a80b9143200f458b812306221f0c41a846d162902e6112824f150d02d60388b21007a240c29c8b1f102e43bc589865f00ce2b947594071816a2abc05c8985163231443e1881500e22ee445e80be81731a4c5ee86c726b202e458c80b510a502e606080b50ea202e2060c0710ae62ee2038c0c100e214f45ee40718d2601c45b380b520de094403389a11d65030605a8aaf00e22d9c83782511756019c5e7856d0e0e1f1442f80b98d26019c4c28eb317b902d60388b670e021a4c3298379016a2c6436780b917ba1afc866856101822ee42f58273178a2f3c0b8858111722582060c0b51632241c3e18815025202fe6d18bc481731a4c0388b67023e225c437923517b602d458c939d126a2eac83788bc816b01c45b382dd130a29145ed8bdd016a1c140b88cab20de2ee205bce35033d02d60388b670d261b1c00286e910de0de4380939d1f7a2eac06784ac80e302e417d8693016e4d143dd87c7016a261458c86cf07020c8c11e80bf06a20abc1198a4511120bc40918070817f02e405b93450f761a4c4c28b190f8e0e0447583d717b102d605c80b7268a1eec97a80b5069a14ac45e8fd3069e04ca05ac6931632417c13487f5155e02d45ed40b7816e1a4c4c28b190702088417887830fea23b41348215197638543e98351243236fc52240b986aa1a4c5ee8837000a41c445e81230a5a291205bc225155d02d60a08692815f3ffc55d800e814316ec060409f8c86366202fc81f13164b5200ac09f002a02845c980af171a017c99e800e80bf00540508b93015e2e3466485bd013e373402f84f509f2083466b40af80be2c1c31081f8814314d404f401580be027c5c785350029017e04f805f0a6a2e4a02fc0a1001e001402f80af171a3e9c05c8a9d10de09745ca86f7073102be02f800501423ffc04f8dcd265a02d202fc005171e1b24374886f107a0284007809f015e088402f832b04522e3202fcb7101d2) (q (ReplayFast.packedGroup 6 0x1bc62d82291eca3192037c07b18ce1894377886f246a022c037808b00f6319c31286ef10de48d4074803b1b7e30b40958a6a811701ec6338625011600ec3a08c2c811701ec6338221014629ac0458c610d92048c84040a380f6319c31286ef10de48d41109345171607b45a4408b969216f403d8c670c4a1bbc43792350bce08849a28b8b01164074616408b80f6319c312803a80f701ec327807b014626145a482f90a72359c1f8852b0a6230b47ff808a814701ec29c8a6b00ee318430e84430c9e1bd4051831315d9028e4c28b488137049c421407b98b601ec2958c2c81174674535407b89ea01ec46e808a80f713d403d408b8a6a2f341fc86230222049c535808b069e2d22045c62304521e9c632407b985a04a446e8c67078a247c002810f06b21ba4381839910dd002e04580f911da01ec6cd800a80f7022c07c807b2171022e03f8049010623b47fd818d117d01f62d5800509d901ee476818713c501ce1148c7e80a730f462c80e316a500e601e89b8806f49b40cf80190145001e127800714e200dc52b856d14fe1be450a813b243200e4134879b12de31445124039806e295c53f86f9044a05e201bc039000e29fc01b8a8320de014c53b85d112da04e42dd865d020e28543cd817c80a729fc320803920de02a417d80070df225b44338707043e1f143ec816f142a0dec30182f1044229a40a587b2806f00e42bd86c300e6285453f865120de02a40298a770d161ec47b28cd1027214a401b4053898a05cc9b09210807329fc01c8a150c8a16ac0038fff0df21c1c3e29102807316ac531803904420c443e188151b4629a201cc5ab000e3ffc53f86f9007229dc32087070f8a08a41884039846e29fc52b86430b56001c7ff86f908ea29fc52b86430b56001c7ff8a631606295c53183f107f640ec53b40378c2a042a003c193000e01ec01b8a1500a6149c2d58133015600e406280c7015a03dc3a1801b1fe23f5c13e82871fd900de003807b14d2064c01b86530aee1b0c06c8db10eea02a40cd858b1a7a05fc23f8031056d00de01b803d14ed00de531800714ae022c53f40078af2064c0528037000e1c041bb82df14ee01f42fd87450266065a03eca7f006e001c380837705be29dc2dc8641014a1a2c18887c1109a0e3a01bc0a5006e28542938a630ae629fc3228d62806f02942bc865900fa04cc0c98a690336026c01b91f314ee065e1148cea81371dd4673407d8cb20dec05281930a761d143ba8a690336339c2c5809b00f9064e0cc81a3032619642d5819d0d86065c003419d85f606641bd8193234e068c0908a7f007a29dc11085ab1eea0c620c9c221033a21143e28193033a21143e281a30332088438085ab01b20a8c4b78e7d1449068e11081a3222e06720d1c1a3000e1c040cc837b14fe00f453b864104421be43a28a630ae62b020d1c199044213543e088411816067601e8a7714fe088452b89cf0a4e298a0ccc03d0465065e6d885770b55064e9a280a8814b149c2d5409f8c2e4282046c1211581022e1148600811337b4052858701ee0f1a043c64506e9009601289ef03250096012886f1036064c044808d010e022c0ce809f078a065c4d9409f92de42ec1c8829d1c6a37c4797408b90de1f4440d884f0326022c0cc83c48117022404589b303462784837898323421a5c04f41998326047c043884f0fa218e40cc83eb217623d471a8df10f71021e427881b0fa2021c0d186390331068e79d893e833b206c3e88089011a068c79d819c83471f4479d892c810f064c044808d0e020ddc0438639137a026439d80cf133d021e1bb87010326022404689b30e7626640678098804b068c12781930c9e00940d48087008e03a2043c6c10c9e36c40c980250352047c04680871f06193c2508f61200106a60c9811f011a022c8a640258f4a00920d2c39112de0ddc14e87df07860d2c0c841a390de093c3e88f3b11b200f400a87151295067639d893283333cec4a541978e7626620c9c1930a62064c0cc81a313ee064c31c885710aa1f640cb88f91e7606744a889a50e0203620d1c9f70e121c5c0da85730aea26944c68745123623e40cb89e4833b022404387910f9d066601e89e4832f021c04586390f521e620c9c08d0112065c0cc89c30326269439d88230f26021c3e74193832e06640c9852d119d064e0cb81991386064c4d281970332270c04386c3033a280412781b910b2248413c8950833b022404681a3199d066629c8199033a069429588ae834b06742b1808d011206942ae855f0d2e333c2bf808d011614ac36b89ab21fa1f6c496865b1e761f54426863d133d069604481a390461e4c060419d8252251a0ccc539010e22d44c281b91215065e4eb89af0a5614e400788bb0327049c4a3419187262464797418b930e113205dc6dd06f613dc1cb859d0b3644cc1d3835f0e8e07dc79840a38bea0f2c1b84057855e09c2013c057004d026e2bd80a2804f009c097407d9c0e282c03e40278136009c162409b805e026c0138019010213cc0ab8303005e1b9436084d30d5a06940f9804b0175009e1a58303005a009c01784f3003214dc04d81870d8207cc02581928307092469c842282fb191433b41758a2205c66c3935d073a00a432783ab0492352c2ee86b913d905b638391e10f8a0bec1888225154505a69c981eb0019) (ReplayFast.packedGroup 6 0x8c09b886f246a203405880888047022c03880950026047c01186cb0dd221bc91a80b2816b4e5c078895681673ffc4068def19f50256009824f011601c40338095026e21bc91a87e50ede02cc32290ef002e2aa2059c071156643bc5de80b1844a262467d4095802601c408f80230d961ba4437923518a22a5c73e893501e22aa2045c01300ce0f1409b88710116218c12780d281174e6400940898ade2ab2011c00b0169004e0448013217606541c88bcb027e41541a5810b0246008c5ea81eb0f1615fc2c0909917d5008e044801312de09a45f3839105fe00f4928813b00e24df411482bf029e2072009cb1f05f202240098379011601c43808229012a2efc0678be71262008a04ac08b163e0be44244013811601c455a8649163e2f2c03380131762159c0a34013811601c455a8be70b7208ac58f82f900262fac36780891796019c8378bbf09ca04a4656408b963e093c55a8bcb007a2f542b1806717ce19140a340898112093c55a408996da2f2c044803d17aa158c0cd868d17cd02265e580710c9208ac0db407580ea171c04480131ffe188c1fc81128113002c29a8633088601d42e3871d00e60c443e188151b46016a03ac00b188e01d40d08535001e01d453085c70026002c623898516721e7c8d9814280eb002c29c8c4680cb1c0c095404d9422191453a404992f63e9c25640418ca215e499b832125c64752014c003008214d42898013009242dc0148274809314d400980410a260d442a2818d0d2101067be83b71c2d00ae1198040805314ac20f400b849e002a00bccfb0a5a19bc008c655009a15ec3688417095d002e0518029002e1c74005844300b61bec0158137002221bc91a80490ac61f948778065104100ae0158075023e005c1e283cd00ca0f1437384ed0dd221bc91a908280cb14a40054049a72603ba015c537001500a6297800a802f00dc27b859b072e39d42ce835f06ee0f1c36e83a70e8e03d4058808b017610bc37380b72599002e1278017001611ac261400b802e002c14980290b2e166403280b30f2e0cf2014c00b0526005c01481f50d0a0ee439b4029802e174c261401780ea002c1e283cd0026005c37688710c4a00a41e28b41102205e2014c00b078a01d49cb82f9079a4894877800d0a5a1f3200bc3c5079a124c5708adf1695002e2d2839d1186001403a86e70986005c00e800b07ca32bc04484a68017004c005834b098a153200bc01300ea230c26185a5000a1b9c220800b0696005c0409313009216a200bc013000a230c03a84410dce002c1a584c3002e169473f8d6f073a1bfc70784630a1a153410c841909d227b2005c00b089d005e01480170056023c04a82390132129c1b7842481670c7c3424079865a0e7c1cb82d51cea0344555407599a21944336888509850146399835d0741012e08f8fff1132222c0d04003930a000c327824f014621e402580d70e51012e001803d0c9e0cda001c5390a6a26144f982f5049e028c32786c10b8e1bd40bf821300ea042c05a80eb1d260a5c37883c10a56012c30293730166120c0c38e5f0a4a1acc35b807922ba1e1c028823b26d6000c888818b136212c407284dd01aa200c4e9811d047e3f747f14187930a4b2c059864f049e05fc10989f301d6012c30293730a560a5c1e08e930dea0bd40288133030e035c0ad85ff065d061e4c2864f13e603ac127817f032502ce3278985007a27cc29582970dea1b04059857d0ed101d64f9807501d70ed414b4075852e2614127864f042605fc37a89f305ea0bbc36086f10782061c075804b032e035c83c82751b7601d43b484a102660f549658b250a49065e327824f02fe26140c9c2130096181405191108097193c3d6843f0a1e4ad4025418793e61b0432789850dea02cc3b4803d0a5615f2059c1f3076a02ca0bfc01d249e4c0c20592fe82fb04dc4ac40f79ffe03da095c005025505e637d8cda81ef08ac07b41778c6e0cca0b8c9bb074638320b7c03b159d052e09b886f000a1f947de86fb00dd04ee1278894825721f4344869525dd00de36e837709ee1de41cb83a70b3a067c85a8036804b00948aa4125804a344a08ec0250355044660e8ac304d62dd2087c229000a043c4378136821f20f491a8f65268a0fac3078b6b1566049c38083790b1a2ef2083d1690e5e45ba06ec3fb0452191c09286990d36175483980dc81f30ddc305836c81ef19241f440d9855a36ba02dc06f00b602b400980d90a6a31643298add045619446008c630a52180461540d980de016c05680130a6a3164294852f19a204e4631864116023ffc4338841013d02b612780a381460ea40b882928147193c8bb866b0c1239d4199405b80b60364117805b015a2f0c07b8741014503de02d932d178e1b24360822122162c5400282790149036602d811f015a0b5c04c85210442093c06c89bf064a047206cc3a900b702b4009811f01b20f1436f839d07564d7407b837b05e2004402d865302ed03de11a841b0bbe2b6a06cd0ef0a523092056c03d0a5e004a055d0ef158d02a68778c28814b1ba4437923501520c444db80a481531ba44379235268a43bc5bc40a5823e1ba44379235268a2e1c9ce8b6e81472ed4232891e8117090c04c407b835e0a62037c07b18ce01bc29a8bcc80f701bc5e690ef0a5230b2037c07b18ce1894377886f107a)))) (q (q (ReplayFast.packedGroup 6 0x11600f824f0c9e084c02285bd023e013c13880e0808b007c32793030dce093c05180130e82047c3d68045008e155c2ec85c5020d011e00f864f049e028c3a08047023e08845ac803d09fa176c02782710d0e012407c92b90a4205c2024c0010a0a0eca022c2f5257d007e00f8051078a002c024886f246a3744875804480a3149c1e2801f00b217c400983c5003e004402c800b009221bc91a836b05f21b2c00583c5009221b43e3832710ee20d48cc886f103621c40bc8051004b158c2c0886126aa233448a8363070e169c01284bf034e333c2ad862709ce11c202cc00b078a012443792350c6a4d447248011078a422c5a58b09217a16041bb869b05ee2cf2024d34f1161007e1e2852d0a66012402c8b35003e247a02cc00b078a14b429988b3009212b40088581111a346c0c7863f203d01465aa813114f101261e28b4b1fce003a022c9351669010e206841d09d1008e32488da802300440248023008a010c09b8871001601bc37b824f15aa01645fd886f246a001494a80af20de0052024c03d00a2093c0228043001601bc011800500ce052c293804880a3093c02280430046002c037803d15b61fdc62b40118b420114021800b00de008c028814b1ffe1484127906f083600443fb882e80a30114021800b00de008c09b886f0e0a014402d824f0022019c5c38adb114a315a033c7050dee04348214011808a010c005806f0d8e008c00280a50442004404c405b808a010c0548645049e02aa028c0230dca0bfc1c890bb06ee22b482a8349049e461a022c9850045010e127800100462b740218139008a25bc13c8c6304d201bc09f8087044a0d2c428800724322d32022c04302722b740118b89008a31640ba803d00de314c12b8c62808b010c09c8add0c9208ac4be404395ba008c1048b89008600f462c864904564d143e087bb043e4bd4631826b26f601ec30140439712314c02180ff18b1010e5c4915f0442318c322860280470114021802300a22d1c62c8c2b05f2019c17c805b0dee19343208c6280cf0fe43f74051804601141e290ef1849008e0228051078a2d040388c4d023e002c0379397112e008c110886f01321fd43e8906f04d2019a038c051008a0f145a0811f12ae048c29f8a6480472b5c005806f0d8e22349cb8897107e21bc011828d0fa241bc033d05f17050146022804318b2093c0218b4715ba08ac0338e7d0f822104028853b0025019e0218add168e314c11586491cfa1f0442080670e3a016c028c62326ce318a022c043008a2d1c17c824f007a2b74629807100a2028c837806f17122474631405180e2010c1278add185601448c08b4705f219343228c6280a330ac094824f15ba271436e932d18c600dc09c8b890b7605cc028865b106101c6021803d18a62d1c1278add0592028c033d181028d0116005806f0d8e1bdc127803d023e01149cb80b5044a02aa022c11f025a2a344a78b44808714c429c8535002614ac0228b3f001e0be43f783f9008501162958fff00ce14d4022801280cf14ac29a801314b6287c17c87ef07f2000c532404591ce050c3bd9235013624d4598404380063132018c64f06563734208840b060a18a2011c973059a192455c40018002235200fc12916690006011869f003e0004351851b0c19007e011801f00021a7c3538345076a4df2011c01f047a0b9436086bf0d86008c1e0834b066200c46ae8d230086001c09b88750f42099411490ef14bd010e38887130e1e058c0af8cb70f7a0a52018c01f00460cc41a583c10d821afc002800705e208cc1238d471a1a058c0af8c9d0f7a33aa011c01f1baa001417886c10d7e08cc021401f8d820bc411986bf003e37546b5811f048d007e17882f51b120bbc3518001261a036c03381bb06661b0411987110e261afc361870f076a0f041a9815d0a6614dc7ff8013003e047c6bf8d231aba379c9a58045272606241478387066a0a5465b810301ce049200fc6c105e208cc35f8247003e35e40098457051e327200fc6c10d7e0c52000c6c105e20004049808f003e35cc0188d7f1b6a3374005828b02d623dc47e88f30cba3862000c07100020c7c2fe80230d490006361800101f60c7417887110d821afc119817b196a326c90384c3048e35fc03e8cea80e3000407d833301ae1c3c88840678e261afc0a8815906a6265a011c4cf14b1000635f80670d820bc411986c30002001c1238c9d1ad60f046a3816522090006178802300ce00043608233000a35fc178802300ce00040028cb7000a008c1298d9e80031afc360823306a6329c6b582530001019e01182f10d821afc1198537029e09ba018c2f10d821afc00f8d73269235fa011c2f10046350416986c10d860934124801b005a00c40338537026a01c464e8ca7001a0cc41e08c9304ee3262038c53705e201fc002807080ff0bc436086bf048e001c6b58ceb02ca05841e083311a1101c63608dd51afe0cc41e088d10019019e36086bf0d861c3c009814f084a37d465b87ad089237fa011c5f701f6006c03f85372405004e00985310046004c29c801300e2004c295810b04763ffc11480671582190458e8bbd1b2a2f22038c00300e1008e4c280138026008c04480bf00ce0f1409b886f0fca1904087810b073214fc5de4089802602249cc8070811300f4011c24f011601c404a8fff0026) (q (ReplayFast.packedGroup 6 0x3c2dd801f0a52028c0a78005015602646e480b8803f007c01d80650dba032c008401f80ea02bc00f8651044a191401a803900c60dcc32d90c0806b01d405781190146001200fc075015e02540258073049e01bc62887c10f7621043e38e4d07ae00141be8035003d025605680950177093c0554095800a191c03a80af12f200143cf80948173478c04ad345007101d633686850f924e6c06c8173063d010602085270a6200f40028095049e01bc115853100ea003c32080fd002102562988011001e11a4298800f007a0014297924d0a9e004c04a80af0cb618544784095801e004c2e3854f249a149c008865b015e18541278041012a15ac115806e8083153c33a86dd02e615e407980408043135c0094005800a0082015c005005502de0028110816b00142e640b3800a10f2003c005000d02c6002816c815f001409c40ab800a091a054c0050b0502960028606813f00144ba406b800a01aa04ec00511c502660028980812b00144ae408f800a277a045c0051321022600285aa810f0014949407f800a460203ec00518a501ee002898e80f300144ec4075800a2fda039c005165901be0028ac280d3001459d4065800a2b4202ac00515cd01360028afc809700145ba403b800a2a8a01cc005161900c60028b7e802f0014549400f849e00440028af9003e00841158017173e4d143e28981001e46046a8401f807a001400b8031188e31d40078b9f003e322a018c52d000a005c5cf8005000e00f40438c74803f126c0084017800a005c63a803d000a008457c801718ea0ddc3808059183a027400f80130a760014623863301b9007e002805507ee188c5ad90f90f39005e00b896f21760e4444a801f0696042200fc005002e42ec0ca8af9000e048c06080b90f1d005e0028017188e18cc5ad80e30021005e0028b5b000a16844d4800f15f246040a3906f208d003e05680050042005c63a800f007201a44c0400f800a003c5cf925116b6046409c807900dd005e002807300421bfc2d08075002e0c1c5cf93450f821eec42092f5013e04e49ae87c916b60df48b0819b0021005e0028981107626e2007c527000a004404a8c4680171c0417f803e800b093c008800f0ad200c400f80050016005c026400f806214a40074031800a00ec2de80310c9e003c8b282b50dc100ee01d800b00620014127807a8077002c01d92b90062007c7ff811f049e012c032888b1ffe4ae45ac811f00fa2dcc706407d823e1bac82e864b0e9e2caa032d2b9023e019457d8a910e9e2a82032c17d10ea212c7ff8065049628145624065954a221c542404b823e012c55f8af70682347a025d2b91ffe047c7068341044500ee127801f00620014005864f00f615f4023402f805a00640178588806304dc4379235003e3ffc0189295044a0194188824f026e21bc7ff803b009625bc85d839106960532018c005049e04dc4379235003e3ffc005811f009a00c40b786f900fa00ec9a282fb0442457c995813710da466443a884b0dce2b4c56686c70b76431432e8f990be615fc271842b19f101f6127813710de1e3400f811f2176065409f834b015e43bc0608a0c807700ec3f2404d849e04dc437923501d208840d2934525720e8c3f2403b823e00ec54d864516f9007e01e8005800a022403e824f001614a403f801e800b022403e824f023e00147de808b011e048c026408f849e01f408f889710de48d418885272725022e008811f112e21dc41a800508da0136296804c811315a4008407f826e21c4002888d0302218a03ec11f001601fc01d811f000a30fc03e8fbc80ff093c00285030c8a2a0203ec005095901ee018800e800b093c1e2813710de00141f58439078a04dc43792350b8e130c11493450c1e2a8483788a680a70fd40094037a326082a010c037187a04a42b98053004201fa01bc527006d014e01b8533011500de01b8007004202245cc403782ba31b40108b99006e320c008849b188230f2010c03719061bdc0088021000e15a40298c6d01be023c03e8c3c80a7093c010800702460124293805280930ddc09f90bb05fe0e443729187059500860f68b53002200dc64186f70ad200840248aef1302051a024c1ed16a60be4380803719061bdc02480390c9a149c61e4021802215a401b8c8318da01ec3eb8c3d049e008204ac6dd019500de63f89e7006e02545cc403786660bd427b80371e62194c1f34095802215a40cd868d049e2bba047c12322e643545a9878521b1022e2938a770022022c5cc863f137215e4023408b987a048c470408998da021e42c801080ff358c5cc407b849e01ea03ed06f137101ee64190e70dee2bbc0f6906f16a626440a3402189ca31fc4c080ed02f200840ca90bb16a61b3c4b0862d10b5012632c8579009101c60c28d9a80030004184406f80021b6a033c0011f2d0176000878880b700044e54059800209b2028c0010ed1012600091f2808f00046d840458002477a01fc0010d79009611487cc801f007c127811f008a004c01e802519920fc400786ee804b007c1278045007a047c0058b590dd202bc877886f246a00fc0128b390e2a2a2a012c875109621bc91a811f001609044048e4918a2148c453400f90ee20d4436919910de206c407923510e2004402e800f02f200943228f6305f22ce2012c00b1516239456980251c91) (ReplayFast.packedGroup 5 0x5a004c00b000614b4005824f000e006c00a8413082e10349898527003a002400887750b1611fc42e803711ad00760008091012604f403c807b02d642ec05780210096008a004c00b0c9e103437284eb008600246ba802d02ae00bc282869d00ce0d2200ac00b0c9e13ac12786e50016006c00e8527000e178403085c1004e005428385290102016a013c00b09d6093c372801b003a17842de80af0b821ae40138527001e001c294850b010204bc00080470852055c017805d07760ef41d8804b0692060c94280c5014e0a44054804d0cba3a3a013c709023500762ff8231025e0114385850a803714a40058027049e149c00d8015003a001c2758c39055e219402dc57b00220a0423f81230096003c72080751c95009e20e903a8047003c7848ec70cba021a005c52b001500560f6896f0202064413e400b801615ec127808b000a14b40038529049e004437d857b0aee15844408835002a0154037802107b1005600886fb0ac2218c90c852d00ee001a005c52b0046002c000808f003e093c00284eb241e007c090803b0132358a005c5270a520004127801f09d6002c2da80050046016c02a804d0a5a1bdc0038027002a01f483e8d7d00e600842e1407d8c7e011a00ac24f000a0054837806e80e7080404b920680b7000400f800509d6192411591e700e5008e275852b0a5a142c002800707e2016c3248023001616d411585d5108a1f1403bc1232195008e00f8001011e008a02dc52b049e000402686f70a4e13ac28583f10a5214b4003801f016a02a403b8099013e218c02d877c80ef093c000804d0dee007c29380550a5a02a404c8d16806304a4018407588d202da039c07f10c5018e299806280e30eec6a740638a4e14c4044405f9ba201041384013927a004c4fa400b8dca002a009c44b0025016e22b8012809701dc00940418c46004a01cc451002500d600091108047483c002401f813a149c03e401587ee004a000c3070002261400f80110df60c1c00086df00ea0104057800f015a001432080390096005401d8563004621fc34d88471a9e00d4050917b2371012e00780ad000a190403a897f015d00e60f7801f860e00040ba83070002261401c801e806b01bc01a804a80730c1c00082f306f61d2c0a0401f800a01d4020800f015601f484780050c2e02ba000c01f0a56000447f865102ed00a671e825b1f9d000600f86d30072016c00188ed00be107c009802900ea1bfc0ed86f300e21a14000867280b7017c00f800300ea02f4020857d00b608cc082405f91fe1daa01cc535003d00060008e02806b08ac9a287c10f76213497a82fb00bd007e1278075015e))) (q (ReplayFast.packedGroup 4 0x2c11980ab00c601ac20f83a51fa9002e009801104420004002800b049e0022009c011049e06647ff401180223ffc1278001000a004c112804d0dee029400480b080270044127800900263f4c00acfff000a180c01840139ada3ffc002808c802300f405d80631fa614cc099400b811e1c1c3e2800a801f0024047400580220014320800e8023093c0088009002a004c01d4015802a00f400980650936015200ac00100260132005d34500620c42004c007009200240058011002a007c5bb40158df6007c0a380a48017001c00580130149002e003800b00ca004e322800e80170044003804901c6002600f80b300d20044272905100160c42003c52b0a52001c004804100090026296852b00120d4c003852b049e00aa003c64f0a52002498180070a5a40ec6648f3f006a1aac2e080cd018e035c3d6868705b610ec0ad801913f5001e294852b002a149c004852d002e004c00389f326260d4c6fb8e58802714a4296851d0a36005c004815b022e004c8ae86b122be141420e864f222a1a1c9c280511405004e2ec81cf00ae013c00940178a0a14b420e864f2606005467d85290a56002427580c901ae005c28e81df02aa4ad4309803322ba084401f40178186258c00389f306a601b472c4015802a14b4127866e802b142481d400b844a) (q (ReplayFast.packedGroup 3 0x37440a98898801f000400b801106a2001c099834d0016003c1318c971fa10066000801106a2001c0998fd5001643fa00bc00100220d4400381331c7a002c7514015800200441a6934b086e004a004c011001201c402c4013800e0092008c2970001003e0b380288017000402080031ba10026000853500021aa437983510e1a1bfc380898500160004003813300060022005c1c9010642dc1584009800e017c3b24005824e026c08a4001800e093c00480110002093c007800900163ffc00280b08023093c052800b044a0052005c52f007a093c00582330156018c00886510af20e94676805900a21e5a008c03d049e) (ReplayFast.packedGroup 2 0x8535049e0004001800100220d440078007001a004c02580530ae6052400481690009001e000800f002208cc1a880070266005400580391fb10056000801104660d4400381331b023f6c0318dd101ee2262007c001002208cc1a8800702660d3400a8019196a02140078fdb028a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40314 : (runProg 6 (evenMask 217) (s40314,get4 s40314 0) p40314).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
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
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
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
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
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
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h20 h26 h28 h30 h64 h78 h84 h90 h96 h104 h107 h108 h109 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s40314 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3677,Z7145,(R u1 Z4 1)⟩,⟨(R u1 Z814 1),Z4731,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1735,(R Z5730 u109 109),Z1735,Z1735⟩,⟨Z2657,(R Z6648 u116 116),Z2657,Z2657⟩⟩,⟨⟨(R Z191 u84 84),Z3874,Z7337,(R Z191 u84 84)⟩,⟨(R Z1074 u117 117),(R Z4900 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5859 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6782,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨Z387,Z4322,Z7545,Z387⟩,⟨(R u121 Z1276 121),Z5420,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2164 108),(R Z6162 u116 116),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6869 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z584,Z4528,Z7784,Z584⟩,⟨Z1566,(R Z5559 u109 109),Z1566,Z1566⟩,⟨Z2404,(R Z6395 u116 116),Z2404,Z2404⟩,⟨Z3443,(R Z7022 u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3739,Z7179,(R u65 Z25 65)⟩,⟨Z864,Z4807,Z864,Z864⟩,⟨Z1760,Z5752,Z1760,Z1760⟩,⟨(R u20 Z2681 20),Z6715,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z289,Z3992,(R Z7386 u116 116),Z289⟩,⟨Z1108,(R Z5231 u117 117),Z1108,Z1108⟩,⟨Z1968,Z5980,Z1968,Z1968⟩,⟨(R u121 Z2950 121),Z6803,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z440,Z4363,(R Z7591 u28 28),Z440⟩,⟨Z1361,Z5453,Z1361,Z1361⟩,⟨(R u107 Z2232 107),Z6224,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3229,Z6894,Z3229,Z3229⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4576 u117 117),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u96 Z1589 96),(R Z5583 u117 117),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2454,(R Z6444 u116 116),Z2454,Z2454⟩,⟨Z3512,Z7055,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3780,Z7242,(R u1 Z41 1)⟩,⟨(R u20 Z926 20),(R Z4841 u109 109),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1814,(R Z5779 u117 117),Z1814,Z1814⟩,⟨(R u62 Z2777 62),Z6736,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4030,Z7468,(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R Z5264 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),Z6032,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6821,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z514,Z4400,(R Z7646 u28 28),Z514⟩,⟨Z1389,(R Z5482 u109 109),Z1389,Z1389⟩,⟨(R u108 Z2282 108),Z6284,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3322,Z6924,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z713 7),(R Z4642 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u96 Z1649 96),Z5671,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 Z2542 121),Z6512,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,Z7074,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3830,Z7298,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z986 20),(R Z4864 u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u108 Z1859 108),(R Z5831 u109 109),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2838,Z6758,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z336 7),Z4211,Z7501,(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),Z5292,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2055 u56 56),Z6100,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6847 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z548,Z4476,(R Z7735 u28 28),Z548⟩,⟨(R Z1472 u30 30),Z5522,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2348,Z6348,Z2348,Z2348⟩,⟨Z3380,Z6953,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z749 71),(R Z4679 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),(R Z5698 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,Z6580,Z2611,Z2611⟩,⟨Z3611,(R Z7097 u28 28),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3692,(R Z7153 u104 104),(R u1 Z13 1)⟩,⟨(R u1 Z828 1),Z4772,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1743,(R Z5734 u117 117),Z1743,Z1743⟩,⟨(R Z2661 u116 116),(R Z6668 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3878,Z7347,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,Z5211,Z1079,Z1079⟩,⟨Z1931,Z5868,Z1931,Z1931⟩,⟨(R u57 Z2938 57),(R Z6788 u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4332,(R Z7558 u104 104),(R u1 Z404 1)⟩,⟨(R Z1282 u90 90),Z5425,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2177 108),Z6174,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3197 126),(R Z6877 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u108 Z588 108),(R Z4539 u117 117),(R (R Z7810 u104 104) u116 116),(R u108 Z588 108)⟩,⟨(R Z1574 u32 32),(R Z5564 u109 109),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2423 u43 43),Z6408,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3449,Z7037,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3753,Z7193,(R u65 Z29 65)⟩,⟨(R u26 (R u20 Z879 20) 26),Z4814,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1764,(R (R Z5764 u109 109) u117 117),Z1764,Z1764⟩,⟨Z2723,Z6720,Z2723,Z2723⟩⟩,⟨⟨Z296,Z4006,(R Z7413 u28 28),Z296⟩,⟨Z1118,Z5248,Z1118,Z1118⟩,⟨(R Z1973 u104 104),(R Z5992 u28 28),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2954 121),(R Z6808 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z4380,(R Z7596 u28 28),(R u26 (R u14 Z459 14) 26)⟩,⟨Z1369,Z5458,Z1369,Z1369⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6234,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R Z3233 u64 64),(R Z6899 u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u14 Z654 14),Z4586,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1595,Z5656,Z1595,Z1595⟩,⟨(R (R Z2477 u44 44) u64 64),Z6460,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3527,Z7060,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3787,Z7265,(R u65 Z63 65)⟩,⟨(R Z966 u84 84),(R Z4845 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1822,(R Z5785 u117 117),Z1822,Z1822⟩,⟨(R u62 Z2790 62),Z6741,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4035 u117 117),Z7476,(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),Z5270,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),Z6044,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),Z6826,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4406 u117 117),(R Z7673 u104 104),(R Z519 u43 43)⟩,⟨Z1393,(R Z5487 u109 109),Z1393,Z1393⟩,⟨(R u108 Z2286 108),Z6296,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3331,Z6932,Z3331,Z3331⟩⟩,⟨⟨(R u7 Z720 7),(R Z4648 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5683 u109 109) u117 117),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2573,Z6532,Z2573,Z2573⟩,⟨Z3574,Z7079,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3840,(R Z7302 u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R Z4881 u109 109),Z1023,Z1023⟩,⟨Z1879,Z5838,Z1879,Z1879⟩,⟨(R Z2848 u56 56),Z6764,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4224 u109 109),Z7506,(R u7 Z340 7)⟩,⟨(R (R Z1206 u32 32) u56 56),Z5297,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u57 Z2102 57),Z6112,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6853,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4490,(R (R Z7746 u28 28) u116 116),(R (R Z572 u28 28) u44 44)⟩,⟨Z1487,Z5527,Z1487,Z1487⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6360,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3386,Z6965,Z3386,Z3386⟩⟩,⟨⟨(R u14 Z769 14),(R Z4695 u117 117),(R u14 Z769 14),(R u14 Z769 14)⟩,⟨(R u65 Z1701 65),(R Z5704 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2619,(R Z6596 u116 116),Z2619,Z2619⟩,⟨Z3633,(R Z7105 u116 116),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3710,Z7160,(R u1 Z17 1)⟩,⟨(R u65 Z845 65),Z4778,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1750,(R Z5739 u117 117),Z1750,Z1750⟩,⟨Z2665,(R (R Z6684 u104 104) u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3882,(R (R Z7360 u28 28) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,(R Z5218 u117 117),Z1088,Z1088⟩,⟨Z1937,Z5960,Z1937,Z1937⟩,⟨(R u57 Z2942 57),Z6793,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4344,Z7572,(R u65 Z421 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5443,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6184,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 Z3205 126),Z6886,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u108 Z592 108),Z4552,(R Z7830 u116 116),(R u108 Z592 108)⟩,⟨(R u96 Z1580 96),(R Z5568 u117 117),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u107 Z2432 107),Z6416,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3456,(R Z7043 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3759,(R Z7200 u116 116),(R u65 Z33 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4819,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1790 u43 43),Z5769,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2735,(R Z6726 u104 104),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z305 7),Z4012,Z7428,(R u7 Z305 7)⟩,⟨Z1124,Z5253,Z1124,Z1124⟩,⟨Z1977,Z6008,Z1977,Z1977⟩,⟨(R u121 Z2958 121),Z6812,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4390 u109 109),(R Z7613 u104 104),(R Z488 u78 78)⟩,⟨Z1375,(R Z5465 u109 109),Z1375,Z1375⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6248,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R Z3258 u128 128),(R Z6907 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4624 u109 109),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u96 Z1633 96),Z5661,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u108 Z2493 108),(R Z6476 u104 104),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3534,(R Z7066 u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3805,Z7280,(R u65 Z67 65)⟩,⟨(R u20 Z971 20),(R Z4851 u109 109),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1830,(R (R Z5819 u109 109) u117 117),Z1830,Z1830⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6746 u116 116),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4044,Z7490,(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),Z5275,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),(R Z6064 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),(R Z6834 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u107 Z526 107),Z4415,(R Z7690 u28 28),(R u107 Z526 107)⟩,⟨(R u96 Z1439 96),(R Z5495 u117 117),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2304,(R Z6312 u28 28),Z2304,Z2304⟩,⟨Z3341,Z6937,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z733 71),(R Z4658 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),Z5688,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2582 u58 58),(R (R Z6552 u28 28) u104 104),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3591,Z7084,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3860,Z7314,(R u20 Z158 20)⟩,⟨Z1044,Z4887,Z1044,Z1044⟩,⟨Z1894,(R Z5843 u117 117),Z1894,Z1894⟩,⟨(R u120 Z2858 120),Z6768,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4235,Z7516,(R u7 Z344 7)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z5302,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6124,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u108 Z3107 108),(R Z6858 u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u108 Z576 108),Z4496,(R Z7753 u28 28),(R u108 Z576 108)⟩,⟨Z1497,Z5535,Z1497,Z1497⟩,⟨(R u62 Z2365 62),Z6368,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3424,Z6983,Z3424,Z3424⟩⟩,⟨⟨(R u96 Z790 96),Z4704,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1712,Z5711,Z1712,Z1712⟩,⟨Z2632,(R Z6612 u104 104),Z2632,Z2632⟩,⟨Z3647,Z7122,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,Z7173,(R u65 Z21 65)⟩,⟨(R u65 Z853 65),Z4801,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1756,Z5745,Z1756,Z1756⟩,⟨Z2674,(R Z6710 u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u14 Z262 14),Z3895,(R Z7372 u104 104),(R u14 Z262 14)⟩,⟨(R Z1101 u30 30),Z5224,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1949,Z5970,Z1949,Z1949⟩,⟨(R u57 Z2946 57),Z6797,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4354 u117 117),(R Z7586 u116 116),(R u65 Z428 65)⟩,⟨Z1355,Z5448,Z1355,Z1355⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6200,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u126 Z3209 126),Z6890,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u14 Z606 14),Z4567,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u96 Z1584 96),Z5575,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2437,Z6428,Z2437,Z2437⟩,⟨Z3472,Z7050,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,Z7221,(R u1 Z37 1)⟩,⟨(R Z915 u90 90),Z4824,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1797,Z5774,Z1797,Z1797⟩,⟨Z2743,Z6732,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z315 7),Z4022,(R (R Z7451 u28 28) u116 116),(R u7 Z315 7)⟩,⟨Z1128,(R Z5260 u109 109),Z1128,Z1128⟩,⟨(R u7 Z1987 7),(R Z6024 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),Z6817,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4394,(R Z7621 u116 116),(R (R Z492 u78 78) u90 90)⟩,⟨Z1384,(R Z5469 u117 117),Z1384,Z1384⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6264,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3263,Z6920,Z3263,Z3263⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R Z4631 u109 109),(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨(R u96 Z1640 96),Z5666,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u57 Z2512 57),Z6492,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3550,Z7070,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3817,Z7293,(R u65 Z71 65)⟩,⟨(R u20 Z977 20),Z4858,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1844 u44 44),(R Z5826 u109 109),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u126 Z2818 126),(R Z6754 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4199,Z7495,(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R Z5287 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2048,(R Z6084 u104 104),Z2048,Z2048⟩,⟨(R u121 Z3048 121),(R Z6842 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u107 Z538 107),Z4472,(R Z7713 u104 104),(R u107 Z538 107)⟩,⟨Z1464,Z5502,Z1464,Z1464⟩,⟨Z2316,(R Z6332 u104 104),Z2316,Z2316⟩,⟨Z3355,(R Z6941 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z742 71),Z4668,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1677 1),Z5693,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2596,(R Z6568 u28 28),Z2596,Z2596⟩,⟨Z3596,(R Z7090 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z163,Z3864,Z7326,Z163⟩,⟨Z1054,Z4893,Z1054,Z1054⟩,⟨(R Z1919 u109 109),Z5852,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2869,(R Z6774 u104 104),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z365 71),Z4247,Z7533,(R u71 Z365 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5308 u117 117),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R Z2159 u44 44) u58 58),Z6146,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6864 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z580,Z4508,(R (R (R Z7761 u28 28) u104 104) u116 116),Z580⟩,⟨(R u126 Z1535 126),(R Z5543 u109 109),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2388 126),(R Z6382 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3430,(R (R Z6999 u28 28) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u96 Z803 96),(R Z4716 u117 117),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1726,Z5716,Z1726,Z1726⟩,⟨Z2651,Z6632,Z2651,Z2651⟩,⟨Z3663,(R Z7131 u28 28),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,Z7146,(R u1 Z5 1)⟩,⟨(R u1 Z817 1),Z4732,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1738,(R Z5731 u109 109),Z1738,Z1738⟩,⟨Z2658,Z6652,Z2658,Z2658⟩⟩,⟨⟨(R Z192 u84 84),Z3875,(R Z7338 u104 104),(R Z192 u84 84)⟩,⟨(R Z1075 u117 117),Z4903,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1924,Z5862,Z1924,Z1924⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z6783 u28 28),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4324,(R Z7547 u104 104),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),Z5421,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,(R Z6164 u116 116),Z2171,Z2171⟩,⟨(R u62 Z3181 62),Z6871,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u108 Z585 108),Z4531,(R Z7785 u116 116),(R u108 Z585 108)⟩,⟨Z1568,(R Z5560 u109 109),Z1568,Z1568⟩,⟨Z2409,(R Z6396 u116 116),Z2409,Z2409⟩,⟨Z3445,(R Z7025 u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3741,Z7182,(R u65 Z26 65)⟩,⟨(R u26 (R u20 Z866 20) 26),(R Z4809 u117 117),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨Z1761,(R Z5761 u109 109),Z1761,Z1761⟩,⟨(R u20 Z2682 20),Z6716,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z292,Z3996,Z7399,Z292⟩,⟨Z1109,Z5233,Z1109,Z1109⟩,⟨Z1969,Z5984,Z1969,Z1969⟩,⟨(R u121 Z2951 121),(R Z6804 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),Z4364,(R (R Z7592 u28 28) u104 104),(R u26 (R u14 Z452 14) 26)⟩,⟨(R Z1363 u28 28),Z5454,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2233 107),(R Z6226 u116 116),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3230,Z6895,Z3230,Z3230⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4582,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1591,Z5586,Z1591,Z1591⟩,⟨Z2463,Z6448,Z2463,Z2463⟩,⟨Z3519,Z7056,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3782,(R Z7251 u28 28),(R u1 Z42 1)⟩,⟨Z943,Z4842,Z943,Z943⟩,⟨Z1818,Z5781,Z1818,Z1818⟩,⟨(R u62 Z2780 62),Z6737,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4031,(R Z7469 u104 104),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),Z5266,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),Z6036,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6822,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z515 u43 43),Z4403,(R (R Z7650 u28 28) u116 116),(R Z515 u43 43)⟩,⟨Z1390,(R Z5483 u109 109),Z1390,Z1390⟩,⟨(R u108 Z2283 108),(R Z6288 u116 116),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3326,Z6925,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z714 7),(R Z4643 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5680 u109 109),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u121 Z2547 121),(R Z6516 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3569,Z7075,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,Z7299,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z989 20),Z4866,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5833 u109 109) u117 117),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2839,(R Z6759 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z337 7),Z4212,(R Z7502 u28 28),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),Z5293,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,Z6104,Z2083,Z2083⟩,⟨(R u121 Z3059 121),Z6848,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z551,(R Z4482 u109 109),(R (R Z7739 u28 28) u116 116),Z551⟩,⟨Z1475,(R Z5524 u109 109),Z1475,Z1475⟩,⟨(R u62 Z2351 62),Z6352,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3382,Z6956,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z751 71),(R Z4680 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),Z5700,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2612 u116 116),(R Z6584 u104 104),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3613,Z7098,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,Z7155,(R u1 Z14 1)⟩,⟨(R u1 Z830 1),Z4773,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1744,Z5736,Z1744,Z1744⟩,⟨(R Z2662 u116 116),Z6672,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3879,(R Z7353 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,Z5212,Z1082,Z1082⟩,⟨Z1934,(R Z5871 u117 117),Z1934,Z1934⟩,⟨(R u57 Z2939 57),Z6790,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4339 u109 109),(R (R Z7559 u104 104) u116 116),(R u1 Z405 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5427 u117 117),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2187,Z6176,Z2187,Z2187⟩,⟨(R u126 Z3198 126),(R Z6881 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z589,(R Z4540 u117 117),(R Z7818 u104 104),Z589⟩,⟨(R Z1577 u32 32),(R Z5565 u109 109),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2425,(R Z6410 u28 28),Z2425,Z2425⟩,⟨Z3451,Z7038,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,Z7195,(R u65 Z30 65)⟩,⟨(R u26 Z882 26),Z4815,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1765,(R Z5766 u109 109),Z1765,Z1765⟩,⟨Z2729,Z6722,Z2729,Z2729⟩⟩,⟨⟨(R Z297 u78 78),Z4008,Z7417,(R Z297 u78 78)⟩,⟨Z1119,(R Z5250 u109 109),Z1119,Z1119⟩,⟨(R Z1974 u104 104),Z5996,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2955 121),Z6809,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z470,Z4382,Z7599,Z470⟩,⟨Z1370,(R Z5460 u117 117),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6236,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R Z3234 u64 64),Z6900,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u14 Z656 14),Z4587,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1597,Z5657,Z1597,Z1597⟩,⟨(R (R Z2480 u44 44) u64 64),Z6464,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3530,Z7061,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3789,Z7272,(R u65 Z64 65)⟩,⟨(R Z967 u84 84),Z4847,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1824,Z5788,Z1824,Z1824⟩,⟨(R u62 Z2792 62),Z6742,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4036 u117 117),(R Z7477 u116 116),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),Z5271,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),Z6048,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),(R Z6829 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z522,(R Z4407 u117 117),Z7675,Z522⟩,⟨(R u96 Z1426 96),Z5488,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u108 Z2288 108),Z6300,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3333,Z6933,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z722 7),Z4650,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5685 u109 109),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2576,(R Z6536 u28 28),Z2576,Z2576⟩,⟨Z3575,(R Z7080 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,Z7307,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,(R Z4882 u109 109),Z1032,Z1032⟩,⟨Z1885,(R Z5839 u117 117),Z1885,Z1885⟩,⟨(R Z2850 u56 56),Z6765,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z341 7),Z4228,(R Z7510 u116 116),(R u7 Z341 7)⟩,⟨(R u96 Z1210 96),Z5298,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6114,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6854 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z573,Z4492,(R Z7748 u28 28),Z573⟩,⟨Z1490,(R Z5528 u117 117),Z1490,Z1490⟩,⟨(R u62 Z2360 62),(R Z6362 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3388,(R Z6972 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u14 Z771 14),(R Z4696 u117 117),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u65 Z1703 65),Z5707,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,Z6600,Z2620,Z2620⟩,⟨Z3642,(R Z7108 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3712,(R Z7161 u116 116),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R Z4780 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1752,Z5741,Z1752,Z1752⟩,⟨Z2668,(R Z6688 u104 104),Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3883,(R Z7361 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1095,Z5220,Z1095,Z1095⟩,⟨Z1943,Z5962,Z1943,Z1943⟩,⟨(R u57 Z2943 57),Z6794,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4350,(R Z7578 u28 28),(R u65 Z422 65)⟩,⟨Z1341,Z5444,Z1341,Z1341⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6188,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 Z3206 126),Z6887,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z593,(R Z4560 u109 109),(R Z7834 u104 104),Z593⟩,⟨(R u96 Z1581 96),Z5570,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u107 Z2433 107),Z6420,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3458,Z7046,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,Z7203,(R u65 Z34 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4820,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1791 u43 43),(R Z5770 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2738,Z6728,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z306 7),(R Z4018 u109 109),Z7438,(R u7 Z306 7)⟩,⟨Z1125,(R Z5254 u117 117),Z1125,Z1125⟩,⟨(R u7 Z1981 7),(R Z6012 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2959 121),(R Z6813 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4391 u109 109),(R Z7616 u116 116),(R (R Z489 u78 78) u90 90)⟩,⟨Z1376,Z5466,Z1376,Z1376⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6252,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R Z3259 u128 128),Z6911,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R Z4627 u109 109),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R u96 Z1634 96),Z5662,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6484,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3545,Z7067,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3806,(R Z7281 u116 116),(R u65 Z68 65)⟩,⟨(R u20 Z973 20),Z4853,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1831,(R Z5821 u109 109),Z1831,Z1831⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6748,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4046,(R Z7491 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),Z5276,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2024 u104 104),Z6068,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z3045 121),(R Z6837 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u107 Z529 107),Z4416,(R Z7691 u28 28),(R u107 Z529 107)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5497,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2308,Z6316,Z2308,Z2308⟩,⟨Z3351,Z6938,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z736 71),(R Z4660 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),(R Z5689 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2584 u58 58),(R Z6560 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3593,(R Z7085 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z159,Z3861,Z7320,Z159⟩,⟨Z1046,Z4889,Z1046,Z1046⟩,⟨Z1895,Z5845,Z1895,Z1895⟩,⟨(R u120 Z2859 120),Z6770,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z361 71),Z4236,(R Z7520 u116 116),(R u71 Z361 71)⟩,⟨(R u120 Z1224 120),(R Z5303 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6132 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6861 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z577,(R Z4499 u117 117),(R (R Z7754 u28 28) u104 104),Z577⟩,⟨Z1498,(R Z5538 u117 117),Z1498,Z1498⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6372,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3425,Z6986,Z3425,Z3425⟩⟩,⟨⟨Z791,Z4707,Z791,Z791⟩,⟨Z1718,Z5712,Z1718,Z1718⟩,⟨Z2634,Z6620,Z2634,Z2634⟩,⟨Z3649,(R Z7126 u116 116),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,Z7174,(R u65 Z22 65)⟩,⟨(R u65 Z854 65),Z4802,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1757,Z5746,Z1757,Z1757⟩,⟨(R u20 Z2675 20),(R Z6712 u116 116),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u14 Z265 14),Z3915,(R Z7381 u116 116),(R u14 Z265 14)⟩,⟨(R Z1102 u30 30),Z5225,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1950,Z5972,Z1950,Z1950⟩,⟨(R u57 Z2947 57),Z6799,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4355 u117 117),(R Z7588 u28 28),(R u65 Z430 65)⟩,⟨Z1358,Z5449,Z1358,Z1358⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6208,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6891 u28 28),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u14 Z609 14),Z4570,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u96 Z1585 96),Z5576,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u107 Z2444 107),(R Z6432 u104 104),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3501,(R Z7051 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3775,(R Z7222 u104 104),(R u1 Z38 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4825,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u107 Z1799 107),(R Z5775 u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2744,Z6733,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z316 7),Z4023,Z7455,(R u7 Z316 7)⟩,⟨Z1129,Z5261,Z1129,Z1129⟩,⟨(R u7 Z1990 7),Z6028,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),Z6818,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z493,Z4396,Z7622,Z493⟩,⟨Z1386,Z5471,Z1386,Z1386⟩,⟨(R u108 Z2279 108),Z6268,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3318,Z6921,Z3318,Z3318⟩⟩,⟨⟨Z705,(R Z4632 u109 109),Z705,Z705⟩,⟨(R u96 Z1643 96),Z5667,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u57 Z2518 57),Z6500,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3563,Z7071,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z87,Z3823,Z7294,Z87⟩,⟨(R u20 Z980 20),(R Z4860 u109 109),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u108 Z1846 108),(R Z5827 u109 109),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2825,Z6755,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z333 71),Z4200,(R Z7496 u104 104),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),(R (R Z5288 u109 109) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2052,Z6092,Z2052,Z2052⟩,⟨(R u121 Z3055 121),(R (R Z6843 u28 28) u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z540,Z4473,(R Z7716 u116 116),Z540⟩,⟨(R Z1469 u30 30),(R Z5504 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2318,Z6340,Z2318,Z2318⟩,⟨Z3359,Z6946,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z745 71),Z4670,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1678 1),(R Z5694 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2607 u116 116),Z6572,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3608,(R Z7093 u116 116),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3866,Z7332,(R Z188 u84 84)⟩,⟨Z1070,(R Z4894 u117 117),Z1070,Z1070⟩,⟨(R Z1920 u117 117),Z5855,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2877 u117 117),Z6776,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z366 71),Z4248,Z7539,(R u71 Z366 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5309 u117 117),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z2161 u58 58),Z6148,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6866,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u108 Z581 108),Z4510,Z7769,(R u108 Z581 108)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5544,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u126 Z2391 126),(R Z6384 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3433,Z7003,Z3433,Z3433⟩⟩,⟨⟨(R u96 Z804 96),(R Z4718 u117 117),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1729,(R Z5725 u109 109),Z1729,Z1729⟩,⟨Z2652,(R Z6636 u104 104),Z2652,Z2652⟩,⟨Z3665,(R (R Z7135 u28 28) u116 116),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R Z7147 u104 104),(R u1 Z7 1)⟩,⟨(R u1 Z819 1),Z4769,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1739,Z5732,Z1739,Z1739⟩,⟨Z2659,(R Z6656 u104 104),Z2659,Z2659⟩⟩,⟨⟨Z194,Z3876,Z7340,Z194⟩,⟨Z1076,Z5208,Z1076,Z1076⟩,⟨Z1925,(R Z5864 u117 117),Z1925,Z1925⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),Z6786,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4328,(R Z7550 u116 116),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R Z5423 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2173 108),Z6168,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u62 Z3191 62),(R Z6872 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z586,Z4534,(R Z7798 u104 104),Z586⟩,⟨Z1569,(R Z5561 u109 109),Z1569,Z1569⟩,⟨Z2411,Z6400,Z2411,Z2411⟩,⟨Z3446,Z7026,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3750,Z7185,(R u65 Z27 65)⟩,⟨(R u26 (R u20 Z875 20) 26),Z4811,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1762,(R Z5762 u109 109),Z1762,Z1762⟩,⟨(R u20 Z2686 20),Z6717,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R Z294 u78 78),Z4002,Z7405,(R Z294 u78 78)⟩,⟨Z1114,Z5234,Z1114,Z1114⟩,⟨(R Z1971 u104 104),Z5988,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2952 121),Z6806,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u14 Z453 14),Z4374,(R Z7594 u28 28),(R u14 Z453 14)⟩,⟨(R Z1364 u28 28),(R Z5456 u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2241 107),(R Z6228 u116 116),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3231,(R Z6896 u104 104),Z3231,Z3231⟩⟩,⟨⟨(R Z651 u109 109),Z4583,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1592,Z5653,Z1592,Z1592⟩,⟨Z2469,Z6452,Z2469,Z2469⟩,⟨Z3521,(R Z7058 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3783,Z7259,(R u1 Z43 1)⟩,⟨Z958,Z4843,Z958,Z958⟩,⟨Z1819,Z5782,Z1819,Z1819⟩,⟨(R u62 Z2781 62),(R Z6738 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4033 u117 117),(R Z7472 u116 116),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),Z5267,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),Z6038,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,Z6823,Z3018,Z3018⟩⟩,⟨⟨(R Z517 u43 43),Z4404,Z7654,(R Z517 u43 43)⟩,⟨Z1391,(R (R Z5484 u109 109) u117 117),Z1391,Z1391⟩,⟨(R u108 Z2284 108),Z6292,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3327,Z6926,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z716 7),(R Z4644 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5681 u109 109),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u121 Z2548 121),Z6524,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3570,Z7076,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3837,Z7300,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z4877 u109 109),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1871,(R (R Z5834 u109 109) u117 117),Z1871,Z1871⟩,⟨Z2842,Z6761,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z338 7),Z4213,Z7503,(R u7 Z338 7)⟩,⟨Z1182,(R Z5294 u117 117),Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z6106,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6849,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z557,(R Z4484 u109 109),(R Z7741 u28 28),Z557⟩,⟨Z1484,Z5525,Z1484,Z1484⟩,⟨(R u62 Z2354 62),Z6354,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3384,Z6959,Z3384,Z3384⟩⟩,⟨⟨Z754,Z4687,Z754,Z754⟩,⟨(R u65 Z1698 65),Z5701,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z6592,Z2613,Z2613⟩,⟨Z3620,Z7101,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3707,(R Z7156 u116 116),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),Z4774,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1746,Z5737,Z1746,Z1746⟩,⟨(R Z2663 u116 116),(R Z6680 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3880,(R Z7356 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1083,(R Z5214 u109 109),Z1083,Z1083⟩,⟨Z1935,Z5956,Z1935,Z1935⟩,⟨(R u57 Z2940 57),(R Z6791 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4340 u109 109),Z7567,(R u65 Z415 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5429,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6178,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 Z3199 126),Z6884,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u108 Z590 108),Z4547,Z7820,(R u108 Z590 108)⟩,⟨(R Z1578 u32 32),Z5566,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R Z2426 u43 43),(R Z6411 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3452,Z7039,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,Z7196,(R u65 Z31 65)⟩,⟨Z897,Z4816,Z897,Z897⟩,⟨(R Z1787 u43 43),(R Z5767 u109 109),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2731,Z6724,Z2731,Z2731⟩⟩,⟨⟨(R Z298 u78 78),Z4010,(R Z7418 u104 104),(R Z298 u78 78)⟩,⟨Z1121,Z5251,Z1121,Z1121⟩,⟨Z1975,Z6000,Z1975,Z1975⟩,⟨(R u121 Z2956 121),Z6810,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z481,Z4383,Z7605,Z481⟩,⟨Z1372,Z5462,Z1372,Z1372⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6240,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3256,Z6901,Z3256,Z3256⟩⟩,⟨⟨(R u14 Z657 14),(R Z4622 u109 109),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1598,Z5658,Z1598,Z1598⟩,⟨Z2484,Z6468,Z2484,Z2484⟩,⟨Z3531,Z7062,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3801,(R Z7276 u116 116),(R u65 Z65 65)⟩,⟨(R Z968 u84 84),Z4848,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1825,(R Z5817 u109 109),Z1825,Z1825⟩,⟨(R Z2795 u56 56),(R Z6743 u104 104),(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨(R u71 Z326 71),Z4042,(R (R Z7481 u104 104) u116 116),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),Z5272,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),Z6052,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3029 57),Z6832,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4408 u117 117),(R Z7676 u116 116),(R u107 Z523 107)⟩,⟨(R u96 Z1427 96),(R Z5490 u117 117),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u108 Z2294 108),Z6304,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3337,Z6934,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z723 7),Z4654,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,(R Z5686 u109 109),Z1659,Z1659⟩,⟨Z2579,(R Z6544 u28 28),Z2579,Z2579⟩,⟨Z3579,Z7081,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3858,Z7308,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1038,Z4883,Z1038,Z1038⟩,⟨Z1888,Z5841,Z1888,Z1888⟩,⟨(R u120 Z2856 120),Z6766,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z342 7),Z4231,(R Z7512 u28 28),(R u7 Z342 7)⟩,⟨(R u120 Z1212 120),(R Z5299 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2117 121),Z6116,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6856,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z574,Z4494,(R (R Z7749 u28 28) u104 104),Z574⟩,⟨Z1495,Z5530,Z1495,Z1495⟩,⟨(R u62 Z2362 62),(R Z6363 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3390,Z6976,Z3390,Z3390⟩⟩,⟨⟨Z776,Z4702,Z776,Z776⟩,⟨(R u65 Z1704 65),(R Z5709 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,Z6604,Z2623,Z2623⟩,⟨Z3644,Z7112,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3713,(R (R Z7165 u104 104) u116 116),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),Z4782,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1754,Z5742,Z1754,Z1754⟩,⟨Z2669,(R Z6704 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3885,Z7364,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1098 u30 30),Z5221,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1945,Z5964,Z1945,Z1945⟩,⟨(R u57 Z2944 57),Z6795,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4351,Z7582,(R u65 Z424 65)⟩,⟨Z1352,(R Z5446 u109 109),Z1352,Z1352⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6192,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u126 Z3207 126),Z6888,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z599,Z4562,Z599,Z599⟩,⟨(R u96 Z1582 96),Z5571,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u107 Z2434 107),Z6424,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3469,Z7047,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z35,Z3762,Z7209,Z35⟩,⟨(R Z913 u84 84),Z4821,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1792,Z5772,Z1792,Z1792⟩,⟨Z2740,(R Z6729 u116 116),Z2740,Z2740⟩⟩,⟨⟨(R u7 Z309 7),(R Z4019 u109 109),(R Z7444 u28 28),(R u7 Z309 7)⟩,⟨Z1126,Z5256,Z1126,Z1126⟩,⟨(R u7 Z1984 7),Z6020,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2960 121),Z6815,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4392 u109 109),(R Z7618 u104 104),(R Z490 u90 90)⟩,⟨Z1378,Z5467,Z1378,Z1378⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6256 u28 28),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R Z3260 u128 128),Z6918,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R Z4628 u109 109),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R u96 Z1637 96),(R Z5664 u109 109),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2507,(R Z6486 u116 116),Z2507,Z2507⟩,⟨Z3546,Z7068,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3808,(R (R Z7285 u104 104) u116 116),(R u65 Z69 65)⟩,⟨(R u20 Z974 20),Z4854,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1834,(R Z5822 u109 109),Z1834,Z1834⟩,⟨(R u126 Z2815 126),Z6751,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4196,Z7492,(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R Z5285 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2035,Z6076,Z2035,Z2035⟩,⟨(R u121 Z3046 121),(R Z6840 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u107 Z532 107),Z4420,(R (R Z7695 u28 28) u116 116),(R u107 Z532 107)⟩,⟨Z1447,Z5498,Z1447,Z1447⟩,⟨Z2310,Z6324,Z2310,Z2310⟩,⟨Z3352,Z6939,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z739 71),Z4666,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1674 1),Z5691,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2585 u58 58),(R (R Z6562 u28 28) u116 116),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3594,Z7087,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3862,Z7321,(R u20 Z160 20)⟩,⟨Z1047,(R Z4890 u117 117),Z1047,Z1047⟩,⟨Z1897,(R Z5848 u117 117),Z1897,Z1897⟩,⟨(R u120 Z2860 120),Z6772,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4239 u117 117),(R Z7525 u28 28),(R u71 Z362 71)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z5305,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2136,Z6136,Z2136,Z2136⟩,⟨Z3124,Z6862,Z3124,Z3124⟩⟩,⟨⟨Z578,(R Z4500 u117 117),(R Z7756 u28 28),Z578⟩,⟨Z1499,Z5540,Z1499,Z1499⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6376,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3427,(R Z6992 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u96 Z794 96),(R Z4714 u117 117),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1723,(R Z5713 u117 117),Z1723,Z1723⟩,⟨Z2635,(R Z6622 u116 116),Z2635,Z2635⟩,⟨Z3651,(R Z7128 u28 28),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,Z7176,(R u65 Z23 65)⟩,⟨(R u65 Z856 65),Z4803,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1758,(R Z5748 u117 117),Z1758,Z1758⟩,⟨(R u20 Z2676 20),Z6713,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u14 Z267 14),Z3982,(R Z7383 u104 104),(R u14 Z267 14)⟩,⟨Z1103,Z5228,Z1103,Z1103⟩,⟨Z1957,Z5974,Z1957,Z1957⟩,⟨(R (R u57 Z2948 57) u58 58),Z6800,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4356 u117 117),(R Z7589 u28 28),(R u65 Z431 65)⟩,⟨Z1359,(R Z5450 u117 117),Z1359,Z1359⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6212,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3211,Z6892,Z3211,Z3211⟩⟩,⟨⟨Z625,Z4571,Z625,Z625⟩,⟨(R u96 Z1586 96),Z5579,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u107 Z2446 107),Z6440,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3503,Z7053,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3776,Z7224,(R u1 Z39 1)⟩,⟨Z917,Z4838,Z917,Z917⟩,⟨(R u107 Z1805 107),Z5777,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2745,Z6734,Z2745,Z2745⟩⟩,⟨⟨(R u7 Z317 7),Z4026,Z7461,(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),Z5262,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),Z6030,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2964 121),(R Z6819 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z496,Z4397,(R (R Z7625 u104 104) u116 116),Z496⟩,⟨Z1387,Z5472,Z1387,Z1387⟩,⟨(R u108 Z2280 108),Z6272,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3319,(R Z6922 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4635 u109 109) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 Z1644 96),(R Z5668 u117 117),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u121 Z2535 121),Z6508,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3564,(R Z7072 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z88,Z3824,Z7295,Z88⟩,⟨(R u20 Z982 20),Z4861,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1848,(R (R Z5828 u109 109) u117 117),Z1848,Z1848⟩,⟨Z2836,Z6756,Z2836,Z2836⟩⟩,⟨⟨Z334,Z4206,(R Z7499 u116 116),Z334⟩,⟨(R u71 Z1171 71),(R Z5290 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2053 u56 56),(R Z6094 u116 116),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6845 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z546,Z4474,(R Z7721 u116 116),Z546⟩,⟨(R Z1470 u30 30),(R Z5505 u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2319,(R Z6342 u116 116),Z2319,Z2319⟩,⟨Z3372,Z6947,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z746 71),Z4675,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),Z5696,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2608 u116 116),Z6576,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3609,Z7095,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z189,Z3868,(R Z7333 u28 28),Z189⟩,⟨(R Z1072 u117 117),Z4896,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5856,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u120 Z2908 120),(R Z6777 u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z368 71),Z4252,(R Z7541 u104 104),(R u71 Z368 71)⟩,⟨(R u57 Z1248 57),Z5312,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2162 u44 44) u58 58),(R Z6152 u104 104),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6867 u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u108 Z582 108),Z4516,Z7776,(R u108 Z582 108)⟩,⟨Z1553,(R Z5547 u117 117),Z1553,Z1553⟩,⟨(R (R Z2396 u78 78) u109 109),Z6392,(R (R Z2396 u78 78) u109 109),(R (R Z2396 u78 78) u109 109)⟩,⟨Z3434,(R Z7017 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R Z806 u78 78),(R Z4720 u117 117),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1731,(R Z5726 u109 109),Z1731,Z1731⟩,⟨Z2655,Z6644,Z2655,Z2655⟩,⟨Z3670,Z7139,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R Z7150 u116 116),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),Z4770,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1741,Z5733,Z1741,Z1741⟩,⟨(R Z2660 u116 116),Z6664,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3877,(R Z7341 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,Z5210,Z1077,Z1077⟩,⟨Z1928,(R Z5865 u117 117),Z1928,Z1928⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z6787,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4330,(R Z7555 u116 116),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),Z5424,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2175 108),Z6172,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z6876 u104 104) u116 116),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u108 Z587 108),Z4535,(R Z7801 u116 116),(R u108 Z587 108)⟩,⟨Z1571,(R (R Z5562 u109 109) u117 117),Z1571,Z1571⟩,⟨Z2415,Z6404,Z2415,Z2415⟩,⟨Z3447,(R (R Z7029 u104 104) u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3752,(R Z7192 u28 28),(R u65 Z28 65)⟩,⟨(R u20 Z877 20),Z4812,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1763,(R Z5763 u109 109),Z1763,Z1763⟩,⟨Z2722,Z6719,Z2722,Z2722⟩⟩,⟨⟨(R Z295 u78 78),Z4004,Z7411,(R Z295 u78 78)⟩,⟨Z1116,Z5247,Z1116,Z1116⟩,⟨(R Z1972 u104 104),(R Z5990 u28 28),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2953 121),Z6807,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u26 Z456 26),Z4376,(R (R Z7595 u28 28) u116 116),(R u26 Z456 26)⟩,⟨(R Z1365 u28 28),Z5457,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6232,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R Z3232 u64 64),Z6898,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u14 Z653 14),Z4584,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1594,(R Z5655 u109 109),Z1594,Z1594⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6456 u28 28),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3522,Z7059,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3784,Z7262,(R u65 Z62 65)⟩,⟨(R Z964 u84 84),Z4844,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1821,(R Z5784 u117 117),Z1821,Z1821⟩,⟨(R u62 Z2789 62),Z6740,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4034 u117 117),(R Z7474 u104 104),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R Z5269 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),Z6040,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3019 57),(R Z6824 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4405 u117 117),Z7667,(R Z518 u43 43)⟩,⟨Z1392,(R Z5486 u109 109),Z1392,Z1392⟩,⟨(R u108 Z2285 108),Z6294,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3328,(R Z6927 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z719 7),(R Z4646 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5682 u109 109),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2560,(R Z6528 u116 116),Z2560,Z2560⟩,⟨Z3572,(R Z7077 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3839,Z7301,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z4879 u109 109) u117 117),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1876,(R Z5837 u109 109),Z1876,Z1876⟩,⟨Z2843,(R Z6762 u116 116),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z339 7),Z4216,Z7504,(R u7 Z339 7)⟩,⟨(R u20 Z1183 20),Z5296,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u57 Z2100 57),Z6108,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3071,Z6850,Z3071,Z3071⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4486,(R (R Z7743 u28 28) u104 104),(R (R Z569 u28 28) u44 44)⟩,⟨Z1485,Z5526,Z1485,Z1485⟩,⟨(R u62 Z2356 62),Z6356,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3385,(R Z6961 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z758,Z4688,Z758,Z758⟩,⟨(R u65 Z1700 65),(R Z5703 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2618,(R Z6594 u116 116),Z2618,Z2618⟩,⟨Z3632,Z7104,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R Z7158 u104 104),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R Z4776 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1749,Z5738,Z1749,Z1749⟩,⟨(R Z2664 u116 116),(R (R Z6682 u104 104) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3881,(R (R Z7357 u28 28) u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1086,Z5216,Z1086,Z1086⟩,⟨Z1936,Z5958,Z1936,Z1936⟩,⟨(R u57 Z2941 57),Z6792,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4342,(R Z7568 u28 28),(R u65 Z418 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5430,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6180,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 Z3204 126),Z6885,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u108 Z591 108),Z4548,(R (R Z7825 u104 104) u116 116),(R u108 Z591 108)⟩,⟨Z1579,Z5567,Z1579,Z1579⟩,⟨(R Z2427 u43 43),(R Z6412 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3454,Z7040,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,(R Z7197 u104 104),(R u65 Z32 65)⟩,⟨Z909,(R Z4818 u109 109),Z909,Z909⟩,⟨Z1788,Z5768,Z1788,Z1788⟩,⟨Z2732,Z6725,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z304 7),Z4011,(R Z7424 u28 28),(R u7 Z304 7)⟩,⟨Z1123,Z5252,Z1123,Z1123⟩,⟨(R Z1976 u104 104),Z6004,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2957 121),Z6811,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4384,Z7612,(R (R Z487 u78 78) u90 90)⟩,⟨Z1373,Z5463,Z1373,Z1373⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6244,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3257,Z6903,Z3257,Z3257⟩⟩,⟨⟨(R u14 Z661 14),(R Z4623 u109 109),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1605,(R Z5659 u117 117),Z1605,Z1605⟩,⟨(R u108 Z2487 108),Z6472,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3533,(R Z7063 u104 104),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3803,(R Z7278 u104 104),(R u65 Z66 65)⟩,⟨Z969,Z4849,Z969,Z969⟩,⟨Z1828,(R Z5818 u109 109),Z1828,Z1828⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6745,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4043,Z7489,(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R Z5273 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),Z6056,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3031 57),Z6833,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z525,Z4414,(R Z7689 u28 28),Z525⟩,⟨Z1430,Z5494,Z1430,Z1430⟩,⟨Z2299,Z6308,Z2299,Z2299⟩,⟨Z3339,(R Z6936 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z725 7),Z4655,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),Z5687,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2581 u58 58),(R Z6548 u28 28),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3589,Z7082,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3859,Z7309,Z141⟩,⟨Z1041,(R Z4885 u117 117),Z1041,Z1041⟩,⟨Z1893,Z5842,Z1893,Z1893⟩,⟨(R u120 Z2857 120),Z6767,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z343 7),Z4232,Z7513,(R u7 Z343 7)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z5301,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u121 Z2119 121),Z6120,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6857,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z575,Z4495,(R (R Z7752 u28 28) u116 116),Z575⟩,⟨Z1496,(R Z5534 u109 109),Z1496,Z1496⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6364 u28 28),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3422,Z6979,Z3422,Z3422⟩⟩,⟨⟨(R Z783 u32 32),Z4703,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1706,Z5710,Z1706,Z1706⟩,⟨Z2630,(R Z6610 u104 104),Z2630,Z2630⟩,⟨Z3645,Z7115,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3715,(R Z7170 u116 116),(R u65 Z20 65)⟩,⟨(R u65 Z851 65),Z4799,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1755,(R Z5743 u117 117),Z1755,Z1755⟩,⟨(R u20 Z2670 20),Z6708,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z247,Z3886,Z7367,Z247⟩,⟨(R Z1100 u30 30),Z5223,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1948,Z5968,Z1948,Z1948⟩,⟨(R u57 Z2945 57),(R Z6796 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4353 u117 117),(R Z7583 u104 104),(R u65 Z427 65)⟩,⟨Z1353,Z5447,Z1353,Z1353⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6196 u28 28),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u126 Z3208 126),Z6889,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u14 Z602 14),Z4564,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u96 Z1583 96),(R Z5573 u117 117),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2435,Z6426,Z2435,Z2435⟩,⟨Z3471,(R Z7048 u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R Z7217 u28 28),(R u1 Z36 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4822 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u107 Z1796 107),Z5773,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2741,Z6731,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z312 7),(R Z4020 u109 109),(R Z7447 u28 28),(R u7 Z312 7)⟩,⟨Z1127,Z5258,Z1127,Z1127⟩,⟨(R u7 Z1986 7),(R Z6022 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),(R Z6816 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4393,Z7620,(R (R Z491 u78 78) u90 90)⟩,⟨Z1381,Z5468,Z1381,Z1381⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6260,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨(R Z3261 u128 128),Z6919,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z4630 u109 109),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u96 Z1638 96),Z5665,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u57 Z2509 57),(R Z6488 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3547,Z7069,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3809,(R Z7290 u116 116),(R u65 Z70 65)⟩,⟨(R u20 Z976 20),Z4857,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1837,(R (R Z5824 u109 109) u117 117),Z1837,Z1837⟩,⟨(R u126 Z2816 126),Z6752,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4197,Z7493,(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R Z5286 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2041,Z6080,Z2041,Z2041⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6841 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4470,Z7699,(R u107 Z535 107)⟩,⟨Z1461,Z5501,Z1461,Z1461⟩,⟨Z2313,Z6328,Z2313,Z2313⟩,⟨Z3353,Z6940,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z740 71),Z4667,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1675 1),Z5692,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2586 u58 58),(R (R Z6564 u28 28) u116 116),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3595,Z7089,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3863,(R Z7322 u28 28),(R u20 Z161 20)⟩,⟨Z1049,Z4892,Z1049,Z1049⟩,⟨Z1898,(R Z5849 u117 117),Z1898,Z1898⟩,⟨Z2868,Z6773,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z363 71),(R Z4240 u117 117),(R (R Z7529 u28 28) u116 116),(R u71 Z363 71)⟩,⟨Z1235,Z5306,Z1235,Z1235⟩,⟨(R (R Z2157 u44 44) u58 58),Z6144,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6863,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u108 Z579 108),Z4506,(R (R Z7757 u28 28) u116 116),(R u108 Z579 108)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5541,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u126 Z2386 126),Z6380,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3428,(R Z6995 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u96 Z801 96),(R Z4715 u117 117),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1724,Z5715,Z1724,Z1724⟩,⟨Z2637,Z6628,Z2637,Z2637⟩,⟨Z3656,(R Z7130 u28 28),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,(R Z7178 u28 28),(R u65 Z24 65)⟩,⟨Z859,(R Z4805 u109 109),Z859,Z859⟩,⟨Z1759,(R Z5749 u117 117),Z1759,Z1759⟩,⟨Z2680,Z6714,Z2680,Z2680⟩⟩,⟨⟨Z270,Z3990,Z7385,Z270⟩,⟨Z1105,Z5229,Z1105,Z1105⟩,⟨Z1959,Z5976,Z1959,Z1959⟩,⟨(R u121 Z2949 121),(R Z6801 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z436,Z4362,(R Z7590 u28 28),Z436⟩,⟨Z1360,Z5452,Z1360,Z1360⟩,⟨(R u107 Z2226 107),(R Z6216 u104 104),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3228,Z6893,Z3228,Z3228⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4575 u117 117),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u96 Z1588 96),(R Z5582 u117 117),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2451 u109 109),(R Z6442 u116 116),(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3505,Z7054,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3778,Z7232,(R u1 Z40 1)⟩,⟨(R u20 Z922 20),Z4839,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u107 Z1808 107),Z5778,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2772,Z6735,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z318 71),Z4028,(R Z7463 u104 104),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),Z5263,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),Z6031,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6820,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z499,Z4399,Z7637,Z499⟩,⟨Z1388,(R Z5481 u109 109),Z1388,Z1388⟩,⟨(R u108 Z2281 108),(R Z6276 u104 104),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3321,Z6923,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4636 u109 109) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u96 Z1646 96),Z5670,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u121 Z2541 121),Z6510,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3566,Z7073,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3825,(R Z7297 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z983 20),Z4862,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u108 Z1853 108),(R Z5830 u109 109),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2837,Z6757,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z335 7),Z4208,Z7500,(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R Z5291 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2054 u56 56),(R Z6096 u116 116),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3057 121),(R (R Z6846 u28 28) u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z547,Z4475,(R (R Z7725 u104 104) u116 116),Z547⟩,⟨(R Z1471 u30 30),Z5521,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2320,(R Z6344 u116 116),Z2320,Z2320⟩,⟨Z3373,Z6950,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z748 71),Z4676,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),Z5697,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2610 u116 116),Z6578,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3610,Z7096,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3873,Z7334,(R Z190 u84 84)⟩,⟨(R Z1073 u117 117),(R Z4899 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5858 u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z6781,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z386 u104 104),Z4316,(R Z7544 u116 116),(R Z386 u104 104)⟩,⟨(R u121 Z1274 121),Z5419,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2163 108),Z6160,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6868,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z583,(R Z4524 u109 109),(R Z7782 u104 104),Z583⟩,⟨Z1564,Z5549,Z1564,Z1564⟩,⟨Z2401,(R Z6394 u116 116),Z2401,Z2401⟩,⟨Z3437,(R Z7020 u116 116),Z3437,Z3437⟩⟩,⟨⟨Z811,Z4730,Z811,Z811⟩,⟨Z1734,(R (R Z5728 u109 109) u117 117),Z1734,Z1734⟩,⟨Z2656,(R Z6646 u116 116),Z2656,Z2656⟩,⟨Z3675,Z7142,Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40314 ok40314)
