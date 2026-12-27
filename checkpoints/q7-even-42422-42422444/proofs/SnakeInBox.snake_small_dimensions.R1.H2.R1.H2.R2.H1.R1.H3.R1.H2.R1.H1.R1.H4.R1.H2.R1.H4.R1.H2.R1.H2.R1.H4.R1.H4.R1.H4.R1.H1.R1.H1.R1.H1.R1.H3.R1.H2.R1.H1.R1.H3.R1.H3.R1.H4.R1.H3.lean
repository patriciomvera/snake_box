import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s29357 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954875276826345479) (lf 90117) (lf 90117)) (node (lf 26940786663461) (lf 1117004869317623884) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027432081) (lf 1103473178237517846) (lf 14027432081) (lf 14027432081)) (node (lf 206716307161176) (lf 6125057705276382412822) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 614411) (lf 1035953267681312868) (lf 614411) (lf 614411)) (node (lf 450611) (lf 1116992771199811638) (lf 450611) (lf 450611)) (node (lf 8191327264458147414166) (lf 1103500669518282826) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3522857) (lf 108863999754272) (lf 3522857) (lf 3522857))) (node (node (lf 12013707411) (lf 116558702264404) (lf 12013707411) (lf 12013707411)) (node (lf 5033730115) (lf 9150548943038434689100) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457315872) (lf 7969876220142187741192) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3514795) (lf 8191237171017337569328) (lf 3514795) (lf 3514795))) (node (node (lf 120956816359564) (lf 112156226453544) (lf 120956816359564) (lf 120956816359564)) (node (lf 1663051) (lf 1035951066443415642) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 8191327223218675843084) (lf 15906676909) (lf 15906676909)) (lf 112155286634507))) (node (node (node (lf 1335431) (lf 1008922874092453972) (lf 1335431) (lf 1335431)) (node (lf 97318390292621) (lf 125355869110362) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839151123) (lf 134704670638112) (lf 5839151123) (lf 5839151123)) (node (lf 3252619) (lf 7231916392896497319958) (lf 3252619) (lf 3252619))) (node (node (lf 7527046280383705464964) (lf 136348770959466) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101717107957911) (lf 1080976073640771660) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622509781) (lf 7674512142180183867400) (lf 123709622509781) (lf 123709622509781)) (node (lf 3408183) (lf 7969741127546529169444) (lf 3408183) (lf 3408183))) (node (node (lf 85771907383428) (lf 10469851226) (lf 85771907383428) (lf 85771907383428)) (node (lf 55531042086981) (lf 963886874530332756) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913024067) (lf 6493920523659648335884) (lf 6913024067) (lf 6913024067)) (node (lf 3342703) (lf 999917876880851032) (lf 3342703) (lf 3342703))) (node (node (lf 14966579351) (lf 1008923970718318632) (lf 14966579351) (lf 14966579351)) (node (lf 1495237412451287052) (lf 1035951066711900256) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1974385) (lf 999880487445200916) (lf 1974385) (lf 1974385)) (lf 112161729380363))) (node (node (node (lf 4630618117) (lf 1026938371845161046) (lf 4630618117) (lf 4630618117)) (node (lf 3288719399) (lf 1117019162968784998) (lf 3288719399) (lf 3288719399)) (node (lf 121510330785989) (lf 1103490771497566246) (lf 121510330785989) (lf 121510330785989)) (node (lf 3293453) (lf 8191237156723686408214) (lf 3293453) (lf 3293453))) (node (node (lf 1695883) (lf 112161730035788) (lf 1695883) (lf 1695883)) (node (lf 12886417590) (lf 1117010368217940054) (lf 12886417590) (lf 12886417590)) (node (lf 12765570287405265141786) (lf 101164196823048) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162443) (lf 8191237164420267802660) (lf 3162443) (lf 3162443))) (node (node (lf 819742003734659206) (lf 100067101294632) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 125908377182341) (lf 9150593983432754987092) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676933) (lf 8191029985643268849676) (lf 15906676933) (lf 15906676933)) (lf 3506553)) (node (node (lf 15235080355) (lf 125351439925288) (lf 15235080355) (lf 15235080355)) (node (lf 5436465227) (lf 1103464381204840456) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 7674593213570546450452) (lf 2007219) (lf 2007219)) (lf 131952938975243))) (node (node (node (lf 73735) (lf 9060565082) (lf 73735) (lf 73735)) (node (lf 62125695639569) (lf 8486421108292781178934) (lf 62125695639569) (lf 62125695639569)) (node (lf 103367511432038939215151126) (lf 134703463465030) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3277083) (lf 936838887815544864) (lf 3277083) (lf 3277083))) (node (node (lf 3288604689) (lf 100066027978806) (lf 3288604689) (lf 3288604689)) (node (lf 1432179319744348190) (lf 126456722964582) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 6376054863) (lf 7969741112153366380552) (lf 6376054863) (lf 6376054863)) (node (lf 3490133) (lf 972878685722574886) (lf 3490133) (lf 3490133))) (node (node (lf 1261056275651919880) (lf 1008906378532012072) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1630405) (lf 8412724221582542372950) (lf 1630405) (lf 1630405)) (node (lf 16711999717) (lf 8191102043237306908684) (lf 16711999717) (lf 16711999717)) (lf 100066028216374)) (node (node (lf 125355869642884) (lf 1080963977670688822) (lf 125355869642884) (lf 125355869642884)) (node (lf 999913480378728646) (lf 1103478675124649996) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 974951) (lf 7969876226739257507860) (lf 974951) (lf 974951)) (lf 1080963975187660854)))) (node (node (node (node (lf 286731) (lf 1008918473160097803) (lf 286731) (lf 286731)) (node (lf 1333091880732508196) (lf 1026937274816561236) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 16175079633) (lf 1103489670912180246) (lf 16175079633) (lf 16175079633)) (node (lf 16711884985) (lf 7674584207470803320854) (lf 16711884985) (lf 16711884985))) (node (node (lf 1663115) (lf 1080989263955099748) (lf 1663115) (lf 1663115)) (node (lf 1466531) (lf 8855446061760190873654) (lf 1466531) (lf 1466531)) (node (lf 9076798001593970114710) (lf 7231754255613330292744) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3309867) (lf 936856480001851424) (lf 3309867) (lf 3309867))) (node (node (lf 14161207443) (lf 116558702395476) (lf 14161207443) (lf 14161207443)) (node (lf 13624713411) (lf 112157300310092) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179345) (lf 8191246156226359771144) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457381) (lf 8191327243009885143088) (lf 3457381) (lf 3457381))) (node (node (lf 4228128799) (lf 112157300195368) (lf 4228128799) (lf 4228128799)) (node (lf 113813212455107) (lf 125351439925338) (lf 113813212455107) (lf 113813212455107)) (node (lf 925803) (lf 6493929535256949604372) (lf 925803) (lf 925803)) (lf 125351036780551))) (node (node (node (lf 1597579) (lf 1035944469373550603) (lf 1597579) (lf 1597579)) (node (lf 130303739125901) (lf 136350985551962) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430134467) (lf 1103486373316771876) (lf 14430134467) (lf 14430134467)) (node (lf 3350935) (lf 8191147084731138834454) (lf 3350935) (lf 3350935))) (node (node (lf 385035) (lf 100066027552808) (lf 385035) (lf 385035)) (node (lf 135802102669479) (lf 1008922877649223764) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930391) (lf 6051207670890045292552) (lf 136904298930391) (lf 136904298930391)) (node (lf 3350935) (lf 7453250307880231714852) (lf 3350935) (lf 3350935))) (node (node (lf 954848892909928580) (lf 1035951070067343456) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11953868503918561476612) (lf 963886875604074580) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15504023779) (lf 7305577262904345001996) (lf 15504023779) (lf 15504023779)) (node (lf 3457393) (lf 8191246189211708604484) (lf 3457393) (lf 3457393))) (node (node (lf 1297089471455674384) (lf 1117010363385823272) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 121509793849541) (lf 9150666047623862812768) (lf 121509793849541) (lf 121509793849541)) (node (lf 16174948529) (lf 7010501419716539875348) (lf 16174948529) (lf 16174948529)) (lf 11543830618))) (node (node (node (lf 9463472261) (lf 117654858416139) (lf 9463472261) (lf 9463472261)) (node (lf 4228243499) (lf 954868686333313078) (lf 4228243499) (lf 4228243499)) (node (lf 121510330671253) (lf 1103478677137915946) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244303) (lf 7969903249436533407766) (lf 3244303) (lf 3244303))) (node (node (lf 1433759) (lf 123156846313568) (lf 1433759) (lf 1433759)) (node (lf 136352328261814) (lf 12885770330) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832804045) (lf 972852292208558088) (lf 14832804045) (lf 14832804045)) (node (lf 3375437) (lf 7969930278730879074340) (lf 3375437) (lf 3375437))) (node (node (lf 7896026205551422750854) (lf 117659287601192) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 56630687948871) (lf 9150611997831264501844) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074083391570215076) (lf 792710503452639244) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3416479)) (node (node (lf 1351717) (lf 131948912394280) (lf 1351717) (lf 1351717)) (node (lf 5302214727) (lf 1103473177297993736) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 828759098391920660) (lf 1859795) (lf 1859795)) (lf 105565331185718))) (node (node (node (lf 1122439) (lf 136348502523994) (lf 1122439) (lf 1122439)) (node (lf 11216124826914795094032) (lf 8412670160794827784246) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311441748119) (lf 1103489673596534846) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178789) (lf 101166210138144) (lf 3178789) (lf 3178789))) (node (node (lf 11879456909) (lf 117660630351958) (lf 11879456909) (lf 11879456909)) (node (lf 106115691372719) (lf 136352327729258) (lf 106115691372719) (lf 106115691372719)) (node (lf 123160269340878) (lf 8191120055436793167880) (lf 123160269340878) (lf 123160269340878)) (node (lf 3424599) (lf 7969885243834116915238) (lf 3424599) (lf 3424599))) (node (node (lf 10404368998033136959498) (lf 1080963973643681832) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1777863) (lf 9150593984532266614870) (lf 1777863) (lf 1777863)) (node (lf 2040039) (lf 8191120057635816423436) (lf 2040039) (lf 2040039)) (lf 126454307012619)) (node (node (lf 56628540153895) (lf 12886311002) (lf 56628540153895) (lf 56628540153895)) (node (lf 53331750395921) (lf 1103496267310956556) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986798647) (lf 7969903248337021779988) (lf 7986798647) (lf 7986798647)) (lf 12885639179)))) (node (node (node (node (lf 548899) (lf 112157300195335) (lf 548899) (lf 548899)) (node (lf 1342097980609806346) (lf 1117009267364134996) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 8855446076609906966672) (lf 134701180551200) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1941725) (lf 828753600967917590) (lf 1941725) (lf 1941725))) (node (node (lf 95118293082253) (lf 1080990361923141643) (lf 95118293082253) (lf 95118293082253)) (node (lf 303125) (lf 1035927976967716918) (lf 303125) (lf 303125)) (node (lf 5973401685) (lf 8190984947447971807240) (lf 5973401685) (lf 5973401685)) (node (lf 3309873) (lf 972888576092618784) (lf 3309873) (lf 3309873))) (node (node (lf 1220629) (lf 1008923974744932438) (lf 1220629) (lf 1220629)) (node (lf 14161600707) (lf 1026932872340865100) (lf 14161600707) (lf 14161600707)) (node (lf 123709958062288) (lf 8191291192222633558024) (lf 123709958062288) (lf 123709958062288)) (node (lf 3408231) (lf 936856486981271620) (lf 3408231) (lf 3408231))) (node (node (lf 6375596059) (lf 116554273030184) (lf 6375596059) (lf 6375596059)) (node (lf 112163810721930) (lf 1080990361923141722) (lf 112163810721930) (lf 112163810721930)) (node (lf 925743) (lf 8191029990041315360788) (lf 925743) (lf 925743)) (lf 9329000488))) (node (node (node (lf 7158066364012550996100) (lf 1080980466318344203) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 1080987067414872160) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972369477) (lf 1103496268921569316) (lf 48933972369477) (lf 48933972369477)) (node (lf 3178761) (lf 972878684648833046) (lf 3178761) (lf 3178761))) (node (node (lf 81605370723245044590002182) (lf 10469720104) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135801968320663) (lf 1080980471687282772) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885013) (lf 7305586267904576503816) (lf 16711885013) (lf 16711885013)) (node (lf 3227973) (lf 7969786163542802956324) (lf 3227973) (lf 3227973))) (node (node (lf 3691241495) (lf 125354795417700) (lf 3691241495) (lf 3691241495)) (node (lf 125908377182403) (lf 1026937269984641108) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007331) (lf 8191020978444014092300) (lf 15504007331) (lf 15504007331)) (node (lf 3424627) (lf 8191264204709729747014) (lf 3424627) (lf 3424627))) (node (node (lf 2886000675) (lf 131948912263208) (lf 2886000675) (lf 2886000675)) (node (lf 130306155323533) (lf 1117018059967381604) (lf 130306155323533) (lf 130306155323533)) (node (lf 974899) (lf 7674584206371291693076) (lf 974899) (lf 974899)) (lf 123156845821963))) (node (node (node (lf 10000375941) (lf 1080981565829988363) (lf 10000375941) (lf 10000375941)) (node (lf 516143) (lf 1026926280371372086) (lf 516143) (lf 516143)) (node (lf 9003002017000365523092) (lf 1103486374122078256) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227927) (lf 828753601236353050) (lf 3227927) (lf 3227927))) (node (node (lf 1187857) (lf 131952939335792) (lf 1187857) (lf 1187857)) (node (lf 12013887643) (lf 1035951072483262560) (lf 12013887643) (lf 12013887643)) (node (lf 1826911) (lf 828752500516749320) (lf 1826911) (lf 1826911)) (node (lf 3178833) (lf 828759099599880230) (lf 3178833) (lf 3178833))) (node (node (lf 2214780937) (lf 126455380754472) (lf 2214780937) (lf 2214780937)) (node (lf 12027736550504854511622) (lf 1080980466318524500) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 13208400238163494748198) (lf 909804095509102604) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3441023)) (node (node (lf 6778298373) (lf 918834391085056054) (lf 6778298373) (lf 6778298373)) (node (lf 647239) (lf 1103486371437723656) (lf 647239) (lf 647239)) (node (lf 2040053) (lf 882806691967041556) (lf 2040053) (lf 2040053)) (lf 963870384875814966))) (node (node (node (lf 1122313) (lf 1035951066443415563) (lf 1122313) (lf 1122313)) (node (lf 106114751766673) (lf 963870381855916086) (lf 106114751766673) (lf 106114751766673)) (node (lf 135804250415303) (lf 1103490773510832196) (lf 135804250415303) (lf 135804250415303)) (node (lf 3162407) (lf 972868784883023904) (lf 3162407) (lf 3162407))) (node (node (lf 14027202705) (lf 126456723374182) (lf 14027202705) (lf 14027202705)) (node (lf 864796144030826654) (lf 8486457149184428113996) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926440472734) (lf 882806691161735176) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3440987) (lf 7453277332776530870314) (lf 3440987) (lf 3440987))) (node (node (lf 86322065875085) (lf 123158187999272) (lf 86322065875085) (lf 86322065875085)) (node (lf 14027366537) (lf 9150611998930776129622) (lf 14027366537) (lf 14027366537)) (node (lf 2040049) (lf 909828289194442764) (lf 2040049) (lf 2040049)) (lf 11543830568)) (node (node (lf 88859811120685952352403462) (lf 12886311018) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027448525) (lf 1103473178103300116) (lf 14027448525) (lf 14027448525)) (node (lf 16712130743) (lf 738672804677025814) (lf 16712130743) (lf 16712130743)) (lf 125357211287563)))) (node (node (node (node (lf 1204357) (lf 963886874261880843) (lf 1204357) (lf 1204357)) (node (lf 11611234467) (lf 117659287765078) (lf 11611234467) (lf 11611234467)) (node (lf 5704933443) (lf 134702925594656) (lf 5704933443) (lf 5704933443)) (node (lf 3162371) (lf 7969741119849947774998) (lf 3162371) (lf 3162371))) (node (node (lf 112710479093893) (lf 131948912394251) (lf 112710479093893) (lf 112710479093893)) (node (lf 11437512784544503578662) (lf 9150666024534118629430) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769429) (lf 6124985639985762959368) (lf 66526963769429) (lf 66526963769429)) (node (lf 3473717) (lf 999917870841004064) (lf 3473717) (lf 3473717))) (node (node (lf 696341) (lf 1080981568782991446) (lf 696341) (lf 696341)) (node (lf 8338874188302428700867) (lf 8855473095452583051340) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181475939) (lf 666609712812425228) (lf 7181475939) (lf 7181475939)) (node (lf 3457387) (lf 936859785516154954) (lf 3457387) (lf 3457387))) (node (node (lf 10671579287) (lf 116555346772008) (lf 10671579287) (lf 10671579287)) (node (lf 44535388921869) (lf 8486529217773582450784) (lf 44535388921869) (lf 44535388921869)) (node (lf 876591) (lf 747678904554356756) (lf 876591) (lf 876591)) (lf 100067101958198))) (node (node (node (lf 2483101701) (lf 117656804606038) (lf 2483101701) (lf 2483101701)) (node (lf 1062944631225090188) (lf 1080989266438127716) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1531272257522515988) (lf 1103478676869480486) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3326217) (lf 8191210135125922136086) (lf 3326217) (lf 3326217))) (node (node (lf 1433745) (lf 10469851176) (lf 1433745) (lf 1433745)) (node (lf 9076626847213796245654) (lf 1026938375670366294) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224275530) (lf 7674539163777948139528) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227975) (lf 936849888569327652) (lf 3227975) (lf 3227975))) (node (node (lf 100615985488019) (lf 1080990364876013670) (lf 100615985488019) (lf 100615985488019)) (node (lf 15369674949) (lf 8412724220483030745172) (lf 15369674949) (lf 15369674949)) (node (lf 195719848542244) (lf 7231799293808627335180) (lf 195719848542244) (lf 195719848542244)) (node (lf 3408249) (lf 8191291228506517274698) (lf 3408249) (lf 3408249))) (node (node (lf 12013838499) (lf 123152416636968) (lf 12013838499) (lf 12013838499)) (node (lf 8707854109071898132620) (lf 9150666050922397696102) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1666396739890462770) (lf 828753600833699860) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 126455380754443))) (node (node (node (lf 13221666949) (lf 125353386082394) (lf 13221666949) (lf 13221666949)) (node (lf 11745452199) (lf 1116998272918945846) (lf 11745452199) (lf 11745452199)) (node (lf 52232775720983) (lf 1103496269726875696) (lf 52232775720983) (lf 52232775720983)) (node (lf 3490073) (lf 792723697592205344) (lf 3490073) (lf 3490073))) (node (node (lf 5435957261) (lf 963870386285101110) (lf 5435957261) (lf 5435957261)) (node (lf 11946770586) (lf 1035953271506518116) (lf 11946770586) (lf 11946770586)) (node (lf 53332690001951) (lf 7969732104954111623176) (lf 53332690001951) (lf 53332690001951)) (node (lf 3375445) (lf 882806693175001126) (lf 3375445) (lf 3375445))) (node (node (lf 5972959253) (lf 105565330522152) (lf 5972959253) (lf 5972959253)) (node (lf 15503909063) (lf 1035945568885227606) (lf 15503909063) (lf 15503909063)) (node (lf 16577781927) (lf 6272631652368769122316) (lf 16577781927) (lf 16577781927)) (lf 136348502523915)) (node (node (lf 94569074278532) (lf 1008906383632629814) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966989007) (lf 1103500665089097736) (lf 14966989007) (lf 14966989007)) (node (lf 991351) (lf 999900282278887444) (lf 991351) (lf 991351)) (lf 1008906378532012043))) (node (node (node (lf 79174032212100) (lf 1080987063388209163) (lf 79174032212100) (lf 79174032212100)) (node (lf 864788446912544912) (lf 1008906378532306998) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 135804653068487) (lf 1103503967650562116) (lf 135804653068487) (lf 135804653068487)) (node (lf 3309863) (lf 891809487940616224) (lf 3309863) (lf 3309863))) (node (node (lf 1812127763) (lf 1026932875696308300) (lf 1812127763) (lf 1812127763)) (node (lf 12953567408) (lf 963882476483821644) (lf 12953567408) (lf 12953567408)) (node (lf 53332690018337) (lf 999900281473581064) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375457) (lf 891813893100847152) (lf 3375457) (lf 3375457))) (node (node (lf 86321998758028) (lf 131954281152552) (lf 86321998758028) (lf 86321998758028)) (node (lf 1777873) (lf 1080981565830152278) (lf 1777873) (lf 1777873)) (node (lf 16175177957) (lf 8191246158425383026700) (lf 16175177957) (lf 16175177957)) (lf 12886007848)) (node (node (lf 1035923583015338118) (lf 112161729495116) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16174948559) (lf 1103496267847827476) (lf 16174948559) (lf 16174948559)) (node (lf 1117028512710705334) (lf 891795194289324054) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 131954281341040))))) (node (node (node (node (node (lf 286725) (lf 954875276826345483) (lf 286725) (lf 286725)) (node (lf 22542605918217) (lf 963886880033259604) (lf 22542605918217) (lf 22542605918217)) (node (lf 132506252353741) (lf 1103478675795738646) (lf 132506252353741) (lf 132506252353741)) (node (lf 25233924184) (lf 6493992586751244533782) (lf 25233924184) (lf 25233924184))) (node (node (lf 1155211) (lf 1035953265466703883) (lf 1155211) (lf 1155211)) (node (lf 1499315) (lf 8412724203990356328502) (lf 1499315) (lf 1499315)) (node (lf 9076798002144061571222) (lf 1103500669920936016) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162411) (lf 114361557975072) (lf 3162411) (lf 3162411))) (node (node (lf 14161191059) (lf 1008922875233304660) (lf 14161191059) (lf 14161191059)) (node (lf 5033746499) (lf 1008918473160212556) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401054597152) (lf 8191237149027105013768) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3375461) (lf 8191246178216592326704) (lf 3375461) (lf 3375461))) (node (node (lf 1302559) (lf 1008918473160097832) (lf 1302559) (lf 1302559)) (node (lf 58829979623499) (lf 123152416637018) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906480301) (lf 675621310113693716) (lf 15906480301) (lf 15906480301)) (lf 116557292929064))) (node (node (node (lf 1597575) (lf 1026937272333533268) (lf 1597575) (lf 1597575)) (node (lf 130304007577771) (lf 126455380754522) (lf 130304007577771) (lf 130304007577771)) (node (lf 14430150867) (lf 1103473179177041956) (lf 14430150867) (lf 14430150867)) (node (lf 3260675) (lf 7305703369191469744150) (lf 3260675) (lf 3260675))) (node (node (lf 139275) (lf 1117024658043895920) (lf 139275) (lf 139275)) (node (lf 105015777091751) (lf 1117004870659801164) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384981) (lf 7969660047360073564168) (lf 14564384981) (lf 14564384981)) (node (lf 3522871) (lf 8191102056431446442020) (lf 3522871) (lf 3522871))) (node (node (lf 954848892909928580) (lf 131951865233498) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 46734412128261) (lf 8265105231896812109908) (lf 46734412128261) (lf 46734412128261)) (node (lf 6913024035) (lf 828743704692031500) (lf 6913024035) (lf 6913024035)) (node (lf 3375473) (lf 7969885257028256448574) (lf 3375473) (lf 3375473))) (node (node (lf 14966841503) (lf 1035945568885194792) (lf 14966841503) (lf 14966841503)) (node (lf 1495239061920055308) (lf 8855473106447699329120) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7583965233) (lf 6125057704176870785044) (lf 7583965233) (lf 7583965233)) (lf 116559775956999))) (node (node (node (lf 2483200005) (lf 1035945571099918422) (lf 2483200005) (lf 2483200005)) (node (lf 4228259887) (lf 131952938975338) (lf 4228259887) (lf 4228259887)) (node (lf 121510330785941) (lf 1103496269055787046) (lf 121510330785941) (lf 121510330785941)) (node (lf 3326221) (lf 7674737329858134196246) (lf 3326221) (lf 3326221))) (node (node (lf 1302663) (lf 116559776546900) (lf 1302663) (lf 1302663)) (node (lf 136352328261814) (lf 123158187999322) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305045) (lf 882780298318970888) (lf 15101305045) (lf 15101305045)) (node (lf 3195211) (lf 7969885242734605287460) (lf 3195211) (lf 3195211))) (node (node (lf 963857191810515078) (lf 12886310952) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8412670172895966150788) (lf 8486529211176512684116) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 7453178237092054122508) (lf 15906676901) (lf 15906676901)) (lf 3539321)) (node (node (lf 12013887651) (lf 1080989262411497512) (lf 12013887651) (lf 12013887651)) (node (lf 5436465223) (lf 1103466580228128776) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 7969741118750436147220) (lf 2023651) (lf 2023651)) (lf 136350985674872))) (node (node (node (lf 188423) (lf 7114276875) (lf 188423) (lf 188423)) (node (lf 1369121227842846736) (lf 8855355989767643299894) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 103367511405016791359471638) (lf 134704134553680) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293467) (lf 972867685371379744) (lf 3293467) (lf 3293467))) (node (node (lf 5436088337) (lf 1080963976596946998) (lf 5436088337) (lf 5436088337)) (node (lf 12953575607) (lf 1080990367291932774) (lf 12953575607) (lf 12953575607)) (node (lf 6376054815) (lf 8191102041038283653128) (lf 6376054815) (lf 6376054815)) (node (lf 3539285) (lf 999900283486847014) (lf 3539285) (lf 3539285))) (node (node (lf 1261056276323008520) (lf 1026920777309929512) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 13356277897) (lf 8486511197877514797142) (lf 13356277897) (lf 13356277897)) (node (lf 1892581) (lf 7010528436916257636364) (lf 1892581) (lf 1892581)) (lf 12886179851)) (node (node (lf 1368103) (lf 1116992774689718326) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 134702523580428) (lf 1712209) (lf 1712209)) (node (lf 974935) (lf 7674737328758622568468) (lf 974935) (lf 974935)) (lf 1116992772206690358)))) (node (node (node (node (lf 548875) (lf 1026932874287022156) (lf 548875) (lf 548875)) (node (lf 1333088032240467976) (lf 1035944474071318612) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 15101206673) (lf 1103490770423824406) (lf 15101206673) (lf 15101206673)) (node (lf 1121531563521802424) (lf 7969732112650693017622) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1155085) (lf 1080989262411497483) (lf 1155085) (lf 1155085)) (node (lf 1466515) (lf 9150593966940080570422) (lf 1466515) (lf 1466515)) (node (lf 1777753) (lf 7453115184498247565320) (lf 1777753) (lf 1777753)) (node (lf 3326251) (lf 972885277557686304) (lf 3326251) (lf 3326251))) (node (node (lf 12013756563) (lf 1080980469271363668) (lf 12013756563) (lf 12013756563)) (node (lf 14161584323) (lf 1117004865827717196) (lf 14161584323) (lf 14161584323)) (node (lf 1013431976714764496) (lf 7674755336560062316552) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3506533) (lf 936853188446388286) (lf 3506533) (lf 3506533))) (node (node (lf 6375612447) (lf 1080976068271767592) (lf 6375612447) (lf 6375612447)) (node (lf 927853687049044106) (lf 1080989262411497562) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 925799) (lf 828744804740546580) (lf 925799) (lf 925799)) (lf 125353386082344))) (node (node (node (lf 1335443) (lf 116555346771975) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 1026943871886327904) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 1103489671851704356) (lf 14430134419) (lf 14430134419)) (node (lf 3482023) (lf 882806692101259286) (lf 3482023) (lf 3482023))) (node (node (lf 647179) (lf 12886179880) (lf 647179) (lf 647179)) (node (lf 105015642841239) (lf 1026937276158738516) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885015) (lf 6124994647185017716744) (lf 16711885015) (lf 16711885015)) (node (lf 3547567) (lf 828759099465662500) (lf 3547567) (lf 3547567))) (node (node (lf 116558702747780) (lf 123155772162144) (lf 116558702747780) (lf 116558702747780)) (node (lf 11953940561512599404548) (lf 8855401042256591503444) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15369789635) (lf 7453151215494289850380) (lf 15369789635) (lf 15369789635)) (node (lf 3482023) (lf 7969930296323065118788) (lf 3482023) (lf 3482023))) (node (node (lf 1335331) (lf 123151745499176) (lf 1335331) (lf 1335331)) (node (lf 112713566560397) (lf 1035953265735155812) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506990543024) (lf 7231862348601457147924) (lf 132506990543024) (lf 132506990543024)) (lf 11543461899))) (node (node (node (lf 10000343173) (lf 117657073172566) (lf 10000343173) (lf 10000343173)) (node (lf 385067) (lf 963875885588070454) (lf 385067) (lf 385067)) (node (lf 9003002018649834406084) (lf 1103489672254357546) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260687) (lf 7969930271034297679894) (lf 3260687) (lf 3260687))) (node (node (lf 1695903) (lf 125355869569124) (lf 1695903) (lf 1695903)) (node (lf 16644571321) (lf 131954281152602) (lf 16644571321) (lf 16644571321)) (node (lf 14832803997) (lf 999873890375434248) (lf 14832803997) (lf 14832803997)) (node (lf 3391821) (lf 8191291207615796346916) (lf 3391821) (lf 3391821))) (node (node (lf 2214780949) (lf 11543461928) (lf 2214780949) (lf 2214780949)) (node (lf 12027664488512300269574) (lf 1035944469642133588) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1892455) (lf 101164465258508) (lf 1892455) (lf 1892455)) (lf 3359103)) (node (node (lf 2751766563) (lf 136347495776296) (lf 2751766563) (lf 2751766563)) (node (lf 6375989323) (lf 1103475376321282056) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 7674638249566820237332) (lf 1859763) (lf 1859763)) (lf 918834388602028086))) (node (node (node (lf 1237127) (lf 136347495645195) (lf 1237127) (lf 1237127)) (node (lf 106114751783085) (lf 8486457137089800208438) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610110881991) (lf 1103490773108179006) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195173) (lf 882796790993436704) (lf 3195173) (lf 3195173))) (node (node (lf 14026940557) (lf 12886179930) (lf 14026940557) (lf 14026940557)) (node (lf 106115691372703) (lf 1117024661869101168) (lf 106115691372703) (lf 106115691372703)) (node (lf 1008928926440472734) (lf 828759097586614280) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3539287) (lf 7969930279830390702118) (lf 3539287) (lf 3539287))) (node (node (lf 10671595675) (lf 112163071557672) (lf 10671595675) (lf 10671595675)) (node (lf 14564253833) (lf 8486529212276024311894) (lf 14564253833) (lf 14564253833)) (node (lf 16712081637) (lf 7453277316283856453644) (lf 16712081637) (lf 16712081637)) (lf 10469851143)) (node (node (lf 88858040197222780681601030) (lf 123158188621920) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12396644407632502292496) (lf 1103464382010146836) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986667575) (lf 7969930269934786052116) (lf 7986667575) (lf 7986667575)) (lf 123158187999243)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112157300195339) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736874783047434250) (lf 117659287634006) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1728595) (lf 134701314785312) (lf 1728595) (lf 1728595)) (node (lf 16376496348) (lf 7231871356900223533078) (lf 16376496348) (lf 16376496348))) (node (node (lf 112710479126669) (lf 1117019160485757030) (lf 112710479126669) (lf 112710479126669)) (node (lf 169328146415636) (lf 8855473083357955145782) (lf 169328146415636) (lf 169328146415636)) (node (lf 66526963769431) (lf 5534689829625983565832) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326257) (lf 999910174259494944) (lf 3326257) (lf 3326257))) (node (node (lf 172051) (lf 1026938373254447190) (lf 172051) (lf 172051)) (node (lf 15235342531) (lf 8855464088253328293964) (lf 15235342531) (lf 15235342531)) (node (lf 123709823844560) (lf 8191327221019652587528) (lf 123709823844560) (lf 123709823844560)) (node (lf 3359083) (lf 972885284000301124) (lf 3359083) (lf 3359083))) (node (node (lf 4228112407) (lf 1008922871206674472) (lf 4228112407) (lf 4228112407)) (node (lf 113263322349706) (lf 131948912394330) (lf 113263322349706) (lf 113263322349706)) (node (lf 876647) (lf 6051225691885624573972) (lf 876647) (lf 876647)) (lf 131948911853575))) (node (node (node (lf 1089541) (lf 1117009264881107028) (lf 1089541) (lf 1089541)) (node (lf 792728653582860428) (lf 1117015864433901664) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933972369429) (lf 1103500666968145956) (lf 48933972369429) (lf 48933972369429)) (node (lf 3211529) (lf 999900282413105174) (lf 3211529) (lf 3211529))) (node (node (lf 1187979) (lf 123155772080168) (lf 1187979) (lf 1187979)) (node (lf 7010591510958326464662) (lf 1117009268706312276) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711950553) (lf 7674521149379438624776) (lf 16711950553) (lf 16711950553)) (node (lf 3342661) (lf 855785095276511268) (lf 3342661) (lf 3342661))) (node (node (lf 5838725143) (lf 1080989265364385892) (lf 5838725143) (lf 5838725143)) (node (lf 14295867589) (lf 116555346821204) (lf 14295867589) (lf 14295867589)) (node (lf 1035953273856082082) (lf 675616912067182604) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3506547) (lf 7969930297422576746566) (lf 3506547) (lf 3506547))) (node (node (lf 6644097059) (lf 136347495645224) (lf 6644097059) (lf 6644097059)) (node (lf 8707854109071898132676) (lf 9150666049822886068324) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811091) (lf 7969732111551181389844) (lf 811091) (lf 811091)) (lf 123156846174304))) (node (node (node (lf 11074117765) (lf 1117010364392734806) (lf 11074117765) (lf 11074117765)) (node (lf 11879702699) (lf 1035933479626129462) (lf 11879702699) (lf 11879702699)) (node (lf 9003002018649834291348) (lf 1103489672657010736) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3277079) (lf 936849887898239002) (lf 3277079) (lf 3277079))) (node (node (lf 1140957193) (lf 136350985846904) (lf 1140957193) (lf 1140957193)) (node (lf 12752142506) (lf 123158188081248) (lf 12752142506) (lf 12752142506)) (node (lf 53332690034775) (lf 7231862342004387381256) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211601) (lf 7305703377987562766374) (lf 3211601) (lf 3211601))) (node (node (lf 5972959255) (lf 11543593000) (lf 5972959255) (lf 5972959255)) (node (lf 98531217821735768159698950) (lf 1117009263874359380) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007367) (lf 936825693675978764) (lf 15504007367) (lf 15504007367)) (lf 3506559)) (node (node (lf 10773348921001831055364) (lf 954863188104085558) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 778319) (lf 1103489669972656136) (lf 778319) (lf 778319)) (node (lf 2007269) (lf 891813891221798932) (lf 2007269) (lf 2007269)) (lf 100064618561590))) (node (node (node (lf 2751537157) (lf 123154362876000) (lf 2751537157) (lf 2751537157)) (node (lf 132504104607917) (lf 8486466144289054965814) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311441649815) (lf 1103492972534120516) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211559) (lf 936842186350477344) (lf 3211559) (lf 3211559))) (node (node (lf 936845489248239752) (lf 12886179946) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 106115691389105) (lf 954875278302806092) (lf 106115691389105) (lf 106115691389105)) (node (lf 122609909481630) (lf 891813890416492552) (lf 122609909481630) (lf 122609909481630)) (node (lf 3473755) (lf 7969903260431649685546) (lf 3473755) (lf 3473755))) (node (node (lf 121506572230805) (lf 125357211287592) (lf 121506572230805) (lf 121506572230805)) (node (lf 1777861) (lf 1035945569153761366) (lf 1777861) (lf 1777861)) (node (lf 136355549855972) (lf 936849886958714892) (lf 136355549855972) (lf 136355549855972)) (lf 11543052299)) (node (node (lf 100617059360931) (lf 131954281644144) (lf 100617059360931) (lf 100617059360931)) (node (lf 123709085573325) (lf 1103478675661520916) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577781975) (lf 747680004065984534) (lf 16577781975) (lf 16577781975)) (lf 126456723202150)))) (node (node (node (node (lf 1335429) (lf 963886877818667092) (lf 1335429) (lf 1335429)) (node (lf 11745452195) (lf 1080981569856733270) (lf 11745452195) (lf 11745452195)) (node (lf 5704933395) (lf 134703328296992) (lf 5704933395) (lf 5704933395)) (node (lf 3187075) (lf 8191102048734865047574) (lf 3187075) (lf 3187075))) (node (node (lf 112711552966797) (lf 136347495776263) (lf 112711552966797) (lf 112711552966797)) (node (lf 11437512784544503578646) (lf 112163071672396) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510288981) (lf 6493920521460625080328) (lf 6510288981) (lf 6510288981)) (node (lf 3506485) (lf 828753601907441700) (lf 3506485) (lf 3506485))) (node (node (lf 5704425477) (lf 123155772080218) (lf 5704425477) (lf 5704425477)) (node (lf 1613893) (lf 1080976068272013388) (lf 1613893) (lf 1613893)) (node (lf 6778806339) (lf 6051198665889813790732) (lf 6778806339) (lf 6778806339)) (node (lf 3506539) (lf 972888582535184458) (lf 3506539) (lf 3506539))) (node (node (lf 12819095707) (lf 1080980466318344232) (lf 12819095707) (lf 12819095707)) (node (lf 42336231399437) (lf 1026943867457142880) (lf 42336231399437) (lf 42336231399437)) (node (lf 843855) (lf 101165002129428) (lf 843855) (lf 843855)) (lf 12886310919))) (node (node (node (lf 4630585349) (lf 117653784674315) (lf 4630585349) (lf 4630585349)) (node (lf 1062946280693858444) (lf 1117018063457157220) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531270608053633044) (lf 134702523793446) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178765) (lf 7453367393773962166294) (lf 3178765) (lf 3178765))) (node (node (lf 1695889) (lf 131951865233448) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651826838) (lf 1035945574925123670) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224275482) (lf 738665108095631368) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260743) (lf 972878685588357156) (lf 3260743) (lf 3260743))) (node (node (lf 118208171532435) (lf 131951865233514) (lf 118208171532435) (lf 118208171532435)) (node (lf 14295801989) (lf 8486511196778003169364) (lf 14295801989) (lf 14295801989)) (node (lf 1603336999258325028) (lf 7453160222693544607756) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424633) (lf 8191327257303536304202) (lf 3424633) (lf 3424633))) (node (node (lf 15235063971) (lf 1080987063388209192) (lf 15235063971) (lf 15235063971)) (node (lf 8707854107422429315212) (lf 1117024657037197418) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023669) (lf 7010510426915794632724) (lf 2023669) (lf 2023669)) (lf 11543592967))) (node (node (node (lf 13221798021) (lf 125351037190155) (lf 13221798021) (lf 13221798021)) (node (lf 12819226795) (lf 918834385582129206) (lf 12819226795) (lf 12819226795)) (node (lf 48934106488855) (lf 1103500667773452336) (lf 48934106488855) (lf 48934106488855)) (node (lf 3522841) (lf 101166075904032) (lf 3522841) (lf 3522841))) (node (node (lf 2214731785) (lf 100066027847734) (lf 2214731785) (lf 2214731785)) (node (lf 1564735) (lf 125357211336804) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 8191093033839028895752) (lf 6510338079) (lf 6510338079)) (node (lf 3391829) (lf 891813892429758502) (lf 3391829) (lf 3391829))) (node (node (lf 5972860937) (lf 918834384642424872) (lf 5972860937) (lf 5972860937)) (node (lf 127008023044291) (lf 117654858448982) (lf 127008023044291) (lf 127008023044291)) (node (lf 15503777959) (lf 7453223273088327909388) (lf 15503777959) (lf 15503777959)) (lf 10469310471)) (node (node (lf 125355869642914) (lf 1026920782142144566) (lf 125355869642914) (lf 125355869642914)) (node (lf 13893198023) (lf 1103463281961631756) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 7674701299961603538964) (lf 8121147495) (lf 8121147495)) (lf 1026920779659116598))) (node (node (node (lf 106507) (lf 1117015861950873696) (lf 106507) (lf 106507)) (node (lf 1080961229026328720) (lf 1026920777310224438) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122609976533143) (lf 1103496271203270726) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326247) (lf 936845484885409824) (lf 3326247) (lf 3326247))) (node (node (lf 5570224147) (lf 1035940074951065676) (lf 5570224147) (lf 5570224147)) (node (lf 12953518256) (lf 8412679180088710447180) (lf 12953518256) (lf 12953518256)) (node (lf 53332689952801) (lf 7969849198544423469064) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408225) (lf 936849889374634032) (lf 3408225) (lf 3408225))) (node (node (lf 120956816408724) (lf 136352327729192) (lf 120956816408724) (lf 120956816408724)) (node (lf 1712265) (lf 1117010363385987158) (lf 1712265) (lf 1712265)) (node (lf 16175177933) (lf 7969903243938975268876) (lf 16175177933) (lf 16175177933)) (lf 12885229579)) (node (node (lf 1035927981061849222) (lf 1008918478260535372) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 132506252353743) (lf 1103500665894404116) (lf 132506252353743) (lf 132506252353743)) (node (lf 2039929) (lf 936831191234117654) (lf 2039929) (lf 2039929)) (lf 131954281152523))))) (node (node (node (node (node (lf 548869) (lf 112159246467148) (lf 548869) (lf 548869)) (node (lf 26940786663433) (lf 116559776006228) (lf 26940786663433) (lf 26940786663433)) (node (lf 123709085556881) (lf 134702523662358) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130777) (lf 828752501456273430) (lf 16712130777) (lf 16712130777))) (node (node (lf 1269899) (lf 125351439925259) (lf 1269899) (lf 1269899)) (node (lf 12282388643) (lf 8486511180285328752694) (lf 12282388643) (lf 12282388643)) (node (lf 9076770979996205891734) (lf 1103503968992739416) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195179) (lf 118759604551712) (lf 3195179) (lf 3195179))) (node (node (lf 10403111059) (lf 1026937273742819412) (lf 10403111059) (lf 10403111059)) (node (lf 6644392003) (lf 1026932871938129996) (lf 6644392003) (lf 6644392003)) (node (lf 123710025212121) (lf 7674737322161552801800) (lf 123710025212121) (lf 123710025212121)) (node (lf 3391845) (lf 7969930285327948841008) (lf 3391845) (lf 3391845))) (node (node (lf 2214846491) (lf 1026932871938015272) (lf 2214846491) (lf 2214846491)) (node (lf 99739700883462732043010058) (lf 1080987063388209242) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080994217999302828) (lf 6051207677487115059220) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 117656804573224))) (node (node (node (lf 1204363) (lf 1026937269984591883) (lf 1204363) (lf 1204363)) (node (lf 95119232770189) (lf 11543593050) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 1103478676735262756) (lf 14295916739) (lf 14295916739)) (node (lf 3293443) (lf 7674638250666331865110) (lf 3293443) (lf 3293443))) (node (node (lf 253969) (lf 1117024657037197323) (lf 253969) (lf 253969)) (node (lf 105015777091735) (lf 963886881375436884) (lf 105015777091735) (lf 105015777091735)) (node (lf 136903762043093) (lf 8191020976244990836744) (lf 136903762043093) (lf 136903762043093)) (node (lf 3277119) (lf 6494019616045590200356) (lf 3277119) (lf 3277119))) (node (node (lf 116558702747794) (lf 136349911810138) (lf 116558702747794) (lf 116558702747794)) (node (lf 55530505150469) (lf 8412679184486756958292) (lf 55530505150469) (lf 55530505150469)) (node (lf 7181459523) (lf 7010429357724455305228) (lf 7181459523) (lf 7181459523)) (node (lf 3408241) (lf 8191246185913173721150) (lf 3408241) (lf 3408241))) (node (node (lf 6509830175) (lf 117654858416168) (lf 6509830175) (lf 6509830175)) (node (lf 114912724082885) (lf 1080987063388291168) (lf 114912724082885) (lf 114912724082885)) (node (lf 202317723467824) (lf 6493992585651732906004) (lf 202317723467824) (lf 202317723467824)) (lf 116559775957003))) (node (node (node (lf 4630683653) (lf 1035945568885194763) (lf 4630683653) (lf 4630683653)) (node (lf 401455) (lf 136350985551978) (lf 401455) (lf 401455)) (node (lf 117112149942421) (lf 1103500667102363686) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162383) (lf 8191246163922941165590) (lf 3162383) (lf 3162383))) (node (node (lf 1433735) (lf 117659288174678) (lf 1433735) (lf 1433735)) (node (lf 136352328261814) (lf 125357211287642) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305037) (lf 909801896485847048) (lf 15101305037) (lf 15101305037)) (node (lf 3244363) (lf 8191246171619522560036) (lf 3244363) (lf 3244363))) (node (node (lf 963870385950048390) (lf 112161729380392) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1630279) (lf 1026937270387376212) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 747674506507845644) (lf 15369543845) (lf 15369543845)) (lf 3187075)) (node (node (lf 15235113123) (lf 126450951569448) (lf 15235113123) (lf 15235113123)) (node (lf 6376005711) (lf 134699301470216) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 8191102047635353419796) (lf 2023635) (lf 2023635)) (lf 136350985551883))) (node (node (node (lf 319495) (lf 131950455947354) (lf 319495) (lf 319495)) (node (lf 11216124826914795094032) (lf 9150503894947532996662) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103367511432038939215052822) (lf 134704671424600) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3277089) (lf 999889283538255904) (lf 3277089) (lf 3277089))) (node (node (lf 5436219409) (lf 112163072213068) (lf 5436219409) (lf 5436219409)) (node (lf 12953575599) (lf 1117019164310962278) (lf 12953575599) (lf 12953575599)) (node (lf 123710025162959) (lf 7453250292487068925960) (lf 123710025162959) (lf 123710025162959)) (node (lf 3359063) (lf 7969876236634862157862) (lf 3359063) (lf 3359063))) (node (node (lf 1269787) (lf 1035927976698888232) (lf 1269787) (lf 1269787)) (node (lf 14564335815) (lf 1008923971389489238) (lf 14564335815) (lf 14564335815)) (node (lf 16712081639) (lf 7453250294686092181516) (lf 16712081639) (lf 16712081639)) (lf 116558702633044)) (node (node (lf 56627600613411) (lf 116561118855252) (lf 56627600613411) (lf 56627600613411)) (node (lf 53331750412365) (lf 1103486371706159116) (lf 53331750412365) (lf 53331750412365)) (node (lf 974903) (lf 8191246162823429537812) (lf 974903) (lf 974903)) (lf 117660630179926)))) (node (node (node (node (lf 286739) (lf 1026932871938015243) (lf 286739) (lf 286739)) (node (lf 1333091880732508168) (lf 116559776137300) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 16174948497) (lf 1103496267982045206) (lf 16174948497) (lf 16174948497)) (node (lf 2007277) (lf 8191093041535610290198) (lf 2007277) (lf 2007277))) (node (node (lf 1206973497100812292) (lf 1117018060974129252) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 417829) (lf 8486529194683838267446) (lf 417829) (lf 417829)) (node (lf 53332287348821) (lf 7674476113383164837896) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211569) (lf 936857579513495584) (lf 3211569) (lf 3211569))) (node (node (lf 14161240211) (lf 1117009266290393172) (lf 14161240211) (lf 14161240211)) (node (lf 15235326147) (lf 8486511192379956658252) (lf 15235326147) (lf 15235326147)) (node (lf 123709958095064) (lf 7969903241739952013320) (lf 123709958095064) (lf 123709958095064)) (node (lf 3539301) (lf 972881985465417790) (lf 3539301) (lf 3539301))) (node (node (lf 2080595991) (lf 1117004865827602472) (lf 2080595991) (lf 2080595991)) (node (lf 927853687049044106) (lf 1117018059967332442) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584145455) (lf 7674521155976508391444) (lf 7584145455) (lf 7584145455)) (lf 126452897726504))) (node (node (node (lf 1597587) (lf 116557293109332) (lf 1597587) (lf 1597587)) (node (lf 130304007577765) (lf 1035951071141085280) (lf 130304007577765) (lf 130304007577765)) (node (lf 963886882651390098) (lf 1103490771363348516) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3514795) (lf 891813891356016662) (lf 3514795) (lf 3514795))) (node (node (lf 647199) (lf 112160655638568) (lf 647199) (lf 647199)) (node (lf 100617327796375) (lf 1035944475413495892) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272277) (lf 6493929528659879837704) (lf 15101272277) (lf 15101272277)) (node (lf 3178821) (lf 7010555471708161441828) (lf 3178821) (lf 3178821))) (node (node (lf 1237015) (lf 1080987066341130336) (lf 1237015) (lf 1237015)) (node (lf 14295802051) (lf 9150548947436481200212) (lf 14295802051) (lf 14295802051)) (node (lf 15369789603) (lf 7674512144379207122956) (lf 15369789603) (lf 15369789603)) (node (lf 3359091) (lf 8191327254005001420868) (lf 3359091) (lf 3359091))) (node (node (lf 2617548835) (lf 125351037190184) (lf 2617548835) (lf 2617548835)) (node (lf 121509793849485) (lf 8855473108646722584676) (lf 121509793849485) (lf 121509793849485)) (node (lf 974947) (lf 7305649324896429572116) (lf 974947) (lf 974947)) (lf 11543863386))) (node (node (node (lf 11074084997) (lf 1080981565829988359) (lf 11074084997) (lf 11074084997)) (node (lf 4228243495) (lf 105565330817078) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834406036) (lf 1103490771766001706) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293455) (lf 8191291199919214952470) (lf 3293455) (lf 3293455))) (node (node (lf 1695919) (lf 126455381196902) (lf 1695919) (lf 1695919)) (node (lf 12819259547) (lf 136352327729242) (lf 12819259547) (lf 12819259547)) (node (lf 14832738461) (lf 6125057697579801018376) (lf 14832738461) (lf 14832738461)) (node (lf 3457357) (lf 8191327236412815376420) (lf 3457357) (lf 3457357))) (node (node (lf 1543675913) (lf 123156845821992) (lf 1543675913) (lf 1543675913)) (node (lf 12027736546106338197510) (lf 8855473099850629562452) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 56631493189671) (lf 882782497342226444) (lf 56631493189671) (lf 56631493189671)) (lf 3383707)) (node (node (lf 6778298403) (lf 1117024657037197352) (lf 6778298403) (lf 6778298403)) (node (lf 647243) (lf 1103478674856214536) (lf 647243) (lf 647243)) (node (lf 1728691) (lf 7969786154746709934100) (lf 1728691) (lf 1728691)) (lf 954863185621057590))) (node (node (node (lf 1368199) (lf 1026943869403299936) (lf 1368199) (lf 1368199)) (node (lf 132503030849709) (lf 954863183674900534) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804653084887) (lf 1103496270666399806) (lf 135804653084887) (lf 135804653084887)) (node (lf 3227941) (lf 909818389160312864) (lf 3227941) (lf 3227941))) (node (node (lf 11879456905) (lf 123158188490848) (lf 11879456905) (lf 11879456905)) (node (lf 12819292335) (lf 8265096220299510841420) (lf 12819292335) (lf 12819292335)) (node (lf 123160269340830) (lf 7305703361494888349704) (lf 123160269340830) (lf 123160269340830)) (node (lf 3359067) (lf 8191291208715307974694) (lf 3359067) (lf 3359067))) (node (node (lf 10537361555) (lf 116561118134312) (lf 10537361555) (lf 10537361555)) (node (lf 1630345) (lf 1026938369899003990) (lf 1630345) (lf 1630345)) (node (lf 1974501) (lf 8191147079233580695564) (lf 1974501) (lf 1974501)) (lf 10469851147)) (node (node (lf 88859811084653856798556166) (lf 125357211877476) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12396716465226540220432) (lf 134700106776596) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16712130791) (lf 8191291198819703324692) (lf 16712130791) (lf 16712130791)) (lf 125357211287559)))) (node (node (node (node (lf 1106053) (lf 1080976068271767563) (lf 1106053) (lf 1106053)) (node (lf 10994736874783047434250) (lf 1008923975818674262) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5839167571) (lf 134701985955872) (lf 5839167571) (lf 5839167571)) (node (lf 778303) (lf 7305658333195195957270) (lf 778303) (lf 778303))) (node (node (lf 112711552868493) (lf 1117019159478976523) (lf 112711552868493) (lf 112711552868493)) (node (lf 1499191) (lf 1080963973644107830) (lf 1499191) (lf 1499191)) (node (lf 6510288983) (lf 666607513789169672) (lf 6510288983) (lf 6510288983)) (node (lf 3375413) (lf 972891874627551264) (lf 3375413) (lf 3375413))) (node (node (lf 5704425491) (lf 1035945572509204566) (lf 5704425491) (lf 5704425491)) (node (lf 14161633475) (lf 9150611993433217990732) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 5534689831825006821388) (lf 1859683) (lf 1859683)) (node (lf 3391851) (lf 972886383511928902) (lf 3391851) (lf 3391851))) (node (node (lf 6375596055) (lf 1026937269984591912) (lf 6375596055) (lf 6375596055)) (node (lf 1679437) (lf 136347495776346) (lf 1679437) (lf 1679437)) (node (lf 7181492303) (lf 7969687075554907602964) (lf 7181492303) (lf 7181492303)) (lf 131950455947304))) (node (node (node (lf 872488965) (lf 1117009263874179083) (lf 872488965) (lf 872488965)) (node (lf 1062946280693907620) (lf 1035953270164340836) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 46734814781461) (lf 1103503965503078436) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227913) (lf 7305766419586253045782) (lf 3227913) (lf 3227913))) (node (node (lf 1187975) (lf 125354795368488) (lf 1187975) (lf 1187975)) (node (lf 9076653869361651925158) (lf 117660629811286) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1117015867454570708) (lf 7969669054559328321544) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3162439) (lf 882806693040783396) (lf 3162439) (lf 3162439))) (node (node (lf 5838921751) (lf 1117018062383415396) (lf 5838921751) (lf 5838921751)) (node (lf 15369609413) (lf 1080980466318393428) (lf 15369609413) (lf 15369609413)) (node (lf 1876069) (lf 6124994649384040972300) (lf 1876069) (lf 1876069)) (node (lf 3252619) (lf 8191327255104513048646) (lf 3252619) (lf 3252619))) (node (node (lf 11208532131) (lf 1026943867054456872) (lf 11208532131) (lf 11208532131)) (node (lf 8117504253868195217548) (lf 1080990361923174502) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811059) (lf 8191093040436098662420) (lf 811059) (lf 811059)) (lf 125355869397092))) (node (node (node (lf 13221601413) (lf 1117010364661170262) (lf 13221601413) (lf 13221601413)) (node (lf 11879702695) (lf 105565330948150) (lf 11879702695) (lf 11879702695)) (node (lf 1761367) (lf 1103490772168654896) (lf 1761367) (lf 1761367)) (node (lf 3293463) (lf 972878684917268506) (lf 3293463) (lf 3293463))) (node (node (lf 2214731789) (lf 918834390011314230) (lf 2214731789) (lf 2214731789)) (node (lf 12752142490) (lf 1080987068757049440) (lf 12752142490) (lf 12752142490)) (node (lf 6510338139) (lf 7305649318299359805448) (lf 6510338139) (lf 6510338139)) (node (lf 3244369) (lf 7969786164642314584102) (lf 3244369) (lf 3244369))) (node (node (lf 5972877321) (lf 131952938975272) (lf 5972877321) (lf 5972877321)) (node (lf 14430036163) (lf 9150666041026793046100) (lf 14430036163) (lf 14430036163)) (node (lf 15504007335) (lf 972854491231813644) (lf 15504007335) (lf 15504007335)) (lf 9060024331)) (node (node (lf 125905692565667) (lf 963870387358842934) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027448523) (lf 1103490769484300296) (lf 14027448523) (lf 14027448523)) (node (lf 2007253) (lf 936849887495585812) (lf 2007253) (lf 2007253)) (lf 100061598367755))) (node (node (node (lf 2751602697) (lf 123152416636939) (lf 2751602697) (lf 2751602697)) (node (lf 132503030833297) (lf 8855401025763917086774) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804250415255) (lf 1103496271069052996) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227943) (lf 999892582073188384) (lf 3227943) (lf 3227943))) (node (node (lf 1204243) (lf 131954281513072) (lf 1204243) (lf 1204243)) (node (lf 106115624272048) (lf 8855392030659290234956) (lf 106115624272048) (lf 106115624272048)) (node (lf 1843297) (lf 936849886690279432) (lf 1843297) (lf 1843297)) (node (lf 3490139) (lf 8191264189316566958122) (lf 3490139) (lf 3490139))) (node (node (lf 121506572230797) (lf 126456722931752) (lf 121506572230797) (lf 121506572230797)) (node (lf 14564237449) (lf 8855473100950141190230) (lf 14564237449) (lf 14564237449)) (node (lf 7181262891) (lf 972878683977744396) (lf 7181262891) (lf 7181262891)) (lf 100064618266664)) (node (node (lf 127005875298467) (lf 136352328155256) (lf 127005875298467) (lf 127005875298467)) (node (lf 132505178595533) (lf 134702523645972) (lf 132505178595533) (lf 132505178595533)) (node (lf 16577781943) (lf 792716001010778134) (lf 16577781943) (lf 16577781943)) (lf 12886007914)))) (node (node (node (node (lf 1597573) (lf 116557292978260) (lf 1597573) (lf 1597573)) (node (lf 783720904639398026) (lf 1117010366875762774) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107619411) (lf 134703462531104) (lf 6107619411) (lf 6107619411)) (node (lf 3195139) (lf 7969759134248457289750) (lf 3195139) (lf 3195139))) (node (node (lf 6346382602072256233604) (lf 136348502524010) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11437512780695877238806) (lf 1035940077366984780) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120901717) (lf 828743704423596040) (lf 8120901717) (lf 8120901717)) (node (lf 3522869) (lf 7305658340891777351716) (lf 3522869) (lf 3522869))) (node (node (lf 117108525670547) (lf 125354795368538) (lf 117108525670547) (lf 117108525670547)) (node (lf 55530505150531) (lf 1117004865827848268) (lf 55530505150531) (lf 55530505150531)) (node (lf 6778806307) (lf 6124985642184786214924) (lf 6778806307) (lf 6778806307)) (node (lf 3285391) (lf 972891881070067792) (lf 3285391) (lf 3285391))) (node (node (lf 14966579355) (lf 1117009263874179112) (lf 14966579355) (lf 14966579355)) (node (lf 44535388872717) (lf 8855464099248444571744) (lf 44535388872717) (lf 44535388872717)) (node (lf 843823) (lf 936830091722489876) (lf 843823) (lf 843823)) (lf 12886310923))) (node (node (node (lf 1409392645) (lf 1008923970718318603) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 126455380787302) (lf 1433647) (lf 1433647)) (node (lf 1531272257522401300) (lf 1103486373450989606) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3195149) (lf 7674728322658879438870) (lf 3195149) (lf 3195149))) (node (node (lf 1302667) (lf 100067102130230) (lf 1302667) (lf 1302667)) (node (lf 9076653868811560468630) (lf 117660629942358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224209946) (lf 747672307484590088) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293511) (lf 999900283352629284) (lf 3293511) (lf 3293511))) (node (node (lf 118209782145171) (lf 136349911810154) (lf 118209782145171) (lf 118209782145171)) (node (lf 15369543813) (lf 1008922871877861460) (lf 15369543813) (lf 15369543813)) (node (lf 195719848296484) (lf 7674521151578461880332) (lf 195719848296484) (lf 195719848296484)) (node (lf 3449251) (lf 8191327260602071187536) (lf 3449251) (lf 3449251))) (node (node (lf 11476983971) (lf 1117015860944044072) (lf 11476983971) (lf 11476983971)) (node (lf 8707854109071898083468) (lf 1103458883646619656) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007267) (lf 7231871355800711905300) (lf 2007267) (lf 2007267)) (lf 11543592971))) (node (node (node (lf 7231862348606289805445) (lf 126452897726554) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12819226791) (lf 8265060179407863906358) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 1103503966308384816) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195163) (lf 882795691481792544) (lf 3195163) (lf 3195163))) (node (node (lf 3288473609) (lf 1008906382558887990) (lf 3288473609) (lf 3288473609)) (node (lf 4228309039) (lf 1080989267780304996) (lf 4228309039) (lf 4228309039)) (node (lf 6376087639) (lf 828753600028393480) (lf 6376087639) (lf 6376087639)) (node (lf 3424597) (lf 909828290939273254) (lf 3424597) (lf 3424597))) (node (node (lf 5972959241) (lf 954863182198259752) (lf 5972959241) (lf 5972959241)) (node (lf 8486466157489704943750) (lf 1080981565830021206) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108012517094375590) (lf 8191093036038052151308) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 10470088744)) (node (node (lf 1026915284114751620) (lf 1035927981396901942) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966972619) (lf 1103464381473275916) (lf 14966972619) (lf 14966972619)) (node (lf 8121147479) (lf 7453367392674450538516) (lf 8121147479) (lf 8121147479)) (lf 1035927978913873974))) (node (node (node (lf 221195) (lf 1117015860944044043) (lf 221195) (lf 221195)) (node (lf 1080969475564880016) (lf 100062672404534) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 135804653068439) (lf 1103500669249847366) (lf 135804653068439) (lf 135804653068439)) (node (lf 3408169) (lf 972874282441244704) (lf 3408169) (lf 3408169))) (node (node (lf 10134659219) (lf 112160655884364) (lf 10134659219) (lf 10134659219)) (node (lf 1597507) (lf 8486466156383682871372) (lf 1597507) (lf 1597507)) (node (lf 53332287299617) (lf 7453367386077380771848) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440993) (lf 972878686393663536) (lf 3440993) (lf 3440993))) (node (node (lf 120956816408716) (lf 954875276826345512) (lf 120956816408716) (lf 120956816408716)) (node (lf 1777801) (lf 9150666042126304673878) (lf 1777801) (lf 1777801)) (node (lf 16175177901) (lf 8191264172823892541452) (lf 16175177901) (lf 16175177901)) (lf 112155286634503)) (node (node (lf 1035927981531652230) (lf 112161729626188) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15101206733) (lf 134700240994326) (lf 15101206733) (lf 15101206733)) (node (lf 206716307161176) (lf 972859988789952534) (lf 206716307161176) (lf 206716307161176)) (lf 136352327852152))))) (node (node (node (node (node (lf 155659) (lf 112156226453515) (lf 155659) (lf 155659)) (node (lf 26940786647049) (lf 1008922876307046484) (lf 26940786647049) (lf 26940786647049)) (node (lf 132505178579089) (lf 1103486372377247766) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712130745) (lf 7305649325995941199894) (lf 16712130745) (lf 16712130745))) (node (node (lf 1400971) (lf 1080989262411497479) (lf 1400971) (lf 1400971)) (node (lf 12282388627) (lf 1008906379203444790) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061472918) (lf 5460866824533992112136) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244331) (lf 122058139484192) (lf 3244331) (lf 3244331))) (node (node (lf 12013723795) (lf 1035944472997576788) (lf 12013723795) (lf 12013723795)) (node (lf 13356277955) (lf 1035940071327088716) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212113) (lf 7969885227341442498568) (lf 123710025212113) (lf 123710025212113)) (node (lf 3424613) (lf 8191291214212866113584) (lf 3424613) (lf 3424613))) (node (node (lf 2214846487) (lf 1035940071326973992) (lf 2214846487) (lf 2214846487)) (node (lf 99740291179273090748661770) (lf 1117015860944044122) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584178279) (lf 6124994653782087483412) (lf 7584178279) (lf 7584178279)) (lf 123154362794024))) (node (node (node (lf 1335435) (lf 1035944471588290644) (lf 1335435) (lf 1335435)) (node (lf 130303739125925) (lf 131952938975322) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295916691) (lf 134702523777060) (lf 14295916691) (lf 14295916691)) (node (lf 3318163) (lf 7969786155846221561878) (lf 3318163) (lf 3318163))) (node (node (lf 385041) (lf 11544002600) (lf 385041) (lf 385041)) (node (lf 101717107859607) (lf 116561118183508) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272279) (lf 675614713043927048) (lf 15101272279) (lf 15101272279)) (node (lf 3309887) (lf 7010528450110397169700) (lf 3309887) (lf 3309887))) (node (node (lf 116558232961156) (lf 1026943870812586080) (lf 116558232961156) (lf 116558232961156)) (node (lf 55531042021381) (lf 8486466160781729382484) (lf 55531042021381) (lf 55531042021381)) (node (lf 7181459491) (lf 7231790286609372577804) (lf 7181459491) (lf 7181459491)) (node (lf 3441009) (lf 8191327250706466537534) (lf 3441009) (lf 3441009))) (node (node (lf 6509830161) (lf 1080981565829988392) (lf 6509830161) (lf 6509830161)) (node (lf 121510062301387) (lf 1117015860944126048) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175177905) (lf 828752501322055700) (lf 16175177905) (lf 16175177905)) (lf 117659288002646))) (node (node (node (lf 4630814725) (lf 117656804737110) (lf 4630814725) (lf 4630814725)) (node (lf 3154468903) (lf 1117024660526923888) (lf 3154468903) (lf 3154468903)) (node (lf 119311307415701) (lf 1103503965637296166) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211535) (lf 7674755344256643710998) (lf 3211535) (lf 3211535))) (node (node (lf 1695879) (lf 11544002650) (lf 1695879) (lf 1695879)) (node (lf 16644513974) (lf 126456722931802) (lf 16644513974) (lf 16644513974)) (node (lf 15101304989) (lf 936823494652723208) (lf 15101304989) (lf 15101304989)) (node (lf 3293515) (lf 8191264186018032074788) (lf 3293515) (lf 3293515))) (node (node (lf 963870386419851398) (lf 116559775957032) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 56630687883331) (lf 8855464092651374805076) (lf 56630687883331) (lf 56630687883331)) (node (lf 130307497435301) (lf 765688905285763084) (lf 130307497435301) (lf 130307497435301)) (lf 3219847)) (node (node (lf 8338730055520019054755) (lf 1080990361923141672) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 663631) (lf 1103472077786349576) (lf 663631) (lf 663631)) (node (lf 2023603) (lf 7674611227969055965204) (lf 2023603) (lf 2023603)) (lf 136350985707640))) (node (node (node (lf 581639) (lf 131948912263179) (lf 581639) (lf 581639)) (node (lf 1369155862660497424) (lf 954863182601158710) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 119311441748167) (lf 134705074077790) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326241) (lf 792724797103849504) (lf 3326241) (lf 3326241))) (node (node (lf 9731940489) (lf 116561118724180) (lf 9731940489) (lf 9731940489)) (node (lf 12953575583) (lf 131954281152618) (lf 12953575583) (lf 12953575583)) (node (lf 123710025162911) (lf 7969759126551875895304) (lf 123710025162911) (lf 123710025162911)) (node (lf 3408215) (lf 8191237165519779430438) (lf 3408215) (lf 3408215))) (node (node (lf 1270031589404983306) (lf 100062672109608) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1712327) (lf 8855446079352376918102) (lf 1712327) (lf 1712327)) (node (lf 1974503) (lf 7674611223571009454092) (lf 1974503) (lf 1974503)) (lf 10469720075)) (node (node (lf 56628003282983) (lf 117660630483030) (lf 56628003282983) (lf 56628003282983)) (node (lf 62128917192781) (lf 1103490769752735756) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986798679) (lf 7674755343157132083220) (lf 7986798679) (lf 7986798679)) (lf 12886007898)))) (node (node (node (node (lf 548883) (lf 1035940071326973963) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 1080980470345105492) (lf 1400875) (lf 1400875)) (node (lf 132506252353681) (lf 1103500666028621846) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007261) (lf 6494001593950499291158) (lf 2007261) (lf 2007261))) (node (node (lf 9887797105876965343236) (lf 126450951569419) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 417813) (lf 8855464076158700388406) (lf 417813) (lf 417813)) (node (lf 66526426882133) (lf 7969624018563054534664) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244337) (lf 936859778536783904) (lf 3244337) (lf 3244337))) (node (node (lf 7748434236364146507923) (lf 117658213892182) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13624729795) (lf 1008918473831350348) (lf 13624729795) (lf 13624729795)) (node (lf 123709958095056) (lf 7969930263337716285448) (lf 123709958095056) (lf 123709958095056)) (node (lf 3359079) (lf 909834889216999492) (lf 3359079) (lf 3359079))) (node (node (lf 4228112411) (lf 963886874261880872) (lf 4228112411) (lf 4228112411)) (node (lf 113263389532298) (lf 126450951569498) (lf 113263389532298) (lf 113263389532298)) (node (lf 925775) (lf 7969669061156398088212) (lf 925775) (lf 925775)) (lf 9060565032))) (node (node (node (lf 1597603) (lf 116555346771979) (lf 1597603) (lf 1597603)) (node (lf 130304007577741) (lf 123156845903968) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 1103492970386636836) (lf 1744981) (lf 1744981)) (node (lf 3547567) (lf 936849887629803542) (lf 3547567) (lf 3547567))) (node (node (lf 647215) (lf 116558702215208) (lf 647215) (lf 647215)) (node (lf 105015642742935) (lf 116561118314580) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930389) (lf 828744803935240200) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195205) (lf 7305703376888051138596) (lf 3195205) (lf 3195205))) (node (node (lf 5838659603) (lf 1035953269090599012) (lf 5838659603) (lf 5838659603)) (node (lf 15369543875) (lf 1008922871206723668) (lf 15369543875) (lf 15369543875)) (node (lf 15504007363) (lf 7969660049559096819724) (lf 15504007363) (lf 15504007363)) (node (lf 3391859) (lf 7674755370644922777670) (lf 3391859) (lf 3391859))) (node (node (lf 2885984291) (lf 7114276904) (lf 2885984291) (lf 2885984291)) (node (lf 130306155323589) (lf 1080989262411546724) (lf 130306155323589) (lf 130306155323589)) (node (lf 974931) (lf 7453223277486374420500) (lf 974931) (lf 974931)) (lf 123156846141536))) (node (node (node (lf 13221568645) (lf 1080981567373705302) (lf 13221568645) (lf 13221568645)) (node (lf 385063) (lf 1008911881861857334) (lf 385063) (lf 385063)) (node (lf 9002984002601856041108) (lf 134702523875376) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326223) (lf 8191327228716233981974) (lf 3326223) (lf 3326223))) (node (node (lf 7600842271574581133446) (lf 11544002666) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819194011) (lf 1026943873228505184) (lf 12819194011) (lf 12819194011)) (node (lf 1008927826794610844) (lf 6493992579054663139336) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3490125) (lf 828755801064947750) (lf 3490125) (lf 3490125))) (node (node (lf 5972877333) (lf 125355869110312) (lf 5972877333) (lf 5972877333)) (node (lf 12027736550504384708614) (lf 9150621005030519259220) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6912794663) (lf 891789696731185164) (lf 6912794663) (lf 6912794663)) (lf 3408255)) (node (node (lf 6778331173) (lf 105565331488822) (lf 6778331173) (lf 6778331173)) (node (lf 6375989319) (lf 134702523547656) (lf 6375989319) (lf 6375989319)) (node (lf 1108019663920054450) (lf 8191147083631627206676) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 954863182198259723))) (node (node (node (lf 1630343) (lf 1035951068658057312) (lf 1630343) (lf 1630343)) (node (lf 132504104607919) (lf 8855392018564662329398) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610110881943) (lf 1103500668712976446) (lf 122610110881943) (lf 122610110881943)) (node (lf 3309861) (lf 936839987327189024) (lf 3309861) (lf 3309861))) (node (node (lf 14026940553) (lf 125357211746404) (lf 14026940553) (lf 14026940553)) (node (lf 12819292319) (lf 8412670172889455689804) (lf 12819292319) (lf 12819292319)) (node (lf 123160269275294) (lf 7969786148149640167432) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391835) (lf 8191327237512327004198) (lf 3391835) (lf 3391835))) (node (node (lf 711654513434574986) (lf 117660629778472) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1712325) (lf 8855464093750886432854) (lf 1712325) (lf 1712325)) (node (lf 2040037) (lf 882806691430170636) (lf 2040037) (lf 2040037)) (lf 136349911810059)) (node (node (lf 88859811120685952419553286) (lf 126456723505254) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12396716473473078771728) (lf 1103472078591655956) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16712130775) (lf 8191327227616722354196) (lf 16712130775) (lf 16712130775)) (lf 125357211574372)))) (node (node (node (node (lf 1138821) (lf 963886877550231636) (lf 1138821) (lf 1138821)) (node (lf 11745468587) (lf 1026938374328189014) (lf 11745468587) (lf 11745468587)) (node (lf 6107603027) (lf 16443179040) (lf 6107603027) (lf 6107603027)) (node (lf 210014640521278) (lf 7674593214670058078230) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 95118293049477) (lf 131948912394247) (lf 95118293049477) (lf 95118293049477)) (node (lf 34638307581975) (lf 1116992771199942710) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901719) (lf 6051198663690790535176) (lf 8120901719) (lf 8120901719)) (node (lf 3391797) (lf 999913472794427424) (lf 3391797) (lf 3391797))) (node (node (lf 172037) (lf 117658214023254) (lf 172037) (lf 172037)) (node (lf 15235375299) (lf 1035940071595622476) (lf 15235375299) (lf 15235375299)) (node (lf 6913040483) (lf 5682263784414951669772) (lf 6913040483) (lf 6913040483)) (node (lf 3441003) (lf 999907981276201030) (lf 3441003) (lf 3441003))) (node (node (lf 6375858207) (lf 1035944469373550632) (lf 6375858207) (lf 6375858207)) (node (lf 44535388921925) (lf 1117024657037197402) (lf 44535388921925) (lf 44535388921925)) (node (lf 7181492271) (lf 738671705165398036) (lf 7181492271) (lf 7181492271)) (lf 136348502523944))) (node (node (node (lf 1409359877) (lf 1117009265149542484) (lf 1409359877) (lf 1409359877)) (node (lf 1062946280693907596) (lf 125355869159524) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1531272257522516036) (lf 1103475378334548006) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293449) (lf 7969849206241004863510) (lf 3293449) (lf 3293449))) (node (node (lf 1302673) (lf 126454307012648) (lf 1302673) (lf 1302673)) (node (lf 9076653869361651925142) (lf 1008923977160851542) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909840411) (lf 8191029983444245594120) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211591) (lf 891813892295540772) (lf 3211591) (lf 3211591))) (node (node (lf 84023517546408279781031942) (lf 126454307045478) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13758931077) (lf 1117009263874228308) (lf 13758931077) (lf 13758931077)) (node (lf 195719848542276) (lf 6493929530858903093260) (lf 195719848542276) (lf 195719848542276)) (node (lf 3375481) (lf 7969930299621600002122) (lf 3375481) (lf 3375481))) (node (node (lf 11476967587) (lf 1035951066443415592) (lf 11476967587) (lf 11476967587)) (node (lf 8707800064226900869260) (lf 1117019159479009382) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 679987) (lf 6494001592850987663380) (lf 679987) (lf 679987)) (lf 125355869110283))) (node (node (node (lf 11074183301) (lf 123151745499147) (lf 11074183301) (lf 11074183301)) (node (lf 12819243183) (lf 1080969475899916342) (lf 12819243183) (lf 12819243183)) (node (lf 52232775721031) (lf 1103492971191943216) (lf 52232775721031) (lf 52232775721031)) (node (lf 3408153) (lf 747687700647411744) (lf 3408153) (lf 3408153))) (node (node (lf 3288473613) (lf 954863187030343734) (lf 3288473613) (lf 3288473613)) (node (lf 12752076954) (lf 1117015865776078944) (lf 12752076954) (lf 12752076954)) (node (lf 6510338135) (lf 7674584199774221926408) (lf 6510338135) (lf 6510338135)) (node (lf 3342673) (lf 855785095410728998) (lf 3342673) (lf 3342673))) (node (node (lf 2214764553) (lf 136350985551912) (lf 2214764553) (lf 2214764553)) (node (lf 14430101703) (lf 1026938369496268886) (lf 14430101703) (lf 14430101703)) (node (lf 16577781959) (lf 999876089398689804) (lf 16577781959) (lf 16577781959)) (lf 117656804573195)) (node (node (lf 125905692565637) (lf 100067101589558) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027448519) (lf 1103496267042521096) (lf 14027448519) (lf 14027448519)) (node (lf 2023543) (lf 972878684514615316) (lf 2023543) (lf 2023543)) (lf 1008906381149601846))) (node (node (node (lf 9740061023700435124228) (lf 1080987064931844192) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 132504104607889) (lf 9150548930943806783542) (lf 132504104607889) (lf 132504104607889)) (node (lf 122609976631495) (lf 1103500669115629636) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260711) (lf 882802288551657504) (lf 3260711) (lf 3260711))) (node (node (lf 1812111379) (lf 136352328024184) (lf 1812111379) (lf 1812111379)) (node (lf 12953567416) (lf 9150539935839179931724) (lf 12953567416) (lf 12953567416)) (node (lf 53332690018385) (lf 972878683709308936) (lf 53332690018385) (lf 53332690018385)) (node (lf 3318163) (lf 8191291210914331230250) (lf 3318163) (lf 3318163))) (node (node (lf 121506572181645) (lf 12885770280) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613961) (lf 9150621006130030886998) (lf 1613961) (lf 1613961)) (node (lf 1630361895557480490) (lf 7453340366678639755276) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 12885229575)) (node (node (lf 819750800901554310) (lf 963882481986748492) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15101206735) (lf 1103490770289606676) (lf 15101206735) (lf 15101206735)) (node (lf 16577650871) (lf 101165136347158) (lf 16577650871) (lf 16577650871)) (lf 12885770251)))) (node (node (node (node (lf 1204359) (lf 116554273030155) (lf 1204359) (lf 1204359)) (node (lf 97318390292645) (lf 123156845822042) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839151171) (lf 134704133701664) (lf 5839151171) (lf 5839151171)) (node (lf 3227907) (lf 828759098526138390) (lf 3227907) (lf 3227907))) (node (node (lf 7526974222789667537028) (lf 136347495776267) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101717107957927) (lf 112163071803468) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120967257) (lf 7010429355525432049672) (lf 8120967257) (lf 8120967257)) (node (lf 3359031) (lf 7674593222366639472676) (lf 3359031) (lf 3359031))) (node (node (lf 117108525670533) (lf 126454307012698) (lf 117108525670533) (lf 117108525670533)) (node (lf 55531042021443) (lf 9150666036628746534988) (lf 55531042021443) (lf 55531042021443)) (node (lf 7181492323) (lf 6272559594774731063308) (lf 7181492323) (lf 7181492323)) (node (lf 3309935) (lf 999913478834339920) (lf 3309935) (lf 3309935))) (node (node (lf 12819095703) (lf 117653784674344) (lf 12819095703) (lf 12819095703)) (node (lf 1495239061920104460) (lf 9150612004428334268512) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 13503521123394619293742) (lf 972858889278324756) (lf 13503521123394619293742) (lf 13503521123394619293742)) (lf 112161729380359))) (node (node (node (lf 2483134469) (lf 1008923973604081750) (lf 2483134469) (lf 2483134469)) (node (lf 3288719403) (lf 1080990365949755494) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530389) (lf 1103489671985922086) (lf 119311307530389) (lf 119311307530389)) (node (lf 3244301) (lf 7969876227838769135638) (lf 3244301) (lf 3244301))) (node (node (lf 1433739) (lf 12886311068) (lf 1433739) (lf 1433739)) (node (lf 136902151184567) (lf 1080981571198910550) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558295504352788506) (lf 792708304429383688) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3342663) (lf 7969876235535350530084) (lf 3342663) (lf 3342663))) (node (node (lf 118209782210711) (lf 1117024659453182064) (lf 118209782210711) (lf 118209782210711)) (node (lf 125908377247941) (lf 8855446078252865290324) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789605) (lf 7969669056758351577100) (lf 15369789605) (lf 15369789605)) (lf 3473785)) (node (node (lf 12013854883) (lf 1035953265466703912) (lf 12013854883) (lf 12013854883)) (node (lf 1695823) (lf 1103463281693196296) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 7305658332095684329492) (lf 2007251) (lf 2007251)) (lf 11543863402))) (node (node (node (lf 1105927) (lf 126450683035659) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 8412634131997808754742) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 134703329247300) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244315) (lf 891802890870751264) (lf 3244315) (lf 3244315))) (node (node (lf 5435957257) (lf 1035927980323160118) (lf 5435957257) (lf 5435957257)) (node (lf 4228309023) (lf 1117018064799334500) (lf 4228309023) (lf 4228309023)) (node (lf 6376087583) (lf 7305658325498614562824) (lf 6376087583) (lf 6376087583)) (node (lf 3473749) (lf 936849888703545382) (lf 3473749) (lf 3473749))) (node (node (lf 1261056276323024916) (lf 100061598367784) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 14564253893) (lf 1117010363385856086) (lf 14564253893) (lf 14564253893)) (node (lf 16175128805) (lf 828753600296828940) (lf 16175128805) (lf 16175128805)) (lf 10469310475)) (node (node (lf 125355399856260) (lf 100067101720630) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966972615) (lf 1103473177566429196) (lf 14966972615) (lf 14966972615)) (node (lf 8121147447) (lf 7674728321559367811092) (lf 8121147447) (lf 8121147447)) (lf 100064618692662))) (node (node (node (lf 352267) (lf 1117015862219309152) (lf 352267) (lf 352267)) (node (lf 1466419) (lf 1080963973643976758) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 1103496271471706186) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3457321) (lf 107764488110112) (lf 3457321) (lf 3457321))) (node (node (lf 10403094675) (lf 963886878959517780) (lf 10403094675) (lf 10403094675)) (node (lf 4765294659) (lf 963882477557563468) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457315920) (lf 7674728314962298044424) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490145) (lf 999900284157935664) (lf 3490145) (lf 3490145))) (node (node (lf 990878240020267148) (lf 963882476215304232) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 972891882010476680) (lf 1026943867054456922) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15906676941) (lf 7969930265536739541004) (lf 15906676941) (lf 15906676941)) (lf 112159246352424)) (node (node (lf 8486322024707295297670) (lf 1080976072298594380) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16174948557) (lf 1103472078725873686) (lf 16174948557) (lf 16174948557)) (node (lf 25233924214) (lf 999881586956828694) (lf 25233924214) (lf 25233924214)) (lf 136352327729163))))))
set_option maxRecDepth 524288 in
private def p29357 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19aa2dcc7330b71189639685b88027189400946238c46004a30fc61f0025187630e80128c3318640095075830a41d2807c06d201d3f0e2f78fc29f1b021c7c640a1810602820fbc06d03ed0e36044838c872302241c841fb80da07ea0fcc06d03f107f603681fc843b021c10e444d8baa11320a0c06b0281051e0358146829301ac0a4409f8106027a04ec083013905160358144828701ac0a145498ba61522229c5d508a5113e2ea844e8897175422544518baa1142305c5d10c153d160428f4482df02140b741ff80da07fa33bc06b0ced41d603e80f702cd3f5e12180e104c51a36024806b1fad1a16346868486bb01bc1ae46a78dee1a9a839c4d7142541c603d80d7007e0232837c56704f941b60168342a0d7073c7ac5069836a077a325c359090902c632580b0a0cf01240348fd6a0cb01347c1506381e20f64067407981da01e257cc45d15f101e6010801b00f141861bd8512a0bf1024289505d8d6a18c2313c0610102189c822505b8cba1ada82cc45509e5415e5c98593172141562d183ec96b72e0c26b8b5a83df07bc05846c38e8e1b0a829c08704a6033a1c7c089071d191603080b10c8a1d14318807700060782828c4a70a250e4e0448392a09f271c2c989c8a09b27142c489c6a05f01b412a80ce8d731ae439a86498c9240ba825c3d909e5412620080cea08f02ec13e503fa07e0e4a822c3c100c20c0c1a6504380c20d32820c0b10c8a1d1436883eca07f008c067464f8c9e02c2243c4fb090d18860308620a07b0a54170503b8c8a02c281cc0b10c8a1d14318807683c307840f6472f8e921cbc2dc50378b5209f281ac6d107d540ce02b8120a063115427a84e8a05f09440584fe989f60fba0f7cfe903dd1a9638e86a49fb3004c0588fd90c391a2637b8688a05b01ac0d0846f0285198e0c7807d0cc51ac639a86b0a05706dc11b502981fa3f3a35fc6a90d7d409e15e82c68cc70b840b386a70dee198a314c629016140960298225204706dc0ec46478c8e02c27edc0b11fb6059a243c0b107de121c322502185e60af280fc2a305f140760da8fe0a03703f4035819f0281406631a863ea02f107426984ba9f9701b47e55015882e10da108c07f04213e06034804b1f01404e36b86a90c85190634486f70c81404608c8908a01f09540fb467f8e5619fa806c0b701863fc27dfc417093a3efa316c62d0dc13f2e12a8fcaa01712a416350098e9e1bbe3a486ee8dfb140437e86008e771cf439d464d8c9a02c236dc7490db5401e2f184d70c2d1d2e3a6874b1f753f3e035819f1f9d1a0e3a28682a00b00d404750038362153c0f846758e6a19d27fcc58912a918d639a86348ca3018c0588651026d18f63a3863c9fa716e47e98702842701fc03281b11ff2084c33990018e8e1a127f4cfe90ce93fd60328ff89fc716247fa4679830a19c6058808f0c5319143a2863a8c4f1afc05886290c9d186e33886790c36189c31886bd1fc53ffe32480b08c4302c432286490c36188431886b91fc73f8c03b4ffd81620d343248ffb8e6a1ae27fcc1b103d93fde181845d06a53fd651f859314853f9e7f380b09fe70234131863d0d1b1d1c3464ff1809601e27f7c0891fdb0f540674feb95ce164c57146518ca23fa639a86489fbf06d47ef4fe78c9a3f9613386918c4e1a427f1c00506993f8612e806d054607da330c71d0cc13f567ea86709fbf158c0ef4fdd8e8a19c232ec7470cb91ad63a286b49fb719747ecc7470c8d3f5e07380788cef03f40a046538ca61c7433b4fd58e8a18c27e9c74d0e593dce0448f729fa3189c33c47158e921c527e7c2a50281078633c80b10c4e19320edc1db003607827e6c06d04ba3f2e0da81f68e5301b412e81b503f118ae31587289f9317642ff4fc78bb23f1624586008d47175419984c9089518be31786a29f871754252860a9f8306fc0e085ce9f2713347c94fbf88723ef637086010c5b18b43a0409381260ef27ddc5d90c2d3ee639c86978e921a5a7dbc0cd09e13ed62f885d1057e182a7d9c5d90c013ec67ba80309f5f1b7421c4fad8bca185a34fc74d0d3d3eae27f8fa98db61d2437d4fa7882e10e27d2c13505353e8e14081e905311cc639885b88dbb1cf436e46598c5a19627d0c6d90ddb1d343764f9f8dda1d3439b4f9d8db21b963a686e49f370b5416b828904393e667ca85ce9f2f09dc13780ce9f2b00ac01685329f27024c0be4f918bd612547c7c13508c13e3612c821c8d5b0ca400986ad0e8a18627c5c5fd1f1313fc37ec73b0e7a1bf27c3c1b9036e0b627c2c47b08ee043a7c1c0691f0303b403c438b861e0e2a7bfc08907b60c3c1c94f7d81fa04827bdc1210056077a7bcc6bb1eef1c7432945578aa6155c2e74f75837206ec2e74f7387ba0e4a7b8c5ef09d13dbe081842c9edb13141dc4f6b9bde364422d8de49ed301a403c4f67898a0ef27b2c5830c253d8e1f586b5090f1d14368438b81120f6c1c54481890e17142404f5f8a0e184a276c08906123d7a274c4ed019613a27b0c3d909dd3d7e1d283d507153d762ef849f0c013d6e26686129eb317fc29c8f578e721c163a487049eab16fc7a9c5831ea313143094f4f870612fa7a6c3f70816033a7a5c7371e931d343a54f478bba125c3004f45821a05ba7a1c5df0c013d062128427006107fe0de825903fd3cfe269841d0971) (q (ReplayFast.packedGroup 6 0x1cfc14985b10bfd465e0e782930d321a6c38486e10a7216cc21c51958b6610d429d51938e4a16928c8c17d02f60144050518f89aa12e28c6c583013608da8c5c32f067a00c2836c01920d946260888438a30f12ac8a94d39a30e34f41cb8d38a30f0e641cd8e3ca30b04d47195183804e07da8c0c4a922a545fe1fe8512a2fb16e48bdc6e1086d45e637085b8a2ef13341dc51758106005c043802703be08e28b9c083010e08dc11985810e8545c6256844aa2df1c2434c515b8106021c139915aa2db184411b5167810602148b3464b8be6192a8b5c4c30942203a8b4c5190a71459e263817ca2cb0e0c25c516389363e9a7d2c5eb1f49458620a84910871457e1c185768e8f020c0128017010a1d1c0bc515d89a212ea8adc57d046d1d0e00b802703bd0a6e2ef829b0c0218bc3a1515989aa12ea8abc083010a4556308817ca2a717bc30551518e0e1d428a7c259037a07e28a6c2552289452e02a80a0a293070c0e285cea28f134c37786fb0a0145160da81f8a28713c405b8410a28303c4208513f879a0c0c2a78352a27b153c1a8513b81020f2c360513980a244e2749ce931e7613ec7484e9389ee13f4749513981d20884050513784a608723a5c74b0e6d44d628c8f58a267105c25d51319eae17fa892c06b224944be28c853aa25b4464067808505b144ae1cc83971a4d44a6315873ea24f34bc0aa8d14a013402425d512580de1202891c4b707094486354868aa23f015c093511d811a19063208210a23740640465119810e096c067511784ba07da88ac05b222715140ef51118a5e443e2fa85ce8d0b08fc1318685042144360cc81050291442e16d9109841e0b4a883c22f01d20282882c2e305060b4a422c4cd1089440e17d908b0a25440616d82f6a1ff145c29c50fd882a123421c50fb882a123480384390dba1d42095c4c30895049609580190249225616d9006911f0ccc22947698ed222542b8888ea1eb096c17850e18e021c5a86cc6cd07413f1e26a85009f8b1ce47d947698ed2220e39c8fc88ed31da4441871521b121c636d87050a6e16cc21b44c189ba1302414c4150db610da3b4c7690af2223a3b4c7690e721bbc414887121c2217e2e98612908b026c0c048298ed21ce4377807d010243d23b4c5d91f8a217c43887690bb2180424c84931052211419c88918846113a42fc76911223f1c42f90f78672114a448c4c310bf20a424e8fb2901f108c22647b9867e15223b4c7690f72217c87b8871022201f404084c70c2617542e988291106432420b90f10de2122c36e851308760ff4190880e8f731ee4447c88f112143e6245850a911f162444750f7893e176403e80810bfa1ce437790f5a1ea12f442f50f589aa217a879c4d5097943c603e808121923ebe20b8faf0de143be35786d2a1db1ce430050eb863614da874c52d0a5600c2873c3e309fd439624c843902220602871c4ad0a15438603e80810986217c8648828a1bf09cc17c50dd84e616aa3dcc57d0f71436e040807b21a5436644790d7810201fc86550d58bfa1cec38b50d387ce0e7a868d017219f1bc4866c73b0c01432e28c8576a193105c25f50c780ca1af47fd8fd11ffe00240f650c580aa027a861c38f07260c247b350c180ae077a85fc63d0d6d42f61a6905d00ed3de6031845d0e5a3de409b50bb8ba6077a85cc2430c9a1a9c17050b7898e060285ac049013d42ce2c183baa16306640a0508181b201048404f39807201da797cf39078a0f3c7974f399e720f0c79850af8a66173a856c4c92157175430950a98996184a853c4cd01410c4618983110b9d3f6e03f82491fb5429638390a38de212e281bc0f1206d42861ef835ca13f0f14360509d80d6067c067509b8342050284ccfcf00323da284bc3c7208142562bd8612a1270bc4848c28305b1423e2be8238a11b0b9c067508b84ae068c83150898946108c351508789fa0faa842c2ff0695420e008834ca1030e74047507f8992113283ec5d10c2541ee22e8136a0f33e1c0ec5077860e0d7282ac02103b1410e1188612a07718d403b5005809a3da2801c1eb052a0b027fbc2ff06993fce37684b89fe315140ed430d861a0c2c2e74fe983221b027bdc04b1ed11d3637f84fe8e93090410082ba8e8f049c265817c8577035c01f874485670acc2e382ba8e8b01ec7f9467180f619c20f0c06503c107be03281ee8cf3035433c473d81ca4152313c3c90c4d186e033861a8e6b037c1f54733878a3fa2134c24304d11cc603390028e5b0f2c7fb472b80ae3dea390c3c320851c7e03d90048427091c109407780c201da0b3c07d02cd07ae03281ea82d301f40b4434f80ce0d3a1a6c0670699023603d808c870f02041c3434b80ce0d2a1a9c06706a50d46033835083e301940f841ed80ca07b209bc063026d0e160408384811f01ec047421580fe085238ec06b1fe11c1e39e87308dd31cf437447018e7a1c1a365c7490d95187e39a861e8cdb1cd433646c18e8a40ea30cc7450c311aae3a286c08d3b1aac34e46818d561a0232dc6ab0cb51bfe38086fe8deb1c0437a46e18e021b82367c7010d9d1c6639587188d9b1cac36647098e561c22312c74d0c491c4e3a687128e1f1d3438746a98d521c8236bc6a90dad1ace35486b28def1bdc38f466f8dee19ba332c71d0cc918763a3861c8d5f1d1c357466b8e8e) (ReplayFast.packedGroup 6 0x1cec7e4523184aa07f2917c20b21fe1c1433e522d805600640ef522b853e07ea914c1b503f5489e360800b069544a62d291290c0533ee06e861a869f0bfc1a7461b99f6186a912c1a309dd1a2e0d8868aa4470c8489752218986113258bd0ff0a72146458b521f81da09f290ec4fd07dd42d607390b4a437230446583211185486610f8545036e0772338c0d9078e19c28fbc53100610e16180839707093e360de8f8c9da73b4c10291f6a42f0f742775215914e073c465521384f215f413e42b1898e4772156c08900d60ac41568fc10b9e0c5c0185211833e0bc2907c5c30b7a17247e090ef84aa07e2357c39d008203641e182ff21de421435b8ffb0d5e1b54194849b07d543be1ce804101b2124424a832921de0faa906c491092a125c5a0520b85fe0f0c1ce8041210219c431f813324133fec1a5519d8bb6145c8ce85fea39347242ff51b98a9e46e2853c0b5002a429c04e5207899a0602336c63f0cda074a902c4c908a1480e2df85bb0911142628484eaa40307642a451ff8752184a8fec6130b4e09ea8fbc2031d5d415600a9054a3eb03540475095898a42528f6c5c908a147ae0d681eaa3c7177430051e1836207827fac2471fe93d2e7a58faca3bf1d2c7e451dd8afa184a8ebc0c5016a09f28e8c01f002a17540934c8d9a160e6c64651cf8bfa47263128736a38f1a6433f820aa17b17242e184848cf301f433c4e2b9c56054473f4df38b06026c1de4cfb8022000c85e4ce38a2e14da666c27305f51e163c284ab1999333e035806923ad333666687850c12031c06184f1003e0054093806b1b364742666c4b10f0922268f68782908342fc047407380e63f62411c1df0f93160430947858ade208c3e48785002a00840ef91f5040647da411c78519c60f8c03780690f0e0dfc2b8856f0ad20c6c3ca878b0f1a0f9c28b877f0a6e0ccc38587830dc2202e08c843c8f931e1406280b500da01a400a80211a2633848ef91cf0f9215c42b7827d19de077c66c82010ef11f260358069196a007c00a8fb50f9247248f781270f06046465147c99f6a01b40348ce100d632d400a80210ade077c66c820119de0bcc67d8297039e1f6a3c2c7c90f0e125466685ef0f091f5e036806b02aa05746f947c98f921f5c30391dc8faf3ed43eb91eb0ad2478c8fd91e08f93338c00a80210f9217c42b8880b0ade077c667884090170f8c037806906fe15bc436888907ce202c199849b1045333e0e780b5018a09f40358069238e333c0aa8e02a38f01ac03482051952054c65d47c9a38e15a43e451c78ade15c405a80c504fa005401081df238d380622d8e008fdf073c3f751c78582471a769ce9d040e3b4a8fdc5ef23dd1f263f981e90f9147e6100820319dd47de035806923d3382c66c81511cc533363c391e9092a47bc3c24841802a00840ef801f23ea361c666812723de210424a8787039e21b28fac06d00d601a467091f39c32054473847d7803e00543eb91ef024e361e036806b00d247cc655815b1b0d47ce036806902aa053c64c4ccd80da01ac0348ccca3e30a040e7851721fe17a47e947d78ade210400a802103be01b403584950fae1e1c4368135039e3802420c0150042077c036806b00d21e1442081cf199b33340aa8e00a3df01bc0358423090947ae2b491e923d6126c8f6c82703d21f328f5c7d703d221ba8f4c78709361e0a8e7c0c7018617bc2784ce399c6342606380c309dd338e8e78d0900d6393c6718cb723cf054474c4d09a39e338c6848cb700d605746ff51e3892a1f5c43781e90f0d34268e78ce302aa32de037806b00d2344c65b845b1a11338e8e791e319c601ac037848123ce0afc421c7850fa207a42b48842a3cf01ac8e7806f09021f92671c06b00da01a47778ce302aa386a8f2c56f03bd478e8e791dca3c3210c3e881e90f09477e06380c323bd477606380c300d647748f0815523be38ca8f0c0c701863c848efd15309e1477606380c300d2454c2788cf8a3b733dc0a98caea3af366c8eb8c9d00d601a48ecc14b195d475e0358d9b00d233026cdcd9b02a2055c6c54d9b9b3605346fb51d583e2194c09b51d382a23a1a8e8c06919f1332e0358069196e474466551cf818e030c25584f1239d47460a58ca4a39f18241bc8f1ea39b01bc78b474d8c2e1d343a946f98df23e428e5c21f04f11ed60e787b49c5b01bc03580691c5a33cc0a88e80a3931e1409a8774a38f01b40348cdd1da2081c74d4eab840a080c75546f98dca1be27cec415238a3e747c851c5823243f28e1cf69003607da30dc61b03d947062e485cd038d46fe14182d4a37b06642398142a37706b48dcc24f03d946de0938121236b132c22540af869a02bc0f651b387d640ee81d86d4a36300740118029005e3d0422746c587820e5c1c283290d621b1237bc30907191b1e1c3859f0dee1b1a0b4c4b702d1447611f911c81f3063407c8136a35f018c0ca864ca35b10a48d5c3170b9d1aa600d81208d17091c0f8421380ce153c04085750362084c10a868b20021aa432382610b3d46a6202850ea34f0c5c1c651a58e321bca8d1c1430579241608c89048ecb04643b251a19b5a36cc22d8d84a33f01b40fc8027019d467639c87050a6d466e21185f70b9d16d62da8292a333146429b4fb9898e143a2d8c5b10e1214e42d685b50bfe3ee414945b18d32))) (q (q (ReplayFast.packedGroup 6 0x435291fc273247e48640118392a53f133483e8869247e2b32416cf55042e4a9494f882d247e2aba94fc4cd252e105c266809b07024aac2ec849d253d4aae20b84cd20fa0e04954cba7254f463c37886dd093610e40888844a54b085c430923f15914a8e1658c26a2e31ce4872871522e146a620b809b099a0e0438b871b0dba1bd4864816502fe044421d831b0f6e0f549514fed899a02248d4817d1f7205ac7f652838a32126494150d5a1aa15da951c39302fe4a86016801d024d4a7e30087390db61bbc21c90c9022205940bf529d818e0e4a872c4cd0e721b6c872529b899a217a94cc417099a498437886dd21c94a5e20192958f6e0dcc285523f81361334044827321ba48641d28407247e05ac06751c98a3e176c8e452918bde11fa932c43b234b1b843854f55870249948d28f55252249c69388908a523174c94892930b1224849238f5112554a4e2c4893ca52324ec2c9928f8ac624e2946d2610de61c643d8856317714a2e0cc810502dd49de2db84389eab46949328f7f07023d52931d27711e53d561079263098a184c2dd8f550b1224fc485820f11ea24cc49185d90a32105c2bb87170e361c1c37a82812192238c0b2928985c646fa7aac9091eaa24f4490841725123ecc39c86db202210e2944c48b091e11fc48b5263a51249c493185891259498e2c4926312654a264849285a50a24aa943c7390bfd4a16490924712794a0e2bb87170e763eca93ec2db02ca0b527d7cfaf24c14696932856f0ba2184c262820f070249f42b4926f234a49c2940c519247146962c491a4a4ff073c87f51a5a4c62e2c5d69261234a1ec2931c5190aee1c6c9318922a4fb15a493d5275a4ea2d4293dc93b0b1624da93cc0f104f949de2c488f4a4eb162c5a552739ed20dfa938c589121549be2c4926d8b262e8a935c5890b262d32934c4d509ae2c82933c315005a17442f78489235a0a0c0a05265841e0e0491585710ada23cc919c8ef0a3215dc38b923311ed3e7e2fe84171f3d498e37a9261882e463a923c417231e1764923525f80620a2c21585cea33717648cd4fa1882e3e84864525d915614642ec906a9f433e8421b4b6389ba2d8a92dc2db23bd496602d81dea4af2e9c26a8b949f3f3e7c8c7504181ca410292ac4d523bd494e28c906aa49300740ef52479f3e17fa915c217011209cc90c839300460c24927922b247e0e9c86e523f8c260ef42e08407211a0b52915c2732432022404a83ad019e184c17385c105a948661fa85aa9f7b3ef421e5217893210f2907c3ff0f6d1d2e3a58600a3f7031401851f58966142a8e1c3350a9146f60eb8548a36717647ac519ba1da1b6c38a843722e316cc2bb514b858e0bda8a1c367227b15742b94337866e0ef288ecd9f1bd613ec6f750e381be46ca363c3cd0d8d084e11f82129fb7063c7ed474581ae1d12362c3010d8942c606b911ca1330f648a14f79832a3de277ac3c70e79189e06f86269de709548e14169832205a2778c5d523353aa61e8913c807b00f404644c1883a13026f9c24904211cce071873284d30384134473184961cc2396c0670e5935ae26191709ab706fc9154d5980b648621c2c3c10709219e0ce9216906306740b747c1807a47d23dbc4cd1be51eae08291bc8ee70414858471f81da4262367c0d30e3d1a4e2aa920e815712948fd40a9833a3d12051c57d0af6028c05d8866814715ec1c74001a48e020403d925524921eac3db8d7d0ee61f0403d807f0102359491f80a3000202ac0548581044e088c4458d5b1ad6435c0e782650e361a3c34986cf0c6a1b5c1cf807707de322c27b837d1af51dce3d587b700f602042be85790ee6076c6ad47738af215f43b947b7a48e495441887b70f81339618484508f6f15e4923925510621eac91f839500f601fc3db838f019a087401783908f6f076c3b98d588f63147c2bb461b8a9e186a3d5d24724aa438c3db80eb0c22143c9248ce524a61ec426a87aa8e2701f4040807f0dda1c4c86b857710b616cc25f47b7a49233943e0923f072a0284028914b0c2201f404085790f6e435c3d5871b0dea12fc864841308a21e92672d23f0c2218340518001015602a4040807b00fe16042be9043045e08a44458ef51d523bc486b81cf0e360994367868f0d260e7c31a86d700ee0fbc67284f706fa3bca871d24724aa48fc1ca90e301760e3a871d23f072a20c4433d25701411dce3b981cf0f6d20c6924923f010201ec2c0857d1116435c38d86cf07420e7c19083e31062438c43c925309aa219a92bc01d0721438e30890e2a4ab491c2689253a49201f404092530f8215e43db90d70e361bd425e87aaa4a701f404085810afa222c86b871b0dea12f44335249913215f43de524780fa02042c4924909a2491c25e8862a4a30f9c27f52478b1248fc308808100f61bcc36690db073e21d41f192470a25493e16782f8a49b02044248f3f10c549262c4924910ea162491f90db0d921bb4925c07d010243cc43152498c221434923c589095a20bc25984a7113e2124316d23b0c5a3d1a922c4ad0a25490e39d85fea48306d40fb523fa47e16042bf87a0a47f48fc40685830f6d48fe91f85831026435c28c87170e0248e43c0523f8f7a435c28c87170e0248e43b9523d85060ad291dc11922c148e60e78538a46f184422585c50c1548d6251844aa467) (ReplayFast.packedGroup 6 0x10545af43ad839e250a049c4cd012505d60ba823881470eb438091f5075a15ec1c783d50c221c042be8391003a15e401680a307021ec4467850b091620b4512812702fe05947d08883864227f2416cb89252e2ec23d8c3ad0c2215f42bd8701071e0f54285848b0f6214647dc856725aa0c8495f92c68f630eb42be857914761c4e94b8a208e0315c41d6857d07021c041c083ad0afa15e42bd838f072200bc066821d0196183438987b1220a4b2c2ec882d082e442c28c89fb13b20c84140862508661b6421d482d943e12642ec89f913ae0c84140860108661ce436d92168f6300bc10e8317062a3dfc3d887ed97460bc416985c70e3707dc2ae4713a41e28ea1d6c5710759137e08c8438875b0eb426f85270e26149c94b8fb912791c4e7dc892089bf0eb426f83810e03289451792471489137e1d684df0e3609cc38044df871e0f5486e84de8e030e041d6928501362b2441692aa89bf0e045648ad3248e2ba21d6c5710e020eb42e984df24023d441c844df8ba6149c30984c7098a0e3c1c880cd01964ae4016831706124374958821f0a910eb63808527075a137a293c3d525c1137e9548f7f07020e3c1c880cd01964ae4017802d05fa0c5c10e84df1f72234a26fc52709be44148078fb902de0b642e3855d2591137e26f848b0a16131c95845279f72231a1d6c701075a0e041c78391019a032c1ea802d05fa43742938acd082e2b7c55188f7231a131c87c45279106137c245850b098e4ac4107923289bf105c2ec8fb3219a1ce439b86f10db61c4c25c90c90872137c08d8115051e059c39786610a4e14643f6862291074b04245850b098e23aa1d6c4c508064a541d647b19f3e0e049728ac30bb228b4441851f082e1bbc38a872f21924b6c3d852e5a48e4a662c98a229f3f164c57247018ada0e043808f9f253228ec965ca29082e4b7428c86f30dea1c64865820f220a278c14085e50b714a661c085d9241e4a6488592caa5c70a048e752cb8a324b0e835894ca533164c2b38a22a47f0c84438520f9442491c515510b882e14642ec926109aa1bc437986f50e0e1c643a9827f2196442c7dd518d864244d696586df086d3e7e380838113d227ac92389f48e031c0413992b90e360e3a56bd18d042e48fa38dc3ad0e364632380c7011f3e2b5c1c083ad0e36026c11c81c915be2b3490792609f3f3e7c2ec83ad0e36026c11c81c9226a17648cd8b7e9f3f17641c083ad0e36026c11c9299039244d4562470187023e7c56b8adf159a4984378870115464b0c9114f9f8bb23e7c8cd8ac29f3f176424c8f9f25832b1428c92c11535483e3788701225e0c6c90752e188060e3a96dc20f25b54b7e6d1854f1b594b76514926114654b6e0b2827f05b14ac60b792b105ad3bce0768ef2a5b3050424452bb841e432a8cad2bb0e1510ce19085190522465491184331fa54b5e141910505c617c415f8f8d05694b562bd857d11814b4e2f882bf056947d630891f4a5a3145c2ed8f58a59f0a042f48624a59b17d415c52cb8e124662964c593119946ae18a91aaa58f164c52051f5881247d2962c48f09322d82900c02f003a0c5c1849200a587073c4bd40eb81d6027a960c321257f14dc95ecf571f654aee370843ca5730f542d551958c021ce438286db232a10da95bc567125d4ad61ea838ca567073c4cc52af839e22aa5d1c28322210eb62b6871b24324abc1d68237047209b49168ba32562032c0cd83931f0e4922958c16f21252e8e16982d705122e8c0ef52afa55e100c28752af8e364864473871b20fa48641c088ed11ee491c475521984e608d411b9219075a410c1c985c1005a0b64956c2d3033605ba954c4c50a1d4a9e2b18768874b13241d283d5089610941c952a58be6157294fc0891e82112c2268309023a00c2946c4dd09714a0e1c983d5077933960448031024233928d4c0cb05e145c65648f3f15793fb601683929eab135c5ab4ba3803200740b780cb07252a9e26b8846905b4a64569471b9eaa20b49468aa7042e026c875820f07023fb45d1871b0ac649aa38dc09b099a45c42c4820f168e2cfc865871b0dea4a7a8b8c58916692e8e04d90eb1fda0e048d491710b12026c94c85930ac62e8a8b8c58901360e045c285d9093245c430051a981360e0494191a92196162494c8b9ca50716245c5928317094a36553928d099a41f494dc58916a94a36553821701361334875820f070241f47f6929b21ca16249468ba8a537133483e8381253646a42bb8519253b16245d9529b899a41f4872c589172d2cce1408292954f2a9c10b809b099a43ac1c08fed21ca2ccc59e85d9093e4a942fe50e5813643ac7f6929701362e4c5c185d9093217fc39c90e50d2e1b6c2db81190526485c0e4831b04761edc12f83e3225143ae011929c954f133455390eb20fa2d4a875c217082e026c266838120fa22747f692a8a1ab10a40184aa7899a41f45ca482d9eaa085c1078381253620b491f8aa721aa4a5c8758aaaa54b1ce4377929ea1d7026c266820f0a3215dc38b871b0e021bd494f8aa9080643ac3db529fa1e605940be52978bb2466e08c8fbea1ab48fc266907d15660e048d490cb099a41f41c090d5252e2e7a86ac417254d2a9e10b923f25364a7c55385d9099a083c1c090d508061edc285831b0916466a86ac20f07022b0c56284990a32)) (q (ReplayFast.packedGroup 6 0x4d40ed8953039e3832051c51925ae3e4c7fc80a313ee073c146894909aa178c20e872f12823b1e3738f9093ef135489889f70706076c763513189aa076c7068ec7070604d44e84ff98ba2161485491309f2744340a2802b0516101a553d29909d24b6c7fc8aa709aa17447ad92d71f2628644ef8495026a3e7472784b114193fe694c84e925b6217c26a8785099a43742e88f5b25ae3e4c7fc84cd21ba135496b81db0b12383450d813513c144c626a92d70b12286c4f08f9d141d3e4e8868145028e455c7c9802b051603240659130a53328942b49298a623132c9424b5d89aa135c5ae507389aa41ca7fcc1cf1ff14b6e2b489f10ae2164c2c48ae2a0934b6c2034f4b9e9611821f8c3f120914c3e017842ca34b10ec8d29198a577217c4f64fa187060c8480a8fa10dbe059438c92bb05b1461e16091868dd3107426986e9202d4c363768702a6170c441ae530986424054983d1a50a79436686c86f2a60b05ec0be930380a2049a868c5dd21a10e7e27d839ea60304240a246f98df213fa97fc0cb08214bf67a58f3e863310a41aa8318a5f70f741c752f98852173a97bc01b0056049a97ac6f10dba4052979c41d09a63e42978c2a305a52a9e5538784a1eb0b6487a82d4a5b7006c01592da90bf15bc42f52ef87ba0e328b1c16502f5288e08c916290bf217c522856d2521217e42f8a2314491a1e0d7861f0d0e0842976c1b7226d217e94b885f141a16242b68a0ea5d703dc0b352e984a60be20b3c1670cc2188a973c38324c14b9620b8f4ea21f174c294910ea48f0e0c9235159882e4562970c28905a54b6e093817aa4fb02f493e52d9a52a0b4a96ac021038e086c06752cb89ae3e72964c14305654b1e16982f92583094c074827aa57f0b5416b808725294ae624a8a1ca557021404382d6a55305b4203529f817613aa94ac289051600c2941c0cd017609ea1ddd28307754a462c48a46a46b108c26592349fc715a47f1528d8b12289a51fc4232469217e42f928d0b2616242b18a3ea51b290c943c56322e1468e17182832345490e209844a8e4f490c393528588461294225485f899615e442f527d8192068c7cd4a238b26158c511525d8b1228c225fc165097d48ce20e928ca457174c2bf8f5a8dd31bc43748f90a41f0c241c851718b1628f2672c42319c93d2e37486f08a4f18043a086ff09aa13fa051c0a30a4e3d2a875cfb30e6e3d2430b8f5d85b6452a7a5d20f071e0f5407d80a31e9615f48668f5d22e243ac83e5171871e0f548668ae89ebb483c1c783d51e96433407d8f5d15a543ae26588f29ebb03ec1c783d5219a2b241c783d5219a0e4418a801d005a00bc06590eb1efe03ec05183810bb223cc265929f0916180439c873b0dde1d448b885c705064b627a5c0fb1e9615c45224f4ba41e03ec9158a2f072200bc1c780cd043a44142fd914b05b628944ef84d51e963d72915c0fb13e143762bd907c9eab13547aa40fb8ae203ea7cfc1cf1299339625292908a4f130c293850e81f703ec907838f07aa339486685671f3d339607d8567258d2e8e2fa85310b9d255e0e789568e37137426a8b688b333e34169455f880e171c2ae871b1f1a097416b440785b20b5412d821c81f743ac051855f24020e3c1c883d5005e00b400e831501f6130c7dc8ce481f748041c8802f071e03341ea90cd043a44141848317062a0bf400e840721d63dfc2ea83811746132c94f84510c26122c0888001219a437428c90cd0bb2164c300906b0e721cdc39d86970e2a1a7c865859924560a043978293039a074410886870cea3fd414e806301f6187a915c9dd13ae276438d85c70ea143762ec86010e76288451587510b26171c38d8a34974748041c783d5219a0e4401780cd043a0c5c01680cb1efe05bc94482d90b8e1c6c1ea90cd259125460e789508abf483c1c783d50146157c3f6c4c30a1d157e9078391062e0c5400e802f071e032c06690eb1efe028c1c0855f24ba132c94f848b174617642c990ed005e175438a90cb041e1fb43778ac71e7e128c55d455fa41e0e4405185d50abe132c8ee90dd13d9157e477855f2433164c4784ba38a3217645d1520f814648062bd90aca3eb0a0c778518d89ba2d828bdcf570bf9442e8358940a1f317cc2e74ba3a0d625c256bc5d920d622aa3a8c4d50de21d4487983a7a4fa3eea051c0a3074e283405183a717462b5c55750dd8af248025d1c0a3074e283405183a7071e0f542be90dd155d0e9e2b883a69417174414185f10b9d0e9e2b683a6880f15e41c7839107aa437490043a79746028c87c8ad7142215ec56b80a321d63dfc044910b07aa101c1d383930c2600bc18b85c10b7644c417282d31f1a282a898c0cf043a0b9c169510b8af62b5c05185ab04de442c4e985df0bfe1ce43828a092502251a885cf7f220a4a2410e8f8d005600bc0e28393019605bc7ad85bb141715745054ad78af62b5c915921895af09cc2bd8ad6a1f32e8c0518f7f071e0e4406683d5005e0c5c866821d21f2433450850f987aa441486689d30bbe0f548669105019a0e0487c871b0b8e17cc16c8165250e1bbc50284bf083a280a87cd0cd1417164c50550cd8afa43725d1c0a31746157c2c98aac9747028c5d18ab30bb21464835896c9f133e247d94f51a26246625d1c0a3155520b68bd870a8f63131c0b782d88e03) (ReplayFast.packedGroup 6 0x42da450c1351c611ece20189e5252e27a22dcc25705e1157e20e8f8e8807028c201827f0b820a0c2af85b91ff2284452284c71452280420b85190f6622748be47b3898e0c8445045b98806157c2e080a3098e278c05184c70b72129c8bf43b1898e184c1d88fb88b730a0c2e0827f0146131c3098a11148a028c2638519113a439420286250b721b6437a84390222481c0bd83b102ca45747dc455f8f66157a201c9cf0abe100c5224a01894e417a201c9cf0abe100c5148fa11401278e2c286128807100c4e7855f0146131c5a98af7166e0e0c36e84a708120fdc2c2838f1902184a4e7c40301460ff405186dd898e414221bc4c70a25100e201855f13c61b745bd8b1d172a105419084dd086e1b6437684bb02ca273a36ec9cf02ca1b747d08a288dbb2c2c580840509ba12ec37886dd247522865858b0114ca137445049e3880628442afc55f0145273e05184c72091100e05184c70f66250c201857b0a1e273c27983dd13a30ecc0518403098e0dcc28949cf82d649f24a1d2911489228620a85eb026a3d2c23081650dce05ec36d9188913b178c2f28a7690bf1b0c36947bb883a3d2a3d9c0a30f5f131c3d6c4b322fd1ea605d84f28e0f3f4c87f455f898e28dc83e4405882e107459643f3880a0fcc0674327899611320b3c49716c1028e0b380a310be28aa051ca47093e217c193855f0506291c0b380a28abf157c19387a905c644143838ef1038a4ba410e47a9948e127c42f8167148e0c9c051ca21014643aa383c85f148e059c3838493142d1c1e5108a170bba134c20e93188abf291c0b3885f0866288426a85d9219e2822219c49914110d6e2498b24864f4aec0b3c167145e059c961828b0512173419384cb06b6122c226844b023e1ebc3d989d086b710cc19384cb0a32059c96182830b9a27ac3d789d9143e1ecc86e841d142a16245188593145a128c1ad844c8867028c0b38a32864f0c9c8518167263d0c9e21990a282cf4b0c14582890b9a028c2af816709960c9c245844d0896047c24f88a1113a2742193d2c30abe0c9c14180a30bb227c498d8a24864f157c0518a4482cf157c8518167093228320b3d2c30506428c2af85d9144a1ef43dd8a0d13be105c26a90dd0c02146c28e87390e6e1b6c3778f49202a10e48ac8fbb064e04540c781668abf4b0c141828b05121734051855f0e0e250c4e7849f0bb218047ae84cb0f521eb44f149cf8abe14644e784990bb2473e8358946939f157c219d2c30506170413f89cf0a32176483590dd0b12251c20b84329e7f275c8cd89d28867281451384331ff227e24f1c4a313c5287607b8662939f14642ec910a9287157c9618283139e14642ef906b1285278e226844b023e274619680308e0f157c961828304fe278c986849f0a3217642c4906b143a27844ea9201083a274438383830de23cfa50ed0dd083a25224f1d2c30abe146414192db0bb241ac4a0894925ba251a3e1c417239d157e96b89e32146132c96180a30f861f1c9488593148249741adc4cb0b82184c141828b0512172c08f803106b6157c16685a705f1278e28c92c3050609fc05189e3143a28a4763c5eb09a610743978ec6a5874c4c51793210a324b0a990d313014628ca8fbc5f30b9e14be29791f6a5874c4c2ec92c2a63f1274503531d89ba0e9a921c31b24854c4e523849f2626291c98e84d50bb218041d385b320d6254a98ed313148e14642ec858920d617644aa919b0c02251c39d92010ea20e0c4a2531b8c023d7626a8f5ca6330e9c3005317882e0e9e39c87370dde3d241d384baa1d713542ec90ea9ebb1cdc7a48f5d1f75433e3a582db05aa0594867474b8bb21d2a98ac16521a14c4e523849f144a291c28c89fd257b4af429c44338c021ce436d8321086610f2986ca250bb21464835894a942728144eb8a1325bb105486e52db892612645014a47814629142c985891482159c52350d18926434292ec4a3101d428e92e80a31466028c85192d7148a146496d85c10506278c514841725c61bc496e85890706291c7fc8a00a5b7028c514841709aa4b6c0b2915926131bc436e8a22a5c70a042f28706a5b74a2416a89e305b60a042f291511f594b5e05189f4a55315ec1de525d8146217c51d5157a0260faa899c519082e4372355c6ab0c7544be91f8738a19f433c89950dd8bbe4b8a851c0a314213d5e2fe8f5722d13fe62bd8f5a9e9717ac7a54ff3a61a44ba7a5c1351e953f8e10785769e973d2c25d49f79fe61c0a051c85f014628ac0518a2f13ee14640518ff925ae3f8c50f89d9140e179414084170c4a1c0c8ab45998506166491e49f781463fe486e8a1f142a4b5c28c84dd083a27ec4ec838313ee428a86ec0a3099a437492e50098bc6107426e90090c2d4a661c19232a2af48e44a6513180564aa281fc089207d3fe605189ea9fc7174442f84cb0c26422451bc5710b0927f60e7894a93ef0a042f587068147217c0518a370b1215c451c40a390be4b6c051857125ae17442c28613099627dc7f18a0d13fa254c0e7849b261127de4eb894b13ee2812051c4cd21ba4b6c05192d721123f8c506895313be27de140811913ed3e4e2c48a0e954f129440749f78936465a051d2db10be028c2748f5525ae3e4c50b89db092a04d472786091c65028e96d885f09d24a6455380a309aa4b5c7c98a1913be)))) (q (q (q (ReplayFast.packedGroup 6 0x9be3c387fd0f0a17bc26b87e480e7017c00f80150bf601cc268826f0fca17dc89284a3058a0d260938cce84df017c039878709a61f9a039c5fb00be030c036801f0e960b6c7dd807300be17ec036801f002a0b147168ccf024e1f942f987f3094604be2a78ee080e7017c06185fb018e01ac034845509e201cc16281299c66474c67c407388aa030c02f85fb00da007c3a582db14ed017e41380c70252030c27883490f0e01cc2fd85d700be04bc3ab86010e961d0412886ff0a0213fc0d281a7078e02c432786a50d7e40f42fc854b06a20b1c8e6412f8bf6175c7a3874b0e6e094437286630bea117c137812e88bf01ac22f87d28cc71d2c12885fb0bae17e414a812f10ba164c430412f9e8e1cdc372841d21a211840978662904f01cc24f87868eb301b40358eef052e393a22fc2c723090d260948132868f105422f41e780d60a5c71941e589ae1e12099c1330f0d01ce094878700e61e14099c4d709aa20e2039c129018e030c036806b10a60d1c0398e1109e221b2039c3470f2e04a40358069002a00840398caf104e080c3f18e0503d2077c2b1889280e7214c3ac8787018e030c037806900be04d409781330fc617d444984f1103a07940f38cf900e63c5a1a3c7970252214c3ac8787018e030c037806900be00540108833068e159c2b68893111a077c0e7834903ca079c278881d025e04cc762807319b50d2606380c300de01b474e845d09e23a8a1a3c8a310b21f8c2fa858b112501ce1a3834900ea01ca42cc295058d20ce16388278f0e031c061806f00da01ac2fa889309e2207470d854f1c89207626b8852825304a4236c0c70186128c2364129818e030c094846d89de4492094c5f30bee17bc2eb846d0252224c2a6c7e305021e1c419806f00da007c00a812710d2046426a8a23082e37146f2854d0db1201626a93168253175c24587870c0217bc2f985f7104e162c0948f5d0bae122c30087390db616ec40e88650232485c2b68ff910b20c844024129803e005409482c7199d209e413919b10b921ce25191ee90db01bc0368edb08ba3b8a3c3c86d0f0d21be255912490db21cc436857110f521b6439856d10da47b4437920b8a2e176c83551ed8ace21ca414cfb310521ce243bc58123da1522439c8770b1221ca594c09b16511eb626287ac8f7315fc3dc403d81aa00f285cc06324150ede0c490b8876b0edc30883b4a5af01347d852d5948e028a964c27104d6033a963c7050a794b0e256850ca57f3fec1a64e95872e3a527d6c4d51f594aee88282e32573087c17c5291810a020c0bc528d81ce02828fdc0bf23f549f60ab814b19592e1e20b843a96bf06040be80ff223d1c6e38d8b5f170d49a6018816d257d47662fb92f8a39f4bd49304aed893e2bb28c4d2b91465366e6cd8cc123b23272759c6151d6545de042808705b1433e04490cea2bb068c16a513387b213c213cc0b3017e09e2896c0cd225944c60cc8142a25b02ec13c510b85c60b1a875c6ed21e5433e18480309b3f0e4429583090a91328e8598d9f194605446c750c384e608ea859ccc9196a055c6fe4cc98296053466450a3858e333284dc5750429423615c82b5033e050a3d4c0b70f5128761248a1c9a13342489250519e1a18547904701880a1c0459b4eab8bea3e4c2e74a2f945e33447558e9aa0930ae47f9c1090b9d3eee2fb8a769f270a147c94fa18542173a675c4690b9d28be5178cea9f270a1c0184b5f89ae2d7a597d269165d3e3e7708ebb040633da7b6ca550b26294a517c20704023372501ca2f14053d2e2658f41006204742264f3f813645da597cb2309ba2cba675ced11d5633aa788c059024d3206263907c96c3040408185ce913b176444e4b29899a42ca580c2cb05692bde07f817c954b18247884a7785964b222a6c54d0c492996172908c948f131c3094a0394062aca517c49d145d28de00a802300d201bc1a1837e946341ac4cd49e9893a27a2517c49715490e261c48f6c94272d542488b7c940712445604389a1860e247b94883838a122c4414a01893a125c50149e9892e2ca24f1c4c71401274626389e28f67121484d847e838b1ecc05189d1038903ee97d80fa93a3131c82f41c5838a175405184c713c61ecc441c0a30f870ff421b47b3838a12b4051455f841e157a363cff31e9d157e1c08576880702e405b82f08763131c286431f87f6103c89641c5876216840e280a3080617645068a2508123ee4268855f04fe105c2fe87390e6e1bbc438872f1e9212e4190831f0a2e3eec12886c68abf17648678a24876307140518403098e28342ec85fd0e721b6c377855f0b82184c2c28a25082e10e408883b08abf17642fe8739141a28942af888310e1157e20b85d9014628bc2fe43b1898e05ec0c0816522ba0ec2137c4dd0abd071628c80a30806131c0e2827f050609bc3d985d90f8627423d9c2830a32274c2ef91ce84df071413f851908063e4c94685d90f85071628c80a30f66100c26389e9038a176413789d12266442a4e8c5191402284a137c5d90a32473a0e2d1310146459c263910525120b8c7c6816b05f209bc13b821d03b6006c0e292d5024e0fec0c08fb901420f742bd89d093d31ecc28c840313d23e4c94685d9082e437479f4a2f874e1344516c3fd1f7127a689880a3220a0b8c17c8253043a4b1c4e7c01b024e) (ReplayFast.packedGroup 6 0x153c03f824f00ca0d3435e8ffb1fa21cc414a934d26963ffa9a6c0db1a314d2e3b993479a2e4ca60c28d188e3f0db469483771a4e01fc12780650a9e0f4417f8d191a461c7c692837b069a4ca4696503b8a9e0d3a23cc4fd09ee3992238c49d093e2ce2233c47108ce173a23bc47708f23f02660ce85198205546fb4d8382aa056c0ae8d82906320a44184e2b8232230a1d9c4cd076533c67158cf09d5b44ac6ef4ea79d4e379c1cd8d2c9d4f0e741cb8d2a9d4b3ab475282431d4d3ab611f82491d5930ee06f903b107109d661d8273267a0df413a8273268e1754508934aa0d3174c834534b8ba20b2c97c890d18c94d1e61d8273267948761e1921c9877174413982cb187609d42ea8273182e4c0c0ab92f8a5b70a445fa4c3ba68e037c2be92db0072174413982cb2686023431f863500ee080c61d93498ace4cfa9a3c5d104e60b2c2d48c62a68b016c1a153438ba20b2c5f1430980aa174c2ea8308a6830e5c41c857526771b4c3618386a3a70a5439843098612474a951c5d125454b6e139933b25b520e61cb8838a67709d413985d1254617540ab911f25f109d62e88273059609d499d80fd180a054460b533b84ea09cc2e8933aa5f317441658bf484eb006413a827326814a362e985d125f24a342478b9f039e26f297cc5d30ba21754246849325f14d067b4933ca027404c1f6533fa29e453411c533d8ba20b2c5e7533b8596305c0ab8bf4a673003c1a5533785b2066c16951758232241a1d4c3a910d920fe2be9174904302fc0598083010e09f411b481b9036123c24c883e9037206c2498820a66b0f9c2815333882a123c21c5331895a417a997c339147d43de26184ad21ed423e0418087211d4cb62e691769eb7160c7ad532b806a1d12848c0b3002e3da2042c087010a4242994c6bf1e8d416e396905b02d1471e8e38292911f12c444753278afa41f28bdd17b2331493e9278236a37b16041a091bca64b08e4991c0e9013d4c862e987c8a5d3174c974531f8642466298dc5c122ed4c6606f80dd18b14c4e61885a918494be65a481cf13394bd67cf8a2aa5d308ac0ed52dd8ba617544a381cf14112436245860f0ba2053c0ac815b121a127424f8c1717fa2f1416582c7054a0be48328c1120c24a362e985d51672073c4c9490d82b60564088890d0c1e4a340c052db8ba20b2c60b490d82322432946d067178949f61f383a2a42f4b2417c51efa2c612ea8f6c29125a13f4e7e98536a3cf06b48edc24103d9474e1d58342a39b127c59d490d8ba2175448651a3823224328c2c5f50579460e1ac92a4a15317548544f2b862a0e4a552caa51e55457643890eca2a3086416c433f89920cfc2255131833a4572892c06100c6019c658507b89f606a215dc243057540f60da90c0a07317742698f8a9f77131c0b748278996209a024c049251927de20b8519064214dc1c189f69f3701642254f7d883a45925bbc4cb08a12d3e5bb8491169d186e1e8861a9ebb034c03b4f478312038c3274f178992114a393c7270b493c360e789da9d47460c0674e9da3b605740a88e3099df33bc0ae81511c4d33be6778cac83cf3a740ae81e699df054c6774e9d99b2054c65442a983fa07e41548fc09c8b00ac0904e2d9eea430270dc4c3215537fe36b83ea9bcb15542e74da1849a1b026c8c30307920d326c4d053220a0b1a67dc1a1028d09be137927d19351a160d7868486e30dc428946b38d66190a66dc1a11ec1332e46e88b303d224a265bc1bd04b207da657c75903fa0424064814094ef04148984a3380963df2508c04b024d228e1ed830f06b9224e863834d111b002c00881e090f71a4c8a6854890db0c24977486987a60f1c27f486580c6019414e48618afa08d242ec0fd0289214e0cf8146909f1b6c91d484784be169241cc3c107d920ce8a886169063284424d8a329053127c98f48279e82112a40ec42b09091ff624788288fcf090467d47e58e0a1b6c29e829108751f4e16a85c105ae021c7ad85831f351f460b8816e8f4f018481c47599f8207ea3abcd5b06ba4c2c01782a903f51a961e790848cc70f0c22d90848bf3021c12c80ce8baf0f24181834a8a9b0414418445f832a41ea137c15702a236220f3c1511c15079677082971e1904ce06e807680e7017c03981e50266079c2fd80c300da007c16591a3058d079e245878723c61cdc7a480c7018613c40f3848b0f0e031c06184f123c61cdc7a485dd00de01b403584d7200e3c5c77182db0a9e0acc3ee855d0a5214543ef87db0ace1624835896883cf01b426b81e7200d04ce0f2807309161f943c38fb30e821bfc3d3813309fe0f8c866884f0b12211a0f2c26f08be031c06184f10f0e079440e806b199615346d081511b2115360a681571bfd07960f2878688bf01cc3c3801f002a049c22f84b11039117e06380c309e2017c3c2845f10b21f8c061806d003e468c3fe445f80d6117c8c287e288bf01b40358283057109be42981330f0901ce06380c309e2017c3c381330f0a01cc429845f04dd079e0f38ee288bf117c3e8849f0eb1117e036806b04de0b6c14182bc84df127c3a540738266031c06184f1196e1e1c035849523ce393a02fc05f00e617ec13740738f0e01cc24f8073018e030c2a684ef08bd153624a878680e7017c039826e88bf175c42985f70be6449444984a30a99)) (q (ReplayFast.packedGroup 6 0x9400f818323fe033c9da8d25242234749df8d2906da321c1028d231a420a941798402a77f009400f818323fe033c9088d1d020a345c903802d0a9e4d6c690937301e2321c68c8d2d030a189c9dc51ff820a041c9c391ff05b14ef61ee8d2aa70f4e1c9a68c86a70f4d8c9ab51ffa76a34948ff8d23054a4d2a8ffc3bf2422347403281051a2e01f49038bdb1ffe3fec9c383db1a52153c9de82ff1a4e00b4015821d0722160c8ff53bd877e0d329c3c1051a2e01f490383bf2422347403280b10cc23ffc7fd80f51a5605a469883df1a52153c9c353bb87924ee61c98d2aa76f041c08283d307a20f346988d291a563e1445153b5820a0b6c9d9c10705a94e8e1e89393879a34a47bf8d2aa4231cf49085389805607e2908c02b03ed481e903823d005607dc90382512745481e1278d1ca1c70a9411e82451a420bcc90844f7832e4d2c1528d2488ef060c0a1446780c213dc1e293630d821b4439a920726d507060a18d14837f438c5ed84771a6206fc0e084671a5e13dc0de8d1f06c2349c7bf933b878e0f8c6958ea726d615d4180933aa1c700bc1ae88a3077e0f7c6958d3121c634740de8d1f0aea0da41b683611a5e321c693912b09ee0c0499d8734a1c70f7c69883bf21c54dfe0c58486a1c70da41b683611a5e321c693912b09ee0c0401d873521c61b4c10186c31a360e1c0db85751a3d03e6127845d0a9e03e2324c3c70c914afe69281931a2a4d2c15082d2a29b0f442a7834c9e57081409942ad9a4e34a417f83c300ce02249b1818307ba3464156806901da4dcc817905304ae347468f8d250a9e062495f936e855b02241ee8d191a52349c1f1818317b6321c1bf818f0a96153c68e914d04aa40bc02e923103f200ac9bf8f2b055a34520c7c2ff0786019c1a681510d7e348c68a846f031e33ec53b8d1d054a345c1278d2500fa3d1a9b5d36307c634ac75383c107d54ce60c191d385e60bc2276cd2709da34aa7bbd37926c60f44033824b00fe02c4360864f1eee18c435f936b23a6153c68e914d2462346c14a803900ee4e2468a845d2672117a8e9c07f04960f449b5806726c619347e8864f0d7e060c310939306a2345422a93891a3a474c0a3536b80ce4d8c32786bf0306152c310939306a2345422a8143028e0a1c084936b221e48b468d509b8496426a9d8c54b0a9e347412a923104fa09ec99f85810ae60afc69153af9fa21a2a9cdc1531a5d4d8e0718d188307060c694936306da321a9ccc3611a4d060e9cc93a91a5a0f0c9cb8d150332345c03e8183273634740328d1901c6067c692824d1ffe3fec0d08d3106fa34bc22b8ea8a75b3fec1a853a9a7520dec64353ab86ce34a29d4c37927294e9e0a88d14a74b038468c53a3a6ba34929d0c55b03f14e7e1e287a6a73b0f3c9c9539ba72e345405b80c926c6321c7b4801b0e7a07da9cbd397190e054468c5399a6c6321a9cbcd1926a3054c9a85363a6c64e56697938b82ba34629b1cd1901922f6c0a88d151a464d8c68e82a703fa4e2c0fb855908d23f029b1d39502a234541b48d2901b6060c030819f1a4a09440cc8d1700fa3ffc7fd939706e64d8c1a653978a9e0da4694539587a64e5469881a1224d4e561e883c71a520d94696539388ba0d429c8c6151a614e3e10f827aa71b0a540fb4149833e0522889c3dd1a61063e1e18255271a063c01980390076346c69381b522254e3631886b5069a152c8a781f903fa0abc970418f81be0f0c0338255224229dc68b807d2712152c1a68ffb27160abc6928251031e3ffa9c5c1f7005605129c4c255229a07f49b58d1aa70f0c0c1a653858a96096468f806326de3fec2ad83511a514e0e06680c90c2a47562798d30801b064c0318297000e3ffc3288675001a07c2003c007001247529a9c25d26a634729c0c23d04aa095c68e8d2503620a5c07cc1f10ca603e2820c5a320813fce0838ff29fab3f5403b537f9a3203b40a88c86a6fb05449bdc1411a294de60c58d18a6ef11ec6984487878a121a9bac3671a594dce03480ed019d4dc60c482430d814dbe03f82491ffd4dae10193619a460a9c68e521d8326348c1538d148cc7038c03383c10102198c690824526d61b547ff818b030e06146988d151a2e04142d1921d205a34ba331d3611a620ddc8958d2701da038c1e0837d1ed234bc00c90870daa3fec2eb866308aa34549b6c1a102854d861bb912b01c60f0427d83eb0daa3fec9b085d6a6d73fec2eb845526d6061c0c28d1514ee345a9b5c24500ce02041e080e30d821b441be80e3078234bc843837722554da6690820701ca09142d1826489b313641f7536785e6348a9b2c1491a294d8e17f8d26a6c3115c9a8c37d1a5d448606f80768e7b0a9c69144d987a21c84822835126a234ac26c873d1a61167e12582152242167a9afc3dd1e554d761518d22a3c301fc8f0535b840a321c9acd35326af0dec69653538a9e0f4407285a326a6321c1be8d2f1a32487436a8ffb069a0d4417e830326a2115c6958d3107ba15341c653558a9e0f447fd8675069a00448dc535381ca093c102861aa40f0e541c5454d830e061468a8d17240e1532433cbdb0c251cf60c185a301ca0f0c9a9834d1ff61b5439e83ef072a13d49778867005a345c0c7818d1a4a34541578140a6a70bf47b95351848a168c00580e50786019c7f3534f87a2) (ReplayFast.packedGroup 6 0x34520c2d357042a34645ed81a9031606240c28d311a4a345c23d847d1a52198c69583dd0a9a0e3416691ac842b001c23b41a9880606a41bb8d2683530f0c68c9363000e0bfc10a902d1a6213ec0d4421585fe34641e193631a5e13f40d4cd19000e060c0a1845506961aec33281a883e30f0c7fb41bf837e4e820c6c13706d20f7c690818d06ba07be23d912683234d8c12e82591a4a347c0c9807f0c9106369b182fd060e0c3c6938d2b0782453c68f85a3268104de91881059a3203e669180a5854e4e9a031c007224e3f3c69140038482001c0c186350cea000c8938295028100460a1814108d211d47d0400d831644ea003c02d06d634a400383bf2775001e0828d150032001c6908d1902a23e0c643400786d634a40088d1d0a9e001c698800d031a018c0828d15240e4d6c2ab80f8801b018c0088d1d06d634a40828d15240e02942a7800d1a4a095c12d8d211a3e4d6c9a98ff51a5a19ec35f913f207613b2052c0cd00c6004468e80071a620dac69481051a2a03d40529363274a34b4690855904a604dc68f86550a9e4eba031c0071a620dac69481051a2a060c22a845b1a5e018c9b1818d1a5a03342844063820a34542ab81051a2a04d40088d1d06d634a40828d1500c6481c2a78215000e34c401680811ee634aa008c0110322001c69882551a424e940828d1504ba34940c980cd030641649c24191800e34c400882591a3e01fc90382551a424e940828d1504ba34940c980cd01ea00ac0c1905903dd00460088d17021a00b400c801f004a00ac5ed81f703f21554755418d803e00940c180d126c6033c1ec8d2c800f00ac0038d1d031a09749c680071a3a063412e81051a2a06541b58d2908ba004468b920701ea0644328807f059e347a0c8c02b0322152c0fc418d8c2a3492003c1051a2a001c14b82691a49001e0c68d2106d634a42a781f1020a34540ca845d240e03d40c880070ca109a60c68d2106d634a42a781f103060a548e98d2283e30dac69481051a2a03d412982571a3e349414b826908bd06369d281051a2a06541b58d2908ba481c2a7935b01f105a62a780f9a18e22341a9401182d234740828d15031a0dac69492070a9e0f4400880f91a424e949ac81f1190e0a5c3228d2481f30044066836b1a5205a468e854f020a34540c1825304ae347c69281b127020a5c07c845508b607c46988d2f26c61424696401186d634a40b48d1d0a9e041468a80f5003e00940c1801101a24d8c0678d2d07b20f54698905b1a5500461b58d2907a205a468e854f020a34540c6807d00c6481c326864f1fa21afc0f882ad1a424d6c8dc8011026a0d4a156c1051a2a05a468e81f11a460a5c69282ad267107c61b58d2907a2041468a818d240e01f4031864f0d7e19347e881691a3a153c0f842ad86d634a41e881691a3a153c0828d15031a01f40319207052a064410ac64d0c9e3f4435f81f1a10607c20c8c36b1a52041468a80f5003e00940c180d126c6033c69683d907aa34c47bc8d2a82d300ac0b48191274a43bc690419182d20ab4015839304ba09546928d21032208521c9c16927110ab61b583d11a5105a6015816904ba4d740fb4169a70e152c692816906d634a41e881051a2a063403e8063240e03d400f80250306193c32886bf08aa117422d8d311a5e4e0c1c98d2120c60df46968c87208a34ac1b982ac8727152c692816906d634a41e88215820a345403e8063076e34620b4c36b1a520f440828d15031a01f4031920701ea00b40158183052a085469093a503ee191c32780cd0cba1afc1c98d2b060605a41a990591a610f5e1eb8d2c8c8b095c12d8d211a3e4e9410291e08ab3041468a801f004a060c84580f11a4a40bc14b8d1c80070814795800303d5155e0c38d1886d7041468a836b190e0da4893436b86d64e6c68c42698ca61a2a10ac25500564e320f7c65103230a540fd4105912606440828d1700fa0424083920717b607bc690825304aa347c68e821504d21c7c64385590aae34a22accd1d00ca0f449a6864684d30854339819103de348412a8d1d00ca041468b82531a3e06c4449807d240e4edc32382691a5246e438f8075190d09a60c881ef1a42095468e80651126041468b807d240e08549db864726c64dd210ac19103de34841298d1f04aa34740d880cd240e00b480082150aea4ee20f7c1ef1a3a00ac083810917b6348c15381fb0ab237920f7c1ef040a4d6c2018c8683df4e941348d3107a607bc643935908070db469441ef912601940828d1700fa481c7ff8ffb0c9a3f440c184031a52153c8dc81ef00220a541a98455028d100e44981051a2e01f490387a700764e62134d3a300ca4e944498191020a345c03e8109020e481c016864d0d223f442018d250c8a321c68c82690b464d5a322c89300ca041468b807d240e3ffc0c880cd005a19149aa8d288c8b11ec1ae854b0c89100e066825b1a3e06c48dc84031a51224e082934688072f6c23d855706b906460c88d2b23fe3fb20c8c3cd004a007c0c191ff019e03449088d1d00ca041468b807d020e481c07a84031a52224c7c281911a61224e1e68025003e060c8ff80cf01a2484468e81051a2e481c07a93b523a9100e9088d1d0a9e100c012801f030647fc06780d1242234740828d17240e0f249948892a76b019403e8191832202c433081688807))) (q (q (ReplayFast.packedGroup 6 0x8140c78d2d0c6a064469381051a520d7c0014191807644820c7c105275506369c98105830a321c05280ad1a3a090410293a50c3502b605680a5275234b42d183c704b2347c03f825d1a4a08f405f806d274a061464382111a3606d4082818f1a520644698818d06b24e0a0c8c185190e01840038197273e1b0401986d10351063e1e393a5030a321c0c7854b245206c40da806d030a321c0038033007600c4693832f03bd063e2d1818f037d041605280ad047a096468f93a91a5a01fc0c88d29038204120c8c185190e156c22f818d1a6104166938185190e029469193a5015a08f412c8d1f0422346c9d48d2d068a0bfc1bf8191020a48a20c8c185190e0184003818317b6152c2aa872100223fec0c88d14842300e410381af03df01dc3188683042107060c28c87040e346c0da9114836348743d340ad80da02949d28185190e01840c180ad1a5a3fbc6958081038234a40d883c90606081c68d8d23228a407492082a7048a152c6928d1503263ff20e0c0ad26e906c60568d2d00da060c0d88d3107b217e406784771a3d06c61e48081014a4e940c28c87048a4de431087a70a9600e48a28d1a815b02940c28c87030606c469480ad0a9609142d1818f037e081c68d8d23203a49041538d251a2a18540c98d310c4e34ac1ee903e837f4e940c28c872242001439086bd0d2209920c7c5a30786061464393a50c6218e435a86d709b102b6052825f030a321c8a28d1b0072081c89086370d224da2052cd21014a063c69680ad1a3a09540d8c55b037d02b60c78d2d078e34840f781c11a3e091c0c78d2d26c606146438061015a01fc7ff86750d160a541ef80a500de001c0c181b11a560224067825704d3349414b937a8363070468f8247031e34b49b18185190e018405681b104d102b61ef81c11a3e06c46918d21014a01bc0f78183015a4afc12b82f3019e09f404485a11a5615d42cf43df8382347c0d88247030a321c691818f1a5a4d8c69080a500c20efc1ef83db1a6234ac13484f7032a3452134c07f0c9a1a2484d41c1830a321c2338d230406346c0c78d2d26c63484052806f00c2060c829826903820f7c1ed85a105e634c46958d191a4a02041278189090d119e0c78d2d26c63484052806f03de060c691847d20a6119c1df83df07b6346c6988d2b035a02048dd824f1fa214240f0447d9a46063c69693631a42029403781ef030a321c03081831a3e01fc1238ff50cea3f4423e84ed019e0efc1ef864d1a62142627b91af1a2913b668f808908ee34aa23ecd1f00fe4d8c0c28c8700c2095c69292bf0c9111de2ba879088cf063c6968d21014a01bc0c28c870306414c1348d5907b616846938d2b07af00ec61d418f9a420d9c052d3a9014a34a40f78185190e060c69693630786063c69590451ff61b541eb8d1f010e414c8178d1d08ce11dc2d083ed2256093c23e8d590406346a233c06b1a2a061464385570c4e093427643d79a5207bc0c28c871a5a063c69590450d7a3f441eb85091a3a091c34584670c4e0a549a58d148a130f5c10780a5030601b412a91051d450f5e0c78d2b1a5234b4052818307ae347412a906f233d0f5e0f78185190e411435b90010362426a0c7cd291a5a0f0c0c28c8726c602940f78061000e060c044902f1a3a063c1eb84771a3e09f469182571a4a4afc9b78ffb0cea0d443988455052a0a5c9b244778306475c82943d7814a060c044902f1a3a0f5c694446787860614643936300c2083c69182f31a4a4afc14b936f0cea1a2a1ebc3c3030a321c9b18061000e060c127847d0406346c69182f31a3234940c482691a3e4dbc33a8731052a4df2134c253271d063e0528183011240bc68e8d2d1a520614643824f08fa080c68d818f04e641547cb418f9a5a169c5ed8613030a321c127847d0406346c0e08d1f1eee34c40f783a91a4e0bfc9a79127031e34620e0c2532395029669481ef019a119c30880a5038240dc13e8d2d0b4209a49a48d1c84d30efc0c28c87049e11f41018d1b043e347c7bb81b107ad070605281ef08ee34740e082691a5913b69b38d2484d30614643824f08fa080c68d8d23043e0bcc68f92bf1eee189c13441c1830a321c68c80db077e033406380c100c2001c0c1906307aa093c6988d2b031602047ff8ffb227e1cb422a81c088fb061464393630c3511de052861108f611dc68c447b996e3f2c11c4477830a03e464340a583de033413d8185190e16a4696912d000e060c23b8d1d1a463464052937c88ef0614643824f1a460bcc68c8d250312189c69583dd2721119e0668bdb23fa0efc0668185190e01844339213044608b468f8d1b00fe06bc69182f31a32349406d8189049219343448df287af167c6988575277907be1eb8d1d0a9e34a41eb8d1d049e060c037836706d20d846968d2708ce414c0f78d1f1a6201fc22f41ef830601bc8298d1f030a321c697854b08ee07bc45144779a5a4cec27e8d1888cf0f7c1ed8d311a56020422fc3611a4e0da46978185190e4de42334403840606b401c912103a619bc31b43d78a96060c12a919f07ae34a49d885a708064cfc8964403a462453c88243d784aa06fc1eb43b780723f521c9cfc103f1013e0278f6886d74ddc68a41a980620c1c18781a91a4d0d4e0269022855b09147ff4269a22634aa0d4c8391a55061668c818526a2) (ReplayFast.packedGroup 6 0x541a44f0389a244048ef481780d601a40c240a1816a005485b82b1212a02823ebc889102e1f5c3e64eb780da361c6e147d780da01ac09a8e1900da01ac03481350fae32aa6fac36b19de05740a981e7040232aa65fccbf1bea055473e4e0f8406383a751cfdd0c623caa74dc0a102f138e62c090a89a7334e471c4e318b02320251bc56d146d1fe625184ad00e507960f28e30888f111c78847f58a9e3ada3f9c5ed0c151fbe25584b300e51de63bc87f30fde1fe42c387f48ef31fbc06280b5002a00842b1877904fa077c7518e5780da01a451747ef8fde159c3f947ef9d4601bc0368e570fde3adc2a78e9a8fdf15b43f787789caf00540108e569a1334240394ea39d463c0c1654f23840e338278bcd391c6d3c0e2b4858b0fe53bf606380c309e53a8e3fc857105953a7626193309ccf132c2294e598baa2d8422283ca9237246c26e89109a8701ec0408d429caf15b40ef400d89f60032723c3d106a138ee5d78b8b168e4b945894e35895a37ce26184529bcb0bfc6974d5988b611647814d399a72117422c8f229a733c9422d8f269a632ecc2c48bb09a5f019c1e88ffc8b3f17742cf4d2d8b463bf2694c4991335136669c84d91a5234ea695c04d1ed202e47ef91449a530e74723448f891e12644d043ef878e168c1f74d2781fa40340a14d25809a077a691c4451edd09a636d82689a43014c0ef4d1f80ee224c01b80029a3b49bc5d24af995f242fc84043c180fa3fa2006c3c101c6003481a4d1b878e410268cc07f047e3ffa68bc321232a0a5a68ac45708b238d230bc5e30c2d1ee62138120867f0cfc2e487b899ff0f9c2d24cfd89323e9a675c4a30249334e75d8efd04023b82664c11122d5324e0a98c929983020c1194c8f83f2453c12a8232821f04f40874c87884604aa61dc27d0465186e2e5861a95db12745764bdb9752126c5aa4ba38b262aba596c37b0b55220e29a8882838b14d40e24b23895a1f0a35dc4c30d750f7e26283de95f30f0c84248a184424b02447c4c9111d21861398860912700d47ae46a588ae1a92446c57d2185219e03492d690bf0a1c824430f861e499a423d1d10c25084e1e882129073053c66447fd850a2e8a39ac1db03be06dc8b643cb80ae3ec21c2c3cb072e13ec1c2885f0e69142e26184af0a151f4612e81fc89730c8424c915c876713fc25c83e307020eca3a6c4d70e991e462be90a88e7b3d6c05147318a6a15ca2abc57d04e6155c861472d85c6437a390c6091d051c7e0548484838f07d40e346c186fa366a35dc4af08991ace263910305ed1aa694582d48d27105c7d384bb0d1304448b1468386b217cc211847e8cdf211c17d4665892e2282331c3210ff9197632e8bb90b262eea32ec5890b162eda32ac5f30909194e0c581890e95194620484b48c93132422546458a5243e231cc48501fa1eca310c1fd04ba0b4a30dc2b7057209741c945f99cd238440a88cdc8b6b1a741494345868a12121f6c3c307d90ca602083290d66023a2cfc4931ead156624991e28aaf076c0ef857d2055153625681268a1305440a98c8e89ef09642998f950d5113b667f839919f9136669c8e3a890f00d401f804119a50d4e10f835288fb0e2c95a837e88ef0f2c891447580ae014c0bf446b86424692234c10321a9119e07f816e81d70144075445f9d1e0e6c6a9443980a2027a1efc5bb1ec90dae1b583df197e080c73343df840e080465e436b9cb232ec1028e56862f0c5c1c842ad8e0a1a5c2da8538852f0c8429b42698b5e10e2132cf8d23090966016801d0241091e08c890a83d748340f5849d093e2c8a10ac49d239907ae90681eb16d108461fe8f6683d7483424d8b2c838338bc6ea814d19e906fe5ac84d7170106c65ae8b84835317142e682b6831f09cc17a418d8ba217c47da92d3056e0bd43498ceb14ed061674e8cc083070ccc78b41698b0215220a0c41d263904de2c180a2820b160c79f40f98b96170c15a40ad824a366a052c0ff0fa1018e07082ac802312dc57c400981c6427a003c6370d22098a001c003272e3452001c00301a206146438061000e060c10a84551a32004435a800926fa057407c8d231a5e347415284731a4a34a40c4824d244d0026001800901e234b410a83c3078a4ddc6944011801208540c28c8717b6004468e81370be6029469784691f82403c9b080118da234640c28c8700c6080c68d8d230022057469740118006002468c80f11a5a085406880bb000e060c5ed847308d211d423780111a523dd469883c3222a13ec1f58d27072a469c9b540638006002468c80f11a5a085422a8185190e0574697847308de34a469883c30316018c1268d2321c63492004c215001234a42398d2f014b06149c58c86801306146438d210012347410a8455014a34c42379394814b09040c28c87040a0f3c9bc8063800603440b44009800e060c39e81408007000c00485571a29002610a8003020a34a40c28c87001234540ca8d3108d6449a004c0091a4a04146948185190e11cc0314009800604146948193032e0daa001c18f1a5a06340828d2900de02940568d1d048206146438205274a001c0c180031a3e06a4693803b03221e9c318808100123f7469581eb07b60a5488c8268835304141b08d288007063405280ad1a3a09040c28c87274a018403f8fff030a321c05280ad1a3a)) (q (ReplayFast.packedGroup 6 0x1a5c93b82929ae316248274d6f82063c42694cd29137534b606480b704f53426066835c931f34240fc441181720334208448f891e263a684c2550469340667b8dd702ae3a12154c2550551333e7ca8b60998b2b642c98ada964b125c24e8b249987127424b8b26991b0cb428541a983520e4a645d18d16fd322605b80bb09dd099614182e301460992643c0b7253d300614182e304cb4a24882928b04c929961fc840d019d0d6e1ad8b38931f263c249899285db0bb417780ce946f38bc0a88cf4911308d46908236910304f409048739f361132293c5d90a4d21be0d180ce90bf0d2428946a98d520af242cd19b1359211e14182d514ee0af2421c4d5171520b6265925c904f162456d482390be423240bc2eb019d203e6968f1c8573131c2ec82b90a260b6c1f18f2505f1202e0888b768fdb130c3f647f986361fbe2508c868fdb128428647e1858e1aca3efc09b099a05f2359d1670d660ec215cc2b923bd01be266806e8faf4a2c15e47cd8f22028a3bfc4230efd1ed6308823a80ab132c229818100aa441a3d3c1e70f4e398c0aa8df08f4f079c65d47998f3205540a98cc519860e5c66347998f2e05446808d0f072e34323cbce8b1d2a3a423cac79507320e5c6b747959e1e0e746b84015802a32341cb839d19151e3e16382fa8f1b067c244478b846a08e43c3c0e904f91e167ba92588f071dcc0bd4011802239621e5c01107951ace00886b288d30044234452f802214ba3bfc01123ed1de60088fee8eeb004490b477180223aaa3b2c01121d11d86008925e8ebb00446c447558022209a383c01125b116be00892c88aaf004493445458022433a2a0c01114c9142e0088f4a87e700441f9431f80220c7a282c0111f250fc600883f089db004494a44bf8022462a236c01120a50dae0088f96819f0044067434980223d32018c01100610cd60088f4082ff3d9444140c78a2e179c38340c5854a214a061c5b3052d02d62c1907c81570a3439740a1864212e42d685af105a14da039d23f21d901a624e806880df026c594817f070212fa036c583013608e2035c1071f9d01a691f8fc480bf0a8c65b402388ba2be2010c0fd0285007e7f98142802b13b46444011802200542b4878d0ae2162c3ca401580de01b402f80150ef2004400f80ab024e008c8c082bf0952008403580690ad215bc44488810232073c64b8d8502aa36ca037c06d00be0044011877923020afc0f485710b161f82036c05f002a004400f80ab024e008c254806b00d23adc6c390b280bf017c0118015003e01b40908efd076101b6011806d0986017c2298011018e030c1b784f30a1501b602f806d0ef2004415f801f002a049c0378d8700e612442b487d680e7210c008406f802a007c093805f069101b640b805f8fde0042011c0110f0a134443780728043004400a802123c9004600880730022008c00f801508da049a008c01100be1e0c74e87950b121e3a02fc023003e005421781268047333c02f806f0ef201b403582f301420cd401185c1204d0286037805f002216ec3ae8023818a02d426390b70142008c309405f999e017c1b5434980d601a4651406f80de0de419a8d0900221e5c3bc81c18762070417c433580221d720e0c4d124b501be03780110eea1dc43bc80c3003e07042e9858106924a2402f8fbb0c25070603780110eea1de43b881c1219a1e520e0c5a10ae617d41a4406f8a0a004403780690bbe17fc39c86cb0eba07041bf831b0aae174c19a85410a8a15b43bf87950ee2184c11d84c7011649f43c3455780d201bc1bf831b0bbe17fc39c87050f1646643c7412f825e3c520e0c7f9002214142ef85ff0e721b6c34b829500de01b40358069003e00543aa87830aae049c16381190382374c6c58dd11b9232746dc8b33078604c402380e504821e9a2abc48b0636202a282c0110f2d0ae626883b08023004402f82b906d70b1c1a4c77900da01ac14182e305790ae6008805f003e0054039887306910a6e249903884df3b3468982031ddd07761008bc88247160c1c6409f8262065c14d4023845e09ea008c77900da01a43b0801104e615f40118799108e184c137836a80471de42b680b5002a131c262809f0aad00463b0856d003e0ae43b08409098a130c51b84a70a0a131c85380c31f76005401183430042077400f8123018e0e34037806b0eca1ed46c28dad1b5636c46d78d93000636d41ce801085731d8400a802105720b1c0ec8e570ada169c3da8c270c250ae615c87cd002a007c090802103b215b42d387b521561d945f786128f9b005400f82b9024200840ec8409018e030c2b687b51b4a1d94256880f09e61fb215cc4090ef201b4035801f002a3a7409380a10c1a17042dd82b9057a0bcc2d547618ec21f7c3e680c5016a09ec3e587788fc715fc30947df8ef2030c00f8fbb25111f36037806d0f9a184c2dd85bd0ba644f2137c06d00d601a413787df180208145e047df82a2052c5df47cd8ef21d843e6822322091f7609587db86de144a3e6c7790ec21f2e17182f88f33005401090bb10450ae6036806b0b8216ec15c476190b21f8c3b087dd0fb601ac0348799058e333c0c291d1091612b47ad86030f9a44bc3e547dd8fc21f7c2c385630fb9369603680691b46325c1028da4993736dc64d82031b493c9612f872690b3216440b84ad003e) (ReplayFast.packedGroup 6 0x3a5693592749c3f4c9411a4ddd89e6144243fc77320360b5242ac53d21fe0c8458c483786ba0dfa40dc81b106e21fc24688548f1b171c2e681a30f19369627481b11e4135565a38fa7171534361908b5499cf171c2e6848989060da42444b6786221212272c4e709ca0daa5aed1e9040647ca56dcea71d5a3772567cc970402326252acd3f0a123552528ca770565292e12b827a9493403c88b82f892b325648fc8cd9040a3ac24acced51e463a82109c19504251fe610f92ec8fcb12dc1c24777806e00d4001457599ce15d4686477187b21432343cb7109ba2e320d8cb5d16ce13740d846659c5e168c70f462d898612cc211925d0bde4a141b086388b2b145c68b45378eca1414778452fa22214bc3b84525872e0e746bd45038b6610ea061c0c30fc901be7d39015022201ba26fc087010608e2125d0d72196092c34344678a3214dc9218624858b187c031409f8512086416c933708cd01b604f806d093a2abc162806d093e027c5698e7f09861fbc570932f0636467456d42c580da125c55e809f813e01b424e8a4900da127c24b809f1496293c73f8f6c839b0c6c0888e66813f01b424e81cd013e27920e6c1cd00da127c24b809f058a130c99789e6858b140c26588ec839b01b424f8497013e27ac2ef85ff0e721c144f387ef063646644f6409f813e01b424e88e7058a01b424b809f039a130c99788e8839b0b140368497013e177c47481cd11dd0b16036849f013e23b20b1c82715b9027e036849f093a177c0b1809f1552494c55585d30ac60ac474a85871561027e0b1806d093e125c2fd82c50baa132c26f850305624cbc2b1809f0b0e2aea281d32f156d137e2ef84df0bbe494c567416380da12744b6806d093e125c2ef84cb12e225bc140932f02c5137e1408162839b1fe47a8416382c618b455c41638bfe1ce428c8f510e5e0c6c0e6406d80da29540b1806d11e5058e03689f100da058c56d85df1c722abc8cd8ac882c701b44bb85df0bfa1ce436d86970e0a48e40e792c70b662ccc18d84df02222abc5bb85cd08462b240a08abc80db01b4281816314a2158c7c1450380da058c2b68a5082c7256428c81cf257901b62c4806c813f130c256932f1e4a3cfa036c09f00da23d2039c5d31b4901b62c4809f00da177c7b98ab080db027c03685891c7227ca036c06d0a0601b40b1809f00e62b742c38ad880db177c2fe87390e0a45a49578163013e01b456e858715b2140c039c5fb059239fc3328ab880db058c2ef85fd0e721c148cc831b22d2072428c87150a4a01b40e785df0bfa1ce438291990636146403990dd039b104c6b541638eee027c0b185df0bfa1ce438285250e2a07342818f570b29140e7b78aaa839b027c0e685df0bfa1ce438292810a05058e2ef85fd0e721c140e68f850bf615cc748858902c53e169408ace82c72afc0b18adc839b177c2fe87390e0a149438a873712f21dec4b991691eae07442ca85870399331608c88e68dfb047c08e8764813f15b404f45458f6e1514082409f813e1bf447747778bbe17f439c87050b3e23ba37ec5df013e17f439c87050b3f4abc8b4409f8bbe17f439c87050a4a027c2cf8f6f1556167c316ce910b262b622cfc5df0bfa1ce438285250e2a14648b4919903920c6c0368595a3320c6c28c85df246a41ac039c96d00e625aa292c9ed075a45a204fc57d0bbe027c29290a90a0514962be85fd0e721b6c38291691c36073c148896d266625ba281c62d1571027e2b3809e839b146434f85df0502437483588650a4a25ba04fc09f12ea2aec56c8ad102c7073c2cf409f8bbe17f43a086ff0a3e0a043bb85950dfa140c04f816309ae2ae20b1c5df0bfa1d0432c81cd23da037c0b1477792e241ac5674595834e069466281cd8e721c148b49199008e1c5486b85970a3e1cdc0e792cf039a1ddc4b78421083e16547ec4f8394a6161c52b4f799f4e2e227bbc1111f793dce8cd8aca9edf177c2fe87390db604647d38ac49eaf3d5c28c917b03920c6c0364e9b828e443442e80b71d3518b63168aaa9ecb0cd410c91c09adf028c45f40a1893202820bfc4cd02fd0fbe07283ee9a87038c7b247e781c61f9a691c4451add0c2e1858d22857f01f46a1418d857e063268dc2451a353d9e06c90b8998703849b84009831600225a7ccc3169d3d961e190868fcf062c83d4783840a1f9a383d2ab0e0d157e42e878280db01b42af8b289eab15f470d4f4d80b20d0a7a5c5f306b2108c25187b28a4b10842924f418916144c0f54af786b217cc211863911211f862638af7216d19ce25687e08ccb12b4792866480df0c6c037461d9f4e3f1c83a915882cf127c0b345258d3e04d47d2829d035a09340f686730c3a149420f86249e7f199455f4f279132435c4454f25828a217421392209e1f214c17b468389461a0a77ec3831c913ade24b849d165539fe2618e8a9bef41746c84d4b89462242011ce871d06352c73f8e81004637da645cf5519152d8e02b817886b74b141ad41bf837e13545b14eab882e459274ac49d15593a462658e8b8be60d6425184230c72497272cc02d08521eca72bc0a90901374e2a082f89ba3160c856477f8baa1dfa6dbc0fd26d9263e8a7898e9b5f00c43b291d89b4b16045234d93814623326c4c49d093e2cfa6c3c0a311a13616289840b1ef5180630087390db6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b419e86030e82196474a811902c114ae10c8557064614ac0b44419883203e405181c105d60ba416d80f922ce0d2429b8fb8897f459c1a486dc883310642b685fb097e284c30dc58913d112fe2ec85fd0e721b6c74a84bf0b3316248b844bfa476286a20cc2f901f207042b680a3094e166207cc0f905c607020b7c5c90c3503e625f83390ac6070417c816f01f210620b7c4bf0672158c17c81c102de16040b4887b0b96170c354416f8ada0be40e08d2d05064a246d4802b02dd03e62c080f902d112fe2b1856d097e334c2c085d3099e184a25fc1c105c612fa29bc4d123bd12fe29b8563038212fc2b685fb050644148a786a90bee27a475b8587169d12fe0e084bf0672130c25690f71ad6109c34482e905d6048400b885e8d1312fc29bc3391ad617240b484c3265e15b417c92831a5a13cc96144bf838212fc2c085630a6e1a242e585c30a5a263c17186a88d130dcc0b4453783820b8c0e08125097e158c14191052512453c94586a90b8605a41bb8ca2897f15b429b84bf038215b42ccc085220a4a2489b8253005634b47dd885e8a6f129c0e08c0111a2230c46786030e72161c36d917522c2245225fc7cb03810cc61a083310a6d106e265811f0301106614182e30b3210642e18ef088330a0c17191051f1a294207cc87b01f1101e261850f0a2612843d441c7850a071a1d1c05d00610cf610a858b1b110cbe1b987da8383101c0e08e39065d07060e0833d0ada0e8c2c48a6d0bb2466c53e43a394de2a545318a89248e29fa19ec4070ba6131c3e4832f8ada07044f0858913bd0c8e19e832f0aad070620383230b0242a420d84070382106419185a10bbe17fc39b8f490b020e8c0b485630b9614b42959177097e097c11d80970aae0b6c6b889b91f5a26ba25fc5ff0e7e18ac2d28589086b26e41f38988874717fc39c86cb063610d404583a30ac612fc64f8988897f0f9c1d089b9070626aa1d1c3a3087b16244c44435863616842c08239010e086425f856302da3a5424e8f7702f1106e0e084190ada266c4e4898b1362491c4dd4419880e174c26387c9064715b40e081cb92aa16244a941c18396101c0e08e3901450b1626581690dfa21da0e5c40700da23040e0c1c10ada1c9a0e0c49d03821a4c0b485290ada3a542ef85fd0e720a040e0869302d2145439785290ba616042038689148e105c48581cb1612161c58341cb883610642ef82810bfa1cdc34f88650e821bfc39f862b0e721b6c36586970bf610f419184350526072c99a8cff24a2436c0c588690589242e5c18587170110f621e8291058e3ad2349c689080e07042c085d30bbe291c2b686930e4f158c74a4693863617f439c86db202a1a4c2c48b088d270c6c2fe87390db6405421e82910ac60dbc1b98ec907ce3f02344c1c10ada177c2fe873905021a4c18d81690a2a14a43979057082e1a22349c5df0bfa1ce436d8689202a2e4c2c9856317211a265a8866f8b26158c5a641c1880e028c036866f091610dc1f183b109a215b42ef85ff0e721bbc344872704be0702344ca4313fe283c7558a268cdf101c2b680a3098e177c2fe87390e7e1b6c377862b0d122404485840700da131c2fd869309a23ee41f1866e8d13290c4ff8a0f0d12289a485c589141924062c48a24918317ec3394689a5ca1a247d3487f8b26364a203c56d10fe238c203887f121621fc49d82811246105c8e4928e90ff21fc47085631fd921fe203887f0bbe16248cd892090ff24242b18900880f24b419c88c10916158c2b6840700da174c2fd8cd30b0205a42e485cb0b86113c3ac82c71f0618e41b68357145e09c421c823908da21fc898848899a7233c46885871b2524b64608407093e22ca460c3390ac615b420385d30bf623040b485c90b861d647f48cd304be24b27f6c58711bd24b6301873f0c5624b47f68fef1fe7164c49c4fef8b0e33fc47d4fed91fa33fc49d492d925a24a42c3892a9fd315b42b188bb1fbf22e42c388b69183101c19c856d117a229c7f486110ac601b42fd8fed11823f7a7f6c44b082643746c9851f119d3f7e4de8fde9fd3158c2e983390a9217242e187590ada101c2fd88a719a6230612f85df0bfa1cfc31588c911a216941f388c099a73f7c1638cd29fbf0df41638a2e8cdf0b1c3374fd5834613ca203c33921ee35ac2e485cd084e05a4090801b080d3f2e24e88c29f8b0674067478ba29e07cc3c54fc1a4de2e0a7dec3b11f630de47dc4dbba29e4bc26d4d13705e60b4a64fc593130d30ee6dd8c9f040636a258ac0b725fd1e665b88b8d17623df458a45538aa642f226cc79909b100a60438083016602fc61d4027804e00a42994f739ee646227a2d06720ca08da676c41124f1337e7698cdf040233b2758cb15171a0e0c5d84407880e3ac47a24fa19eea42ba7cdccb71c313e5e59e83e715e53e4e4b9896b12e202844b649018b0e241a47fcf9311fe10744804f83893e3e0a7c9c417082a243a7c2c6d90d3e0a727c1c49712213dce24f849714293dbe97988c4937b48c40fe825d05f1123e24789bd135212344ce4f57892e2d9279fca8f026a2dba686cd0d163d1b1e19086c69e472d2424d8b9e9dab145c7564469806211a407e848294a3294416a4eb18192087499b4ead8642499414b42f185a64cdc1784a139d6e284a753c0cd23513a860d8858b037d) (ReplayFast.packedGroup 6 0x26ec3c9828d093e48d439789a709ae10847c58397049506c67e487410dfe06c415c83e70b16127c928852709a22d6c3418b8e8573132c7e487390e0a26e40e7853d055a0c6c0888b7724ba17345b28141170506c67e487390e0a17644e481cf20d614f415685b30636044491a8b77036217341d38b928383070420185891f921d0437f87370dca1a7c2ec8b9d1116221c15c849f23be164c43485011f1609445d68653034e3d1c32686bf0d4e0b8414a82811d222dbc79f8f91053a119420f914c88072ebc5cd83e7093e149c5c4434996222db42499250867b19e40a78fc90e721c1419e872704c33f2439c85d901860d247e487390e0a030c344873f0c5617644cc8403105e20ac7cb81cf20d6127c67f858f1f1614f4156851b0a3a091413084db064a044c7ec43498a321624518433d8bb203e419e8aef23362c1219ecfc90e721b6c1a4833d0b122e749238b8a867b0cf45cd4349968e16245a242b990862e720a7c323029e0ae42fd84bb0ce50ae633c8fc90e721c1415c83490e4f10f40e79169055a046457943498bf60c8c3b2825f029e0ae433c8fc90e7e18ac39c80c30692088c1179105216e1f84163811125423c441568391039e1e542d2899a86931c9c11090b702220ab40e789990b12266a15cc0f90cf2053c1918fc90e7e18ac39c86db0bf607043b2825f0572441439382c7045e1acc85b87e1091604449508f111aaa0e443ca85a485733f2439c86ef0db617ec1a48221251242dc0b281111c760ae42c4848b1ef22d123b2c2f922160bea393c4c70c2608e42e082d905a605c417992db184d1b2e584928113011a2659e928113250cf65c48a2316890c8e33c83231f921ce4382833d0dfa1a2447e928108791a263898fc90e721c14940892b093e0f9c2938920867b19e434443238cf203e4365833d064510f621e898a867b3f2439c86fd067a1c4e2c488b88dfb176445d925312751b2e33c8fc90e721c1434486cb115a073c8b4901105591b2e33c86891f921ce438280c3115e4a0448440c38e0a030a344c0f9064519e60a785fb0cb3333439682c68c470b3c8aa44bba15212e688282230f9510ce24f8f56883344c42784403974a2c6c0508b508693131c110817d059e452a191c9330b1224c20e0cb110b122c4a0a7c1c1029e0c8c20183490145100e45381cf1f9217647ac8515050647d44628141118d0d262018349095a3a7415c89548807229c1a4cfc90e720cf638281cf055a14f408883488647070407c8fc90e721c1419181cf22d20ab408c8a0c8383053c07c81c10e26282419e8264838303e451a81c1067a232c3e6858b14710cf625688cb05723a7451c41c19f921ce436d8a09038228ac5118a20838328247e487390db6232c0e08a3908660ae20e0c9e32476285a0a7c403029e070419e88a7129a251474887cd129225544a5849307ce149a19ec0f90382053c201833d083217ec25c82c71d2241cc27481cf1d7912e620c8fc90e6e1b942fd82c7093e073c45e8ebb118e128c7b744199f921ce434b870525ea276429e8b33063604444648e6716ee128c50f85cd02822852201c0f9064603e40a7833d01f23f2439c87410dfe1bbc36d87050bb2106420189fb0f421e7c0e7906b09320ab428d851d0236045431189f90cc2187220ccfc90e6e3d2439c86ef0e0a176450389d30f4a1e8c0e7906b055a14f42d9851b0a3a011450284d51f5a12ec16f92ea880712e419092f50a79053e0a780f908060c8e7e48739129e1c144a2894701870c84061414f838210647e4873901f20c8c25685fb058e39fc79281cf1c0a3aec0a782ac883303e420c85fb058e0bdc35982db09161d2c2688fb08a570c8429e4433a476129c50b44199f921ce438288cb242a486c29e41c18382106405188a68833070407c833d1f921ce438281cf25a245a451e433d8146232a0e0c1c1067a100e2fd8673114d0cf62fd81c10ce60cf42ec9253119d0d2618d8e34867b03e4191c5fb0ce6232a10ac2c705e9070619e80f90146070410a88a71186482c19141c18bb217f439c87050382232c4618321242a43fc47d433d8bf60b1c19e82f705f6095c16d916723be13447dc84091a5a0d2219ec5fb058e3f2c19e84a706fa0bdc42980ac84bb07f412e82f4867b04942fd82c71c56375a162c36b1ba507062fe87390382232a10ac4331455070638292150a7903e62b184190d9603e419c8747058903e607c856d0cb20cf20b4c58b042903e636581c1010a10642fd80f90cb215b430187390db616042e98d9f080605a434485c30a560b2c91e867906fa12d409e8765012e08ec02e825f02223fac89487951d2a3e9c54d4679a64216047898f1b1dc20f34032824f0cf205dc8338d008cf33aec02382391aea0b3c1cd8e550cf23a12201c4030d97196407c8d6e8d274db4286440381f217ec2b681c10b0214d41b9837706de0b2c75d8cf71e3a100c77086898f16263a32cc419098e03e42e987c913e2164c4f745378ee2144a20cc0f9083114ae165816e883348644794323893224a207cc56301f20c8c71c832301f2070420c82e905d6028c2659167095a217a20cc3230ada0be494180f9067234b4051923509e63ef2191c1c105c6106417c82730b0203e40e085d3050602148829289043214ac52388a1229e0c8c309816902e6170c02e82bd00e2)) (q (ReplayFast.packedGroup 6 0x34436883c102ba17e472887ab1dc10fbe46183ef1dbd0d7e1af8e6891830d8476c435f80f6230c76f8ee3078a0d7c464800886bf230c76f80d10da20fac1ce8ed906be3b841b188c0919301841b68cdc918f008470848c58bf2055c2378db71b71230e46183791dc121a666e8e690bf2055c6dc802108aa11cc4348eda918703bc73488c182ba3372446c0211b71221e7348cdd0bf2055c33b8db890f7174439e4545899a4c8229dcae51482221c43d90a287e3085c11b40998b060fc404c85448a0714ec37085029117437c051487b90f6221e5dc8589176d21ee17190df148116d638682810b69197e24a865e88cb11940ed4877920a0cdc8d1476d9dd63c141028d0e8dfb1bf44ac46ab8eda3c5a23bc301073611dc355808e90df0f644374597803639121c3c597070d21a684283510a9e3b62432c11f0669217e4ab8a3a908f34b417c48438432028a41cc5d31b5d20ae7e487390e2a1bbc26a838323be463c87982db0b6605947f182d69047107426e90a4902307240a74803850636ec42344599a0e116465847319dd2116470a46b1873a0cae32186d70c7e1ac47fd82ff03e20fb4195854b0b421cc2400c18102fa03fc50843ad875a27b23edc611047208ec129921e8f9711cc0a247c9839e25da215c19f00410ee6042842a8113020c04483b88f873cec7778f351e12344c1e687838a9e1e0a3dcd13109e51ede2bf91c28f4b087c0ed47a3873a3d8c0f847a1828a051c00c80b71ed11e7e7848d591c52115c71146fd8dfa1e7c3d0820119be116c65547a199aa116c654479f9da6081c1028e008ecb03243b247959946360c3ca883902b2329a3cacd83192632523b5c76b1c46389469b86af1c411e4e7668f0904023bba3b5c1530ed51e2e248849513251bf637e845b1c06383c656477188ba344a3b6cd151a711dae73d8d491cee1abc73c4765816e09f23a6cdf512b109e60669046816702fc0598279211e09f2394ccb7246208ca393d1ab07191bf666f8eae8d9717c4305451582ae3a1a143c2871f3110fe2e28514861710fc185837e8d8b3b6c1e78ee28d47091c2c591748d1329dc8aa452d8a5a19cc6b541c78432071a33cc4b11f690cf626a833c8a5b160429681d50a9119ce2e491bd0669198e26a8fab1f4d17d67ba8478821f0a1c08743b386360eca2d3c5a70ae5136e2fa84da8cbf451c80b43818df64942082c7b7020a0c6c1c091ce8c3f073c4a942b7839e2552159d08d0e52451415b80c902850a162e68285050e21cc2268401024106a62f885d103520aca175c2eb027e0aca00fc01f1f2a050a0c6c28305c6063494445dda3560e422d6c4a3080214be08f833b16ed14562e485cd104511e68a48e1e87f711e476540cf81e2033c1fd827a89b74b3407e908c88570a0c297410f8856043a249c21925c1106e04b841a887b021c6604401991a1d521d2c6a30f72060a19bc04500d902662668099066d024e200809283630da42ae4045808a10f419980f7087a01140d887b716520fcc1d243af875e291a21ec0f7008a06c4422809b099a05f407f858307774a8478883ba87e70dcc1bc87b6836303dc0d880a28713305c6028151179d098607e9304839b13ec97a41b181ee459c02284cd0362026c2c1817d145a06741c4924f04d60fca0d8c04501ee06c424587c28363071407b4045829e072407b8045091606c48d985ad0bfe1ce415681cd258d06c6022843d092609845764045829e072421e80f709b6180c39c870522d20ab4088853d0636011426584510b9a108c0d886cb02822bfa0d8c1b101ed14060179248808b053c0e4843d09b6180c39c82ad0e0a098495e853d0a36147402281130232200c40086ac89b714d40a780f7039210843018739055a044485b82312152124e2fd80f7029e14d421084c7058e2d7c11582fa88cb410c5af443d8bf6428c29a842183b6053a1fac499150d03de07b806c85370ff4262924481ef03dc7e487390e0a45a40e484210536162437e915b111a025486683f50a82437a1ffc3ff219903de7e487410dfe1cdc37287390dde1b6c14d88e10ed61db4140843d1256248407b890921124bcc48b40f78bb2126420b915919fa498430e90150c4a03dc08d83010cbe147430f443d9f921ce4210829b0b0613143098dd112124044092884f093a2fec25389168877233c2c488d088433f2439c87050a6a48548b488ce867b135c487429b853623542ef80a103923d6428c88fc864b17346b5429b8bb202840e48fc91eb21ce42d985190e0a1a5c37788e10a7a2ccc061831b022224246a58e351242245c495829b072e463a050c14f01f223bc0a788e5067a053c14180a111d2177433188f3084223b4249917b0bfa0c9439b8f490e721c5424984d70282401c7c486c505b6442486544218cc6239c2ea88bf09864774931441f8b1223ca050c14f067a107c14188ed0142239c778851515ad107e0a788f30bb23d4418d83210fde239a201c32108750cf60a7806c86470a047e9431da4a22c4215cd0b5218a0dfa0d1c4ad0986068c289832f07ee28fc27941c78a62071a125c0e326fd07062f1874c829f053c33c83231f921ce438285d901f20cf421781c1036210f40e7906b22d214f4156851b0a3a204c408804502261ab20d8cfc90e721c5438285d9036214647a8916920d60c6c18e8589064a) (ReplayFast.packedGroup 6 0xebe2388f2284f7128c57b400b8082002a10dc3af12f1033e1719105251212ec17c9137043605ac067840704f50ebe1d784a9095a266a1d7c4a1139a12bc2ec89a7117610dc254899b0baa125c2fe87390e0a1ee418d83af029e0724523853d0a8e270a3dcc8bb0952266c257875d898e1ee422544af91760ec4273843707b2134435984a1139a477c16d82f901e21d72250c8bb095e3ed443484a112d112be25784a9133521a645d84a913361f763ee87b98b9a0ec421b83d90f711f7626387dc895321b44e68887134e12a47da886912d1221e45d886d139a272420a85d112aa06347ad8e3112d2262c4e182810bd60c8428c849122f921b694b89b090d322ec250c295098e128485b817b20ce1dcc6cd900b0f29128614a81110942266c43689cd10d212743708fa7136121b608889b1082e15a42b787ad138e270c76a898a89431284359862d058d21a63a089cd093a3d0a420c41722f22e1a10ac2db04291f2e36d86ef00dd16b621185ac87e309b41f847c1839e14f48b782928f5737543048dea8f473c3c6c5479b83d21de6002825da4620972069c0d32236347a399c1cf13651cc605188d28def4bf497946d3872a0282368c339098643dc256805702051b1642982f88d87408416346b987a60f3479846ad85420512354cd571a9e1174699464585061aa2314ceb31d791166398820308b1187e17382f88bf3174c32245d79e1a25022d8c85f184d167630985c105a516365df890d17b1146e1ac85f31e96128c40e44db90ba4c04902447789964cba239ca6f0b1629aa024c04910010fbe02880ff02e204821f5c1e900090f067d49250873336d46e28203194901be20b806e86230c4423f421d843a413a1c2c3990ae20e121ccc39916722d041c3804515510e6659e85930ac62cea1c3caa9070a0b8c4458902870b2cf42c48b3e86bf00840a18109089d0d2e1af89f513e627b41a581db05961e6c4f5879d093e16c408c8603257a3aec08b81130e72147428d8379258e3ae41f386ac86bf27d41a581db06be0e141658ebb093a27921c2c35f03b627d44f6834b05963aec24b85b11992279a1afc9f5095a122c301873913ca129c42789e6869727cc4f685890c3d0ca67028cd102a2396a155cda71b92081c64e423d85f6292c17b421d8b1616244e241c3835e426a005c3c3073a002a0d8c71b066e322a002c0051cd1040e09281210206112a052cffb1c8d00366c48bda80170364809808e800b00140058cdd001a38440a58f7b1b71003e1ce8328801b002c66e800506fa3b840ac871d1b71002e038815702ba17e46dc8ee101fa002c771800d001e11cc3e5814314ee136c0658e5120ee228c76c8edd06ca12dc1c28ede801f01c40ae8ee1001617e40078ee3033e185476b400f814a01c40ae8ee10016055c6dc85f901fa050c0078d5f09464c0a007ce510d8a3b6c771818b01b600d407e814308aa01f40308005088e3b6484284770d6e3fec0078edc814b01c40ae8ee100161b14771818b02ae36e42fc80db033202946af8a7708aa3b6c07e803503623b742238ed90bae0e6c42041b180f629dc22a819901fa018400284471db2421435b8ffb001f18f47ff9081047a1de476f400d80e20574770800b1dc6055c6dc85f901fa036c2e385cb001e357c01a800d0556111c76c81b10d8a3b8c0c580db1dae00d4030807b011a094431441b188e629dc72884771dba06c4451400d801e357c038815d1dc2002c771818b02ae36e42fc80fd01b6406c42e87cb08aa3b6c362800d1dae01ec03086b92109003e038815d1dc2002c771818b02ae36e42fc80fd01b601841af819f03323944141885d0f961b1476d845500fa3b5c06480510106003c0e1803105fa0d2c7fd8fff04863b44110821c801f3b6c7678fdb26de003c904435f8506221a181d019210100261ce915721010016734800519ba0e1c0ae8ee0800b00141b68eda800b039c6af83871dc200244618edf07323b641af88c31dbe0f0c73480e71abe0e1c77080b71a861b543698ffb0c7a1f046dc8303000a0d2c22a845b118d0c0e07383031abd0e6673480e71abe230c76f80d1073a01046a186d30c7a023a1c3c37d001600221afc395073221b476e430381a2023a005ce69118a3372004c00911863b7c77184fb1cd10026771835f1db600240058d5e801b111c76c400b80ce230c76f83c501a2002c76880ed1cd233741e08edd06060e641f5800d0daa1b4c1f786c3070d0f060058ed101da3374734806711863b7c1e0858d0e661b542ce83ee8b1b002c7688e6901da33744618edf078a034405d858d0f463b641f786d507d60e5437b43ef816e3fec723939d08aa38440ab888c87833374734818b00f6230c76f83c501a202dc7ff8ffb02ba3b841b98868801701ec03388c31dbe09142d1824b1cd100261af8edb00ce3b8c4618edf01d23b4473480091dba020412285a3049500264618edf078a034405d800907d60e541c740099cd2039c03388c31dbe0f1406886d50da23fec1f780090782002c2fc8e510696115453b43ef81d20914768435f9dc60d7c1f78f7f1db90fbe4618edf078a02dc1f786d30c7a091476880e901da357c7348cdd07321f046dc815d0bf23b84239802087df230c76f80d107d60e5c460435f9dc60d7c6af80e701d23b441f78cdd00c239a44618edf078a))) (q (q (ReplayFast.packedGroup 6 0x2eb45a681cf023216d442a45e9a0ce20022f0c5d10f5e1cf22a8c0750ad20d165ba858916e501d62b8818f1f6a01d4303856f0bc20aac2c589e1141e28e40f481190a2e0adc5998695050217a434f870f259e0a742a88413025a0d122f0c9d50ef2285a246c2f3030205e4167916c853308ec3118232852f37040018dbf15f236f203ac5711f6a17442b7848d0556162c2f08f5b00ea04c60e78a6f0bd20a040f4868080eb073c28b807514c6046487f916f0c0501d60f482810bd2073c28b8119055a2ccc8e3867d0d421c4434c806100ea082414e82990aa21c24121813107a20a5c40a8fe68bc3164c5d7448d8ade15c47da858b0bc229d4428884d16de123414081e9039e104c3dc82ad238e19f4350807504120a6414e82430326166c7f347b9822204641938b2a8d031a0487f477983d20a042f48517039e48e4340c7030e1a1a7c340869d053a082c3aec14d16651aee01580191f2a1d82155c5ef05551ace11d804d0e6918a61b087b28c373ed4263843702f60dec17ac7730f290aae9888423064e0d8431c425d9f6a26f20c7c5710c520bd40c7825d0c1617148a98fb500de0aac30d81e914ea375c3ae81250d662a2426b86ba8ebb04ac6d242ab8ae20bd40378629031e097430585c50fe6454c7da875d0d6604ac09282ab07d629d42488a6e855707ec91481fd2462006c05c8f6905551d76037879b14ea12545444729a45a447a314c5710c520bd40c787f31f6a1e6c03746298c520bd47da856f151d18a617a86291f6a15c40c78593152918a612e831b031e338c386869d1666073c17a84038ae201ba1efcf330a9e3baa17ac58b031f15bc0c787f30ae241320c7c3df0fe6454c7da82f514e62a3454289dd039e2a448b485890e062a4c7a48895031d0bd61ef825d0fe6100c0e78b330d321c248b48ba10806073c12e82ad0e9e2ccc34d86e10d321c248b4872921fa0f7c305900705b60bd40ed8f710c510bd60e7916904ba0ab439287f3031e0bd412f8b4b176a374467f8b168e531fcc8a98b7288070f7c30587f322a62e645b584d708061aee7b88f2088072dac24a8b9887bf182c2e283df0256130c19743df8ade1acc12e860b0fe6454c394870b0dc21d7435d8915119a10541ef840311f51d7635987f3120d1ca635987f3120e1acc30587f30d761acc46683df11f64c7c49b46bb8fe624ba239c321260e100a12ec47304ba1fcc2e891750d661aec7ad8d928d7711cc12e87f30d76046457846bb88e609743f991750d661ca48a9857102322d341c283e709ae125478e90991e4111ce2b881110c16171412e87f30d76454c0df907f064e1ca4239892911f6247c49c83e70a8f10742a3472984ba182c08885c50fe6454c08c8b27064e245212ec4730fe63ed412e800503d215c4368c58b00dd186e3f98fb50ef112364d391f116dd11ce24685710fe63ed408c8472891b044430585c50fe63ed419388df0c1617140888fb5064e15c42c588e2886712342178fb50ba215c430d83810da240c47ad84328da33e744ed461b9f3a2a3a1c0c48d238a3e7436d838114bd10ce09289051bdd0cfe24a81c082cf186c3dc843302ce122c19f83390bf63dcc7c181d503ae132c200932d089510ce30d843309160cfc36883390eb910ce30d87b908663a742c4849716dd10ce30d84330f721ca424b884b095e28623dcc7b90c36125c55e8337143212ec48b47b98a32186c245881109961ee2408cf830a32186c24584c30f7317642ff8f590e721cdc382828d08cd186e3dc8b25066e17ec5008a0305c6186c86f8a128f7327a42fd856d1d6e161c2b18b4e8e53125c5b646f999362b3c10382051b451ba670b854f1c8518e621186388d5b1dac73e8e27029637322fece631976056c6cb43979a9a354c1cb8d508bbf15bc54185fd11ba21ec2ef83850d5a15a454246ad94ba0c8429e870d0d3a145c08c8603852616dc75645df8bbe293a2fec1cf12c1177e0228a8b0ab315a454288dd150e1f342c38a888a8f125437c41758c2205d2298c5790ba64b52081c10308a50cfe19f80f8899b046445743bb92ca164c4b3406f91760eec2668531139a270c03781111f921ce4156881112f114c629885df12d114c64d883bb043614c44cd84cb13920a544c589bb07061bdc8278e8b134d14c61dd84cd00de04442f282811386262c19089c90a3221044d844cd92aa01bc08889c912f213344b482810bca14c40e48b330d2a1bb44e485810776262c10d89bb215226c4973899a8a6327242c0821b0776262c4dd80f9139a158485489c71362266c28f84d5082e0e0c85244cd8776262c10d89bb031a26c441589cc87771334037821b026e1cf491590ad0ba2270c4e6833712f24a2407f83ef077501be2a389a70a6225a403788bb043626ec26589b122c61ba2298c21b137614c44c58547134e26c426989c91efa1bc439d8559139a177e0c689788a8f01bc41688ba8a63086c45d806f0baa1cf2037c9790a62273410d899b117634a42a389690c061ce436d86ef04364a2405189b102ca272403792e51315151e29889cd1336177c08c8fbf136114c62e8821b133626ec08c849b0ade15a44e189c70a2e345c4c589551eb622ea296d2290e5112be19c852c82df170c0b744a9820e1ab2250c5310ab911c60388b5c885310a45b3416f8b7a05ba203c29f1b75) (ReplayFast.packedGroup 6 0xd671380b9012234fc0e88e0b248238641208745008200d471f83771969074669f8e2703921d247cd823283830bd403781d107c6076c70580f105b600540e0833f25e9070614885d113a103c603782f505220be40e0928303a203c48a08249098e419c7bd8180849307041488585045507460ed8e0b086e392c1f392f483830be417a8dfd04e207040e88e0b04920e5c65a822b01b608bc1118d3f1c3a02340d7866c872f013c7bd8e671b1e04644ca424985f209c406a82f5002a0924833804f1ef634fc7338e3f216e0c841cd89910dee0e12124c2f505f207447058271038237f471b8cb501b608ac11782231a7e38740468249035e1902115c79505ea0a44854907d25423d340bb8e3f1a7e0e6c23e8e4883a309c49169005045a1e54854911e838300cc7b48cb5007200d4705822b1a7d035617a8291031e005422a8fb512c6256c1cb83a903820be486f80d500de07441da8e0b045a41f20e0c2f51f6a005422a8291072e256c2e881c112c20ac44b383558b1201ba06ac2f51f6a063c00a83a91bfa1154148839706aa256c17c90df00de0ed483e822f1a7e060406a808d1ef618fc65a863511250ed626584c712be25744b084d30782288a1d4c455074b03141d1d10d09520b521cbc1db0bae382c0a280191d350d5617a801508aa3ed405b814706aa076c2eb8e0a86ab02ec05b82911f6a256c3a3801508aa1dd40e089611faa0ec217ac015026a0aae7da85690775070620182db002a0f9c0e04299a65634fa148c5d10ade3d6c0bf894e802b005410d857100de15a44d185871349086e00a821b0ae201bc2b48fde8437005414885e10ae23ed415585ef0ba2086c2639167076210dc30d853709ce19dc523856f08ca16142d782f905324c0c1b3881c8437086c4c189b9023226ac20b846b0ade26d210dcfb505560e142b8821b0b122662148c0150ba213d439e857100de3ed4155856905ea126c148899685eb15c42b7806f1f6a0aac2b482f507ce25f44ad8985072e261a17ac56f0ad20bd408c8355137e261c68b851913890d567da835512b626141cbc5171302288c20b92cf0db10d5608c85950cc626b217ac5711f6a0aac14bc569132e01bc148c587133100562b4801480eb15c448c401580ea005448a8fb500ea00542b788d90ef2244a04ac12500960e9202ec72b007f48b40a28794804b051436280192645005603a8fb50bde0a4402e862d2112009431c8357002a165c12c85ef01060144991855108d1005602e90890bde3ed403a8291004a18e41b0825906ae0e342cb81fb06ce0db42b7872b007e025400a829702ba398472e839d072d0a5e76485251d7d025603a856f00ba3ed484488d511f21de447d403f807e0054101809502ba39ac6a2839b1cd9025677285251dd500fe0e788f8804b4224211856f0bde063c7da85d1154e22441b0837706761d64314848519ca1ecc0d083a9004a48b404a82f3264630ec00182bf021600fc90a85af077e0a2c0c480f2851736641018c9481e7035404680f30c7601946d0410b992e36cc0ae8d9681e732646e1815d1b3102a639a823a812b00ac91681fb0df1017603a8291012a049402e80a906ae0d541b0836d0ade15c42f78fb50ba2042c95582f90d7616bc07983a282173ed40c785fd024a0bcc37c922d1f9e1e52054cfb5031e17f42b785ef0ba2396414582f322e602a437c86bb20ce0ddc1bd8fcf0f66042c9af8480851717bc7da85d12556122202ecfb5031e17f4092856f03b619f402e410b876a2b6c47d405d831e15bc0ed8fb50bfa04942b885ef0ba24aac02e82d505a61dcc42386210df20db4244405da556063c2b781db024a3ed42fe85710bde17442e6828b00ba1ecc16b836d05e902567da818f0bfa01d409282910ade15c42f785d102160254955829709120db41b0835506ae1be435d85af07470e8c16b82d30ee6067467343a3843222841d144899cb21aec24442978ade17bc7da922d052e12263d985cd05aa4a2c72b42978bde3ed41ab82f901e74aac2d787f9266e0b5c2e68773033a122204ac0750ade0a440c7812502163ed42fe85ef0ba20bcc1739173052e48b428080a906da0d9c1ab854101e6014c8129043012a13b43d884ce815348b47e787b3090217340548f8705b244540ef8227009a0dfc1ec8f5f24490a5e37c906706ee0dec1b68e59052e4b7c35d82011f9e1dac6e6410b9f6a063c2fe856f03b6042c33ec2f30df2419c1bb837b06da19f2314c7730c5119f600181db242a36cc6d88dab0d5e36b2085c18f0ade076c7da85fd0ae217bc2e892ab0216017416a8773108e188437c836d0c531c7c2404621a506094c9b9879480bb17342e5828b05121ecc1b6836106aa1be43b088a100b9042e7da85ef05ae0b4c3b9810b0b9a1ecc1b687948bfb07fc6ad8620852301d40888291112245d42b8867c85233ed42f7837700ea15c42b78629052217f466c81571cc517f608881590bf918a6088922d0d46108c31488908cfb162c12346038232235a035c2d900d60b5a2a8d22505f1140e670815919790a4e0e7832105261a6434d87090a0501d62b8856900ea15442f08fb50ade0aac2da86030b122eaa301cfb50556073c3018a6b14c20464190862388e616dc3e046039f6a0aac30185891695180e08c8281039e1f0459983210d321c2458b45b59526)) (q (ReplayFast.packedGroup 6 0x2604a81bb0122010400490b11ded025679e8d8100123cb2007c02d00ba0e443c88025002a11542b4810b012a0d9c1ae83bf1d4210bc009800f01b200246888eed040a3c1a06ccd61192208146b6400f9a063b9c1028f0080130364004800f06023a4a085c56900ba46d473388650356132c3c88fb5002a11542af802509d2042c0c1879f0f8606e40ddce4108b63ca20dcc041216239d40ae8ce88307009400a84551d41042e22a84e90d52042c52a850908ae0702085c7c30123350422d8d788023063c3a1850103b6017426585d100b6077c0dd86070022410c0c0405d81220174833804d20ca15bc39a810386ee040a080c1b9036e4ab47c3405d9f6a005422a80910ade0172048c1010122005422a8fb50216114c22786110b924c042a48795004a004c00a845520ce0dec1b68183039e322c0e880f08307088c7658ec51d9a35743578ec0821704040488013002a11547da885d04b2165c0c190671ef63e0402580b9017603bc08185690ade07dc1ae86110476485408580c51cbe115c73241838ade005422a8fb510ba004c04887a70306073c0128c8b04de074624a89268307165c7da8a488203063c0c182f306760744090810101fe0b520e8c3771f6a060c0e88013002a02442b4802503ce088e22a84d71235079e1378399092a056c665850283a315a4918418386ee063c0e881830c0e15a47da85d10eb2348c3ca418383a20ddc00981830029074600a84551f6a1b120c1c3610df9042e0488025002600547da9215018a042c2ef81351c1a115c703410b89f20fea079c4530096040a062c7931c1611747614091802a115401284e8807f180c8ba81e9026a386470a8e131a6a1abc70b4025812200fc2b78fb5002a115401287a120ce01c426184c7024a15a40168013018a141c3d4804f1ed2007485092ef0306073c092890515b623e2062c02506f6144201fc025002a115480280b70176102c6ee40258122130c2638125002a11547da802519f61e52012c03f0122130c26385690026005422a818f1f6a144420483f7004a0bcc06287d106ce1bf2012c36705f23ed40c79231024a181c1b786a3005a004c00a8455031e3ed42e88c3b0732065c0e8910d09520094393800302160afc243828b01e60f3c35c41d1a342116422e84571b1d00fe00a80911f6a115426184c7024a00fa048c01508aa3ed4048856f20c2074491681e703db447c3ca41e78a1a15bc0e881db20fa08b40d182f883a341840e8850d0a26005422a853720be3ed40c780910ad2004c2e8825d0dfa0bcc30992ab03ce16bc111819d05ad079e00a84551a5a412a0e8c3670a2506ce0fe80cd0ead060e8d0860322ea24140f4922e822f15a44de40f19bde393c0a58e98816b13148bf402d8f5a00b2048ccfb0a1900b6048802d0ade076a048c02d016a02442c180f1002a11547da803f8ade00fa078d06720ca15bc359402d90f602440168013002a11547da81830f4215bc1b680f1002a11542748013022e3dac0e78c8a830721ec048802d002a1154274856f0026005422a8fb501e2045c0e78c8b194a0e6410385692462373a08bc0151b66044e2488495070903c622a89050c0640440e785eb050214648b4870311fe189204ac56921410246016887b024900d62f48124805b174439e856f099202d400a84551f6a060c42e8569012a00b445e801508aa3ed442e859703f612540ed8013002a04d42388cb4805b15bc0ed8fb525ea156400a81e7026a37c2009c015005a02440098495006a0a6c45940359f6a00542b480350ade00b41558281116a22dc45688b11172145c06ac3831045004e01680d5116600547da88a9026a1154009885d1162134c2748e4e81ab00b4458802d114e024426180151f6a00b4454813508aa004c42e8259016a22b445c83911df9004e0168fb511520a0400a809108aa22c406a81170226004c4598f25098637cc1b88794802704d42f5875f0eb64bcc76386f70dd60c143178fa5053a09340d980131fa207b428b856f1169035645888a9026a11546c78cfb1e4a37bc26988b281233ed40c7801508aa00b404888af099a049491d86d90d3e22a409a82811f4a363c16d83a2812300b400a8491115d00b600a802d092202443c584c720be0a5a048c015005a12547da84cb0ade15a401a8091089a399c209831b0c3626d44b089b70a2e0c8a048c01508aa00b42b4849501221f744db40c784320b4a048c0911f6a00540168569006a15bc24a8747137a0354063841d1355031e4da82810a2e047c06380f11fa507066fc815d1961031e1408413018e07247b28f9e81e30c6c8da40d5802a11543ee4091802a00b426584951f6a258482f86d0805b15bc01640358bce17ac4b2402d831e005422a8fb5074a0354148802d130a005417a8dfd006a262428c8281002a11544c08ec70fba260a01ac2810efa1e042f5897d082a046442786570d421b9c0b08fa5053a118423180db031209341e793551ffd00b62b88291002a11547da806f006a4c04886885d028a051c2af8cfb0f421b141938179005a032c263906d11420e348a087970122343c2ba84348123055c6ca8def1bc237a43f28dea806b0bd40c78fb51bfa03c41798e2701c2070401a8e0b03a2419c11582290d0a387201acfb5031e0bd41798e27006a3f348028e19196a08ac12082310531) (ReplayFast.packedGroup 6 0xc8486c41318fd201f4040807b21e61bcc36687190742435c190882e82171fec04d87eb021601f4040807b21a6162436490eb10c504863fd808100f6434c2c486c90dda493208bc8750b1221e2087c8150217162440940018ba20004309410796ee10941c840ef8b4601ba04acd610a9e35e2035c06b012a0316259800e8167000464040958ede227c3e2809500d6131c17382e50b1222948ee857d04e6170418f85aa812b1f1486f80c480d701ac04a886b016620d43b787cd018b22942c4889e812b0254059800f010212c42558819031a1bdc3e740b3810201f498490c8812b003c04a84ab1075025604a881f0ece027e00090a8812b003c24585d1010201ec08c923b0dbe1b8c366865b031a1f543b381351f3a1cf40af839f100d01ae43e8857001e122c0c687d900d620f42528385023243c2035c00f091601f426e87ba807f2fe42d18bf280530ba440b40098012005c7a5851b020e04ec3b990f50052422400b80091d2239fc7a5806b0ad20ce4866922d01424a4c49f4009807e002400b90a3001200a419c8572807f00a419c8095107e15f400b833b065a128c211803f064e16b408e84ed0432009c17883ef07e1025600b800900da2ba429d858715d5002625180170012461a035c51b19b61a0a014d235007e128c22a821b0052005c3c740299a9600a402b80170846128c22a906500d6086c16391b701fa0612035d235007f005c8c3806d11ed00a600b8029230e422491a8095005300a491a90890142005c13d84a308aa086c139865c805328fc30892352112352c00b84a308aa08ec85a8439016e19dc0c2802904360b1c0c24029a30e0b22013c03109da454200bc0170baa0a0c06c80270bee108c3c240279a9648d402b8ef109ee128c21188810c95005e06c82830bee108c2ea80170052009c2e74029813e48d4211852f065a01ac08e8031002e036401482830bee17548a482d902e208e42d38232802f027c91a832d084614bc035811d002e00c40fa803e802f005c059843c813f01ac2518423013e112c4398090813f01ac25180d9050617dc21185d509861124778809f018a14cc00e831308520c4466d8c8924e5031625184230c960d643418cdb14660dfa035c4a32112036414185f70846175492e80c51a963bc41938611067601ac26f877f01dd005e251908901b20a0c2fb84230baa005c778810b24ba0314193861101dd042e2ea85f70506108c00b80d91de2009c27b85ad229221840148572802f128c211864b027a0a0c2ea91110ffa042c00b85ad25164a2200bc4a30846192c09f813d0d06005c05f80c1024212fc277410ba4ba352c308833b09be00c2078c5f7027a043c16782bc81b30a0c77884230bf200a4844853f0ada03e432e402981b20ce414184230baa17dc06c84a501e221cc5538091061a3f0c00493271c5a00a4285914906c2121481482d28123024409040f181b20a0c2fb84230baa184426484cb1de20c342b480ef8a663e8400d847881b3129414185f7262222447e18ef10ade13dc2aa855320521912062c32d1a95025605088f680d70dcc2fb813d00d5024609e85f719d601ae1b0881c80bb124c051405580b601341bf403f8be60d64250402da03e0bea00acef3002a0bea012cbf50c25005600782c680271ac4840400f8ad2003a008c1b51a41003e00a80250012044c7da8455001e1e84016801300223e042b784e9007e03c2008c015004a11542748015002600b4012800f1f6a002408980111ed2006c0fd90050f2615bc01fc4d700a900467da818f002a0094007800920ce115405c80bb01de321c0fe801100ba01ac2b78015004a00240898fb508aa003c3d09067005a004c280934506ba00fc88e805480d70be424680a280bb28442b7922c80233ed405c81fd004a005422a8c870176004c007800902261e843c9801125420d7406281cf0ade322a008c00f06ee3ed405c81fd002a009422a8c87001e03bc1b6856f002a0094004811300261e4c7da8455001e1e84833802d018a1ab410080551ce213ec775400f8ade0054009805d001e00440048fb5002615c402e800f0b1604c2007c05d1f6a063c00a8013005a0094004857100aa003c30385d1022601ac5348aef168e04d40f483e71c9632bc775406b9f6a0054009802d004a002402a84d7086501767da8015002600b401280090ae201542da805d1686135c1c0405d9f6a063c00a8013005a0094004857100aa16d40e7800f08aa044c02e8a6b15e204d41f385fd1c961db4764910d028e01ac10f8d2c80bb073c20a8119232e11cc1408a6080ab0e1420a805517322c340e7811908e501562f38011150648ec140813503d23e12008d27f0e161b8491d400f802a11547da802d004a15c458a81470012003c91681ec801f005422a8fb5005a00942b88b15028e10440fe83670012004c37e914107b2044c3d3847104de11643b88cb4801315a4004805d001e46d4733811f0e8e1d547da89bd23820094421400f9f6a045c0c783770c0e002402e8fb5002a1154265855f005a004c2e883610dfa42a4179874700aa047c691832d080245243834009801201742a190a8801301747da801508aa132c2af842f004a00b42e881db0a021d0c00891b51cce0e44432903d21521e4482181ab036e08b4007900506f60db42b48c871d421e7c00483cd1e5d)))) (q (q (q (ReplayFast.packedGroup 6 0xda4287832f000217440d0936d027e00ac00c90bb0596175409285d30b7a16ec2e8860d0aba15cc13a8277013a08440a781cc8363174c2de85bb0ba216a48a141998c1e175453b826081672f3c60b860f0baa18341c481570332009407e80b2827f305c307860d179e0e240ab8021004904e660885d1058e183c2ea8157027e2fbc0cc81390165063e09f815700422fba044c5d30ba206c201ec6bf031d00060008359007a00042de92a4807b00f4000854b08aa16fc2ad80890caa0df4892838905e6095c1378c1d17fa3064128819306e60de460d8c1f01be07b2137c0db02a2302c60383d104a206249d6817a84af00042df865506fa152c5e08bc517aa2f440c3825106e60de45e98bd701c607b209fc5d30baa055c0a88beb0e522ffa044c089055e00f415382f6820b174c2e881db0b6102262e9810503b60224696803d0ba217541638c2710be0114504849d18ca0df412b41058c1e17442ea813f058e00d41be8104827f04fc06585d1058e095e5e78c170c1e18340ab8151004a19dc602413f807a09c4135931b0ba20b1c5e782f7182e42740a88c04827b183c2e985d10baa1834092813e8113159c000403d827a00f404482750c1a00042de82570f0e11ec8c1413d807a000430785bd0c1a167465b91828113174416185d303b60eb4613403d8b7617042e8803d04ae0954580403d8112000493c8787243e152c22a85d10baa0d64165933d2686305c6318c6107862be40a8835118be301435b813d0c7a3c4401e92f88003174c2e880010ae5093e2ea882883a3174c3d240498b26012203ccbab0b122eb2024c58b175d000600080ed00f209d430785d30b7617442ea85bf0b520ddc0ed837d06da121438e81050d1a0b2c95484210092073629d885f23464b7a09fc87700490006000808984ea174c0ed83ad254500062e885d304ea076c03c85a104be16ec2e0826f0002217c5e38c23184e01841798c11057a30a40ae824d186611bc61a81d12625000613a80790ba6076c2d0825f08420e540008bc718464c4c613806101be0bcc6088c29049e0a2a000c27500f209bc96e829500f21274000813f000a0bac044413f84ea174c24e829500f216ec2e082f3057a04fc0448c13188a16a423784a718860734623408984ea174c21082030072093c8f5867b1fba1afc31884550c1e18342d4808906d63aa4890835718f500062e9827508420e542d08bc9179e019417985a9178a2f445eb80e30ca60934000428b83120002137c5d10ba6076c1638bcf184e001442f8203008a253a03cc07904de09540fe81f9229e00ac253825504ea170488280a3266e4ac213dc2a717f901e603c90ee84df095412ec5d503fa07e400d802b04ba0a9c093879484bb1754093810480fb126c26a807c84971c5c124c41725c508ae2a5879a8453105c26a83b32029035e06b826284470cf448d421f817a03042784201a18a08ea0ffcabb03fe17445b9821f04022dac48a817f15fa16245ba87cd164e2d640df89f6843f03140ffc1ff16d608062b6834483ff14ec7e487390e0a268c0e7916916e507565d18aad0ac62aac0fb8ab31f921ce438281d5155d05ce0b982e083ef2e8c2b48aac83ab45a40e7896c838f19cc0ea81c683eb493c94441738d4e05ca000c001212d07b60008de483cf000469741e18002330a031c00100c50746000824a8383000468d41bb80023f620dcc0010c31063e000864e8163000405841838002191a0bdc0011ffd05ce000864c82e300040f04105820a319209dd1fb03f104c66778cbe82430c840e78622822f003c160410f921a2fda085d11f0baa0f2a082c90d17e902ce9828124813f1edc2b9409b87b23f1204ac0c905ce05ac30f817b02fa1f4c89c82d68103131c8b38437076214dc272840f1ba501fe19090d925c901f63e581050df6439a035c1cf00dd0006000806b0bfe1764000406b812a1ce438a806b01363c9c39c86ef000201f4040809f00fe02cc022810b10b502ce88282e30ff20be203fc7390dde1c54000807f0166011203fc07d00fe216c4429201101a3d3c2d9915e8167027c38a90d725761ef204fc7150dde000403e8081013e435c431814f21924804417409f800201f4040885b21922094900809f0141026e39c87150ada020403f88990aee147c953406b8b121ce4377809b00d621d204dc6ef2495025604a87fb0b121fda04ac09b016602543f840b383921d8c00080f90a8a1e7204dc7f7013615b43f8409ba2d2438486b4095839e1dea035c07d0102218c86484c1097a20bc42484d10fd90006000806b0ec5000603587ff00d602cc000407b8be2200a000c79d10f6043c000809b00f601fc97d8095020e35a41c7809b00f6000c03f83d51ace06046a384fb099604641c24107859e05e204ac09b021e4bec1c5807b0002000c2e88317241e0e441c78107062a032c505830f02f2045c16885dd0bda1da40ff809502322cba08bc07b00fe35a430a8d62821f026c03d80010006020403f8d65057e0b3c6bb8d510c2a35f4274808100f6052c0ac8d3b08de35ea000c10f01360afc0b98000821f026c1c780cb07ba0e44187810f02fa132c950410f82e64c9c08b8121021d042e86488248137026c03e808102161e442b58131101a202440390f30de61c6486b881282631fc403e808100f604c442b83852192) (ReplayFast.packedGroup 6 0x96012802d178e0814611402d840e0772012c001179a30941018c38802702742a580130016001c000806f0b462f346128c3926323ce43188fdd2375004e005800700022f5c6218c5918624c6410283b723cd002e2e985d1001615ca008c0010ba618340da802c8017004c00385d30ab6002c0ed801117ae2f1c2d182b7147100462ad800b0026001c00885d303b6152c1b980250b4616ec2e885bf00de081c6138c33008e1214027c2a7058d011e2e885d51425009663d8c31048a081c01c81330c6218dc35a86911b22035c63f830917d100462e9855b0016076c009854b000e004402f8c7a8023000400393190a9609142d1806f040e30b40088c2a8017004c2a580070002174c2e8860d0b7e002c5eb85a3179e011c0128373178e08d45ec806b196e2ecc153864b02cd011e5eb85a3048a2f540728bd3002307c47f286bc8017004c00385d300c2002c63d85a300de081c6308c2d004a004480e804f18e22f9c6358c0b073a064c0e0400b8026152c003804700be000400393190026152c2e985a300de081c0318c2718be00440058be280c7174416385a30ba60a8c153806317fe3024008800b17b9018e12285d300c630a463480111ece2f92031c24500c2064c30a81c103ce07b43138c79072a0bf49778c7280bf000498c85d118ea09140f68c63058e0a8c1538c6d03263032023c0010c1a009411d82350612011c6188c7f007237dc0994047996e09142d1806f040e30bc613862700be0a9c614819317fd004e2a580070002183462c8bcd0ab6037c62a801300c62f840478235196e313c02f82a718a2300c128819303da189c0238c52811f0004003854b179a156c62a8c5900c62f8406f8013184a0f1c2e985d10696217c0a78c4f072a023c629830918ae41147c686b7189240040e1408f80c2037c00085d103e23fec36a82c707da0a8c153859118a2300c0c9817a80c7000462c80df0026309401c860f0ba61744306808b04760d2c42f814f072a0ef41b98c5b011e18fc24b80a4802700042e985d1004a41a40088c530066004c5f040478612315a012c05b20d1001e1bc80250ba617440038c3306ce05342b94007816600940cb836706de011c00381490c621ad47ee813d0002018c62a8c3918a60bfc10180ae80c7081c8f3813f01ea30fa003c02500c602cc0cb836706de011c00381bd1fc2057460b4007800e18c40a4c18f02ba000460a8133840e04ca003c36f0d6a04f40038c4b01ea313209ecc2d185603d617f813c800f1ad40308001035e001c62a8c5305fe0d3c0dc845508b603d460182af0291001e10380dd047e001c03b41978a960272059c5d30b7a16ec2e89143004a2f1c03180010ba61744306819707fa2f3c02f82a3046a02cc161419780c617442e98573004a2f1c5ec85bf003216343259029179d04fe0008c5523ce3102031c379013a152c012836700c62f1c6168c3306de011c61582ff027e063e0008c250ba23cac6118155184e0b1c1538bfe82a3065c1e7803d0d49018e0a8809d06ce2f541b78bd305fe019c5e8854b07a20d347fd8001179a063c0318bc4831f06245e2415186ce000401c815118aa31ac10380dd00ee18dc3488fd7183905461b7803900c202741b3814d000205446348c53040e037403b863107a2078460d415182a200040ae8c1482a30bfc01c854b040e037409f8076829b152c0008bd918b631f41b78039040e037463b807705fe04fe31886b5027b0f441a640af835a02ba09cd29b16a502762e985d10ae5011e04e8bd3008e2f1a012c3670049013e00085d30c1a06d41538cb7005b22240ed4025804a00042e985bd0b7617442b982c7059600b42ae40258ba616f42dd85d1179e15cc1b3837918ca1574307860d009e056c01240b5933a0c844c640b38842217a04ec03b007230aa027c05720d1010e637805f18c900662e985d10baa123c94681cf06b62dc2000c60f0baa00642f48019009e0004021809d178e304409c818e813b006400080b3013a02d409e409d803217442e980b310be000404e8001027b04f42e885d5039e26744d4898d0232105423589ca827b174c2e885d516e22d2491d86d90dda1a1c3cc40b38002013c2e880430596053c05980b5013a04f409f40b58ba2175424580b503d504fe2ec85d30baa21644ca413d8bb24b748cd89fc8167174402780430596053c0008fc90e721b6c2ea85d3039e2c9404e92dd02323e9c510409d87e621146108bd90332054460740438002010a027c60f0baa4ba45af4043816604fa00cc019029a1754092800104be174c2dd85c10ba2027409e829505960bcc15e8a770362468c7e4873f0c56013c5e28bd117922f0c0c4824d00ca28745e581d10da62f1c90a804304ea08841238bbd0ce21692027c60f0c1a013a0d8c0010c1e17442ea8bbf06fa0dec7a08bfa829b175409285d1013a04f4153814d23462fb45df8beb06fa054c5fd414d83c61754092825f0c1e18347e4873f0cfe0834266804f177d04f62ea81250c1e17443068025179e468c027c0ed20ca419c027837b077a028204ec5d1058e04f200cc0190baa049430785d10c1a02745f6802502a20b1c1538bea813b174c2e885d510ee05340ab827b182d006603885d5024a00042e8809d003212d40f58c2102ae2fea04ec5bb0b8217446cd86c30595006630781b10a26)) (q (ReplayFast.packedGroup 6 0x2c255800c8017004c2b7800b002612cc006c00f0079002e0008013007e003c258848b006a0064005800d14f229c453384d7238a046436d90fb13ae1bec16d817f09fe437c52d83e714fd0036009803f001e12c4245803500320a040068b210232465c4cf400d800217941408013001e122c005800d09ae138c2708b2f026a48ec08c8415109e1b6432b86a102fe18940af81611f4a0a74581851d0a2e036c16e829302e100362748013001e04d4304800c807f00d4274801300162ad45618a4d09ae125409a8f9d03ee132c258855f1c9d00d60098035007b15c4565858b0ad22b1a01ac18d002500660098ac516ae003c25984b116fe2cc4965818d14f5004e01a859300262b1c2b38018806b004c564401980262b2c00985891591004e0098019261a004c00c80450016021488282e32512086410b816d02d6026495c814e803300d400c803d0ada289a01ec901003300642c4858b0ac62e3a00cc001002615b4005854501f207242c085d9148e2e1471c8019166900d6000800b006a131c01e8b890b1247745c5403d807a000400580131ff2108201ac035007b2e2c2c48b88806b00045bf80130bb2002c7fc87cd029e2cc40e4801989320464300401380322e343998035172a43945408a2900322e340098b0b00161e4459b92230e1a1a7401bc119166500d65ca90e514521cb4566402d8762009621b8095209500662b68b970b122e5200ac2e301460bdc17c8283220a4a246d488a102da033c4e740138002002c0bf922b171900460008f52801b3c3c719400b91d600340058925002224740098569123d004e46d85e5050222c493f81cf03d248bc381870d0d3e1a743ae829c8023003c46d88b10ac2247c304822a8017002c490400d91d6063449089250017002c48e89210bb2146483588b08017164c2b1891e800f05a400640018002183430780070baa00d400585ab0022004c24585bb0ba216fc1b684851426243401f4011800e16f41b685bb0ba2174c000860d06f616ac2b9855d1a560044009848b0c1e419c1de823b0696005421082a70209004e000860d00262cb400340138026001c2e985bd0b7617441be836d0ae615740278c648027001c000860d165a004c0008c5b048a303c00385d30b7a16ec2e8860d06da0ddc1bd8c7d18ee320c2d180e50ae601bc2a5855d03da34ac0c98c330086073c11a8a3880270df4003401186ee001a005c37b000f004c005802d000e00042dd85d10c1a16fc2d58379090a00640008bcf189e16ec005802d0b7e001c000860d0b560de42428013002200dc01e80048027170400982d48017009400540138026067400380010c1a16ac2048f61002500f61e88782806f00b463e810f20523182008c011000e002c01685bb0b7e009401b856703f600ac3d9403786f2002a012c0070812004c1ec85c108310046003800b0812004c2b38379002244cc064825c8023000430680070ace453c008823500160de4204802d0b7616fc24282a718ca093c0824019854a0b1a009c00b06f2002c0038409002600042dd85d10baa16fc016847f004a00dc2b3836f091e006401e80470c2a3142023c06101ba08140238c41187e30f41218150808f00048a780111d4a30ac6148151185900f60008c5d186a0814623914f002100de64280250c2a31ba012c5bf0b7600b423f800b000e0fe4204840d004a004c0308001006e011c6428c5b18fa0f4c06e824500b6303c22e8195007a421202dc2a50111011e2ea85d110360bb42a082c2806f16fc2dd802d08fe001c0058025002600dc20480010ba217541b7848f0032314c1028c2b203a30fa01bc36f18ed00b61b3800a804b002c0038c67004a305c204837918ca13e41b38c6518ce16ec2df8c6108fe115c55b402580020bea009c00b000e16ec2df8025005a2f642418012805b002c00385d10baa1944012800b06ca480a012c00b004a0de45ec40258002001c2e885d50c1a24345df80fd2606447c11d84091061004e2e885d5081207aa005c007000218342d540078016001c000809d0a96004c012802d179a312461c93191fea3f7431880010ba6175479c8077184a00cc01b922d024e2fca016c025002602740058007005a011c00093190c1a174c0ed88890356006c916806f0a96175402d8077006e049c01f405b8c6218dc7ee869123b6098c11f8c36808f00940378007008d0096009809d0016001c012805b00be2f5c5e48bcf17960904072854b0ba20b1c14a868b0cea1a3c2d1826680bf174c2ea82050e522fc40ab8c1280b7004c000800b004a02740038c59179a312461c8c4f00be314c1b9805a80bf152c00085d100be31540f886bd1fa20b1c14a868a80bf00041b4805b98b600042e985d502b61ca45f94013800e00042e88013036e409485d803300b6015c02f8c59179a2f846298bf3263242041ce832b18aa056c1b48c5a80bf017c00981b72176016c812800b000e01ac1028c4317be018c61f406b800e004c81281b72176016c5eb8bbd17a6018e840839d0c861b5c77a405f8026409400381b72176016c02b803300de017c02385a301a62fa202fc00118b22f345f08c5306060642009c00b004a004a016c00b004a01bc003802d008f168c5eb402d801600940378007005a168c621402d813a002c012806f005a00e42a58ea323cd00b600385a31861) (ReplayFast.packedGroup 6 0x2e6c2c98567173100a6014856d0ac60872014c069001603547d987410dfe1ce437786db002200a44c28789008a13d426a85271f8e1d2c92883e507d20624128806f0162198430e87cd1329035624f80448053011427a801101aa3ecc39c87410db61bbc37f88b5026e002c114802881ab011400884990051011606a856d00de011438940d5808a01a600888b4808b004402289730022011403480b5084227042c4806100dd011603480450ada035400ad167016a005206ac56d00de16244bb40ab88ea41e2034c011136a26e42b68354808b01b40088045136a22d405a894e808b0114453853103950116036856d00de3fa405a8589137100a6021899480233f2439c8705002201a405081c90a7a0c6c01480450016108c2e68413055a044471a8223074d01a67e48739005202ac26580d501ea0ab408880690462060207ac1c902be01142e680291f92002c211814102650356854802880d30114014842309963f2439c86ef0e0a002c20991690a7a0c6c15681111c6a057c0998ad309a647ba022c337005202ac00b801101ee02840a8816101ea047408f85d9008a002c034828d0266146406a415181ea00a400880f7014205847e487390e0a2ddc18d91990f9103de0e480f59f921ce4382853d063600a48b48161055a202c47940699f921cdc14680690bb6145c55e8625083a002a034c0f515c101160148045015601a407b80110a6a053c20d81de808b01a40228011029e06dc88240f79f921ce43828011014207248b488fc80d301a42c48011153d01a6008806901423f240e487390e0a45a454f80290156004403480f7014207247e487390e0a45a458d8f55002e4a240058aff262a2c3a034c029002202ac0348aa109760112034c0290f2202aa014c33700220544014816100d22a7c2c48aa082c30044055814f02c2089c88241618156441411287f903e9057e008814e805300a4008815115ea1624579402982a23f2439c871500522d4428c800b22be083c8828ab08053002c0148589256500a60af828301563f2439c87050a6a14e42d983a709aa0e1c01481d482bf00447e487390e0a02840e49169121105467e487390e0a057c0e48151002205842958fc90e721c148b48a9e82c305447e487390e0a057c0e49169155d057e0558011014202cc00881510bb214d40ea8f9300d241ac28c8a9e82a300440a781511f921ce40e4870521fe3f2439c8705039245a42b38b4a82a307247e4873902320ab2008c0ab013a010c0a8815f002202aa0afc15f048e1624808415f9f921ce415681cf11663f2439c82ad039e22bc7e487390db633f4005415181560ffc7e487390e0a167c479413989321f2a055c139015614d421080cf119d04e609c8fc90e721c148b485930ace254209cc1390b1202ac02287bf002a233a09ccfc90e721c1415b9169148502ae45f81390bb227947e487390e0a07144f88519233245a421880aa8273002c7e485350bf61ce438281390636338c4f78567069504e609c8d6e829b047c5bb41398fde279c1928140820f2a642c48a96820b041c11b40b580e600a204dd00916f500a6263802920ce1f8485b8d8500961532014c09b05f202d406282fb0022459c0d18105029e04e41ec8028820b131c0824139816a1b7406284c701360be40d18f4100be134400882db02921c040a68d0d02720c842c48b1c829b04e443891350e9e185c5bd4029881600a205ac09b018a0be417d91671f72102c1fb802980520b1a04dc26b04e2459c2638019045e05f405a843701360ec205ac4c7003208bc11680c50022129c2568689016a05340a840b5a16e1f842238329016a33c20a8c0c5058d02d60e4814f0292073c05a4149926a057c51d8b9f00160544004814916920ebc08c8eb11f5d054651d8bb102a224d4030929c82a31a1c5b88151173e2b7c69887990dea1d4c80382db21bd05460a8893482bf28ec0a8c4c700be34c20a6c4c7097200620a4cb4900fa24d209fc4ab001d036626a800a801b003406c8b47002e2dbc0218b13027e2ecc7e487390dde4a64005413f831a2b7206cc00d0cde0214257856f008604fc32e800b05063f2439d80d90b260e0c58c40d980161d44936400d975e2d442b780d916f22eec7e48283001904fe0428283038e443a09ec00f117d04ce55e8133027a164c2b281fe827b2af42c48abe82672b0409e8133157104f62b181ff0b262af2099c5fb157a2b047e487390e0a04cc8b44135893604643314133839e25ba000c001199d049e00081b2821f00042fa41058002119207ac00107710396000843e81bf0004143401f8002007a06dc0010725035e0008fa081a700048d540cf800205fa059c001056102be00082a8814b0004716409d80023d6a04cc0010eb1023e0008866811300045b0406b8002291a031c001261501860008ff880bf00048ee405b80024522023c0011ee9010e02384b1001e010c16080470962010c02d83332112136c447811f246e024c7b4818480b7011c258800f215a160c45f404f80021cf2023c001008e1cf45918047808642b42bf8583008e0cdc4654047a15a160c46940439ba21324023800109921f8c021829b009e09941a5404f808615ca023c57b0031010e33c829b1add00fe0108143084e114201ec119006b09a430040198002184a009c87f119d00360a0800b8026))) (q (q (ReplayFast.packedGroup 6 0x25c6b74037806a0cbc9424035802e001e00380f0802b005c0784007806a00540034025806e1432003c0070236071424580a100d6161426383b10102009201bc53709e5005600380148027001c0098035098e02540358007008a15e408d81c50916021c21b4035800e028a014c0a1000f001c05980b5005100b618a8390800f002c027800701f2046c014802d0cb200d43c88037070601e201bc2d7041e46fc28c90cb00ba092c0ea402d8052013c02f8007007a00b401b928901ed00b6039838309aa03e408d85190bca00b42db827f231e0b5437a82db0ea63eb2003c09d000e017c01e4007813a03e408d806900521464027802909aa001c2f282810b1200b60398383214a02ac20b809b001200b2034c0f9023601fc03e86f30e3201a404e80f480d301a488240f580be03da03ec07f02ca01f4014407f813a013c03f409d82ca196404e80790cb200d407c811b0052146403e86f10de61c648af820f05a61e4414180f50492017203ec38321e648cc972807d00120e1205ac589016902c62b680b081f303e42b6854b016103e62b180f881d303ec78c406980d200a200cc2fb003203a4117823c820b38bc0a58e8281f73c7c25b8e52816b03dc05a806c81ab12c400740ab8bc6208a048c0590121025e22a821a8117108c18540878a6e103c162407f80e6017e2c48028806b00d409a86590f9a027a01ac6590afa00d406a82350472022c13684df010e00a42b6811b00be002c07d8107012e02ac177909302ca03d403c838300fd02ae17885b90b961e3427683070631017e32c809f026a00d416d856d0052046c28c80ab05b203540ba805e815709fc14180aa81ab196404381c9005215b408d800b01aa059407a8079082e1b1a06ac659013e00d416c80d5012e2d8a06ac56d0512077a055c00b01aa02ac44e8832810f02740834035820a021c11082cf0cb215b408d810702fa05e42658111006a01e409081d4820b0b3c3ef8106810f15b410c857d020e021c11281df00ae0412043c567229e03e432c856d0236096c043813705de0b0c0028035039e28bc1b687f4826f29942be85aa826b15f403581078cb2027a034c519041e457a014c02900d1001e00381068237001c0a44115800e1cc207cc0070a7503de0038aea81eb001c55940f1800e234a06ac0070e3502c6003865c8157001c20240a1800e27d204fc00711ed026e0038b7c80fb001c5b44079800e2a8a039c007163d01b6003893e80d3001c574405d800e2962022c0070f8d00f60038ba8806f001c54c4035800e25ea016c00716a900a60038037163a002c014802d016a2e9c92b8035007a2eec1f3813516a600242a38b7a807b001c01b8b1d005200b405a87cd0ada2d4c0a481190242272a01bc029013a00b201ac007127a001c54b928902ca0b8c0058029016a222c5d38bbb006a00245a9813500fa0f9c58e4035800e002c5dd889b16f6026c32f81a7034a163c2c88172805b001c49e4029800e291200ac007110648ac0a44013800e250a008c04900f1003665b81fb0fa24b82003c00d0ac60034003802d0996004499080a2800f017400a800d005a151407c81c9002215b47e487390d2e004c003803d00522ccc1fa8034805300440038013001a00542b68fc9005a151407c81c9005200f401b87370d3e1cfc33f87390bb20a3c08d8115008a1cbc290852300d22a5444b81e91f46166c104820b05be0b7406e81ba80d300440038013001a00542b68fc9005a151407c81c9007a162c01bc7390d2e00dc548403d9f921ce42c48d1d093200f2022c417001500b6006856d005a16247f9402d801a15b493d40158022028c016843a802700342b68e94800f003401685631d2a0054882828322ee0b8c9448007005a0044006914f002601142e187d680271a8c0928fc90e7207240db801303ae01a4078883880d3059c01a40458bf6027c0504007801a0044016800700d2158c02240698a8a03e40e485631f921ce401e8e9480c307fc2c9858b16f1001e0168011001a17ec2b1800680bb158c00640459b0e162c6c94015802a00b62b6800c802b00440068015005a107c71c806d1f92075400585630506201456988050b262b42016c00d0ac63faa00acd6f002300342b68011087600342c0856d0022002c70d929724e100460068073002a00440069287002a16240084015801a15fc0354011801a15b42638011265e12b401689f28023002c00680f91f921ce43778a0f13fe290c9728165015500360068015002224c200ac015001a00442c992b6802b00342c4801112650036008804500c23f2439c86ef00ba0054058928902ca002c06a806922b2162400640d59f921ce43778011173643448ac8b6d00122d12058c04500c2017400a80a280bb01842fd805d016a10841fe82c71e063ee202ec0a300223f243a086ff0e72011402e8baf1736002c26a80b1168a010c00483488163004424c8139063901760058011008a0174034c589173901760088fc90e72018402292550b120b6c02e80b1029e2c4c03481df248e17342978b468163004409c8043168d0186022801102c5011602284c700be0184008842113d901160518045016201b4139800b00da17ec10a92548163028c02280611f920a0c00580698e76004426a81410ea24c5c034800915f60e0c5b64069968a0e0c57740458022) (ReplayFast.packedGroup 6 0x19e0078a5680cb003c4b840558c12001a028c60b000d011e0078a4e8073003c56a4001800e0174036903d19ae181c2b480910002001c2b4914f0466014497b92a1027500ce0038033000601b430485710ad200e403a8047054e0154007807104f2095405781f91a4600bc97b837f00120d7202acf0502aa3892023c00700da1824023403b824e022c04c4039800e003c01c82030ad215c40198feb000e003c2b785a50e4a0ab44134039800e15bc2b8803300de00e48c9800f055a25ca01cc00f00da00e40d6803b0cd219ac7ee863300ee029c801403b835a00e40e9803b000e003c0368609003a00242b8806f0ad200cc2d287250e461c1414689750266179c23389768077001c2b8806f006601fc2d287250186003c95780cf12d500ce0038033040a0252019c007000600cc258856f007640f4023403b8066000c04b82071d3e001c2b4806d0c0e12c476480550076026202ac00700da12c400480710116049c15387a6808f0154775403786ba03340fc4033800e00cc01b8047012901560ae8e6e808f001c03682071d3e18242b48ec903f600ee15381551c1100de97b80028067000c003856f0e51000e003806d0c1215bc2b48093013602746e580671bce00dc01d8ca101ba14040ef803300a6015400183db008e08146e0914f02462222023d11b00ed00ee0038037013615bc6924037800e019c6f3809d1b96026c03687ab0c0e011c0da81b71b82371c032803b19420db41bb935f1bc6377c6ce8ded0d4a03840c583cf006d00ee003809b036e371c0da8dc1035600bc00d80671bce02746e5856f0102081401d8ddf06860e541d580030eee1b3c80c8f5c8077081412080dd007607ba033c00700ce01e46504067800e026c2b7804d03be0db46f183c900ce400404d81ab036e426c6e34067813a372c04d8d2b1b8209040368d9d01c20db46f1806706ee377c35b8183210a061c0c484551b1a376c15287a0813b026c04e906519410276003807980f21eaa04dcdb1012e001c2b885690ade013a04bc007012b003c2b8806f0ad2162c4ba4093801e001c2b781db075a36c2048c00f039e27b2043c00f1155020600384b1003a114c1bb8ca1000e12c403c8dea80ff003c0ea407d8956001a03cc15d02b6367203ac00f058201b6003800f00da33d42b88e8302ba055c51b8f1d1baa12c425580fd0856447c98180211e163ae46b987651df6081c15d406d9d0601b478e815302b238bc6ea80fd1a4e0024508406d800e01b48338375096212ac03a81051baa012c50892a1024a3da407f91550176024c643807d001501d6003800f095612c48338d2714ee37540bc8cc480db001c259800723023c74365806d1baa217471781531d0501b60ac8e82806b00bc01a405b80b6042c119403589da031a011c00f117d007e00782c0803323d4007c007001e1824003818d00620064036801f22ea13341158602803f001c011818d003d008e003801900da003c096837d0159007e00c806d024a007c22a87a2803f001c09f801900ea001c09f80310b1607fa00cc03500d6007c00c817c803f001c2b7800f0c0a15a409f82f7004601e40cf801e809f073c0084023800e04fc062800b09d2003c1bc837306d20bdc21581770046001c09f80c509d2003c1b9837d0ade01b403f812919e213ec07187e7078a0e148c68667064237fa014c0290a2a33e201ac0070ad204fc17b806d001e0b3416780810c0a15bc02781750a0200d406b404f800e003c04082fb06f20da417b819b0e8e16bc09f80c500da13a4027806b003206041f092a10721020600380c50145013e00380c5009d01fe1be8379000e1c843048a3680fb0e340744079800e1b04007407389ba1354488406d81aa001a035c571000d01a678a815d1d01017e35589e6803b001c2b8856f099613240048611001e007430585c50be201ac01e8377030a05140a3922d016e1d94100401d800e007426484cb216a15c42b78611001e01ac3ed86b306a63d1200ec0070ae2132c02f8443003a04f202fc007001201b48d8856900be01a41ae405f800e01b42618571099200241bf8b1500bd01b6003800f099615c4220801d117d01ae00384cb027901a6065805f86be1e5200ec0070ade0074018c569000d0076003800f0992007401e86111042017c2f8810f065a037c018405f822e001a01ec44b0256192422791b5003a00f4003805d01d618440078057015101762b7800680af16a4676403d800e46d400e803d0ade00540ef4045800e003c47a858b11e100f60038649236a113c0048569008a10e485a80bb007901160038571089615a43088649236a007470f844f0012003c3da8253243e09e401ec37f04b20d7200ec0070012003c00e88730c2215a419d844f0096015c02887b5047215c4129903704f220da01bcffb1a3100a66ec80210251004e0648fb6800f017c01480130cb215b400340138052004c03640298052027a01ac10d085900ae26e81fe802b00ac0804009801200d400a8006806b0054004847701e1005e68584b71a2100562528097002a0b047e14015806a15bc00b8115006a00548b58091023a459c1984015806a0054308932e802b108c00b85f7006a005401b85490a5202c401a4037808e076200ac03508460d040a68014806b005c01b84cb006a129404b88be806f005c01b8035094a)) (q (ReplayFast.packedGroup 6 0x4640904003804200c403c4001800a021400180230032007400084530676113419a8007000a00c400f8f64800f0054001c0050032007400084530676113401890a92522060400f800d04623fc2000c00f00ba000422280a500320ddc03580310012001400180130f4e00440e7821c800300c400c801d0012112c00090a9023e00143a38003003e0cd416d800d1f0e0594005806b00624024003400d80d6010c02e8f650b09000600c801d0896109c81980010b9a003c035804300620024002859701e60dfc00680c905de2c540fc86930579003600c801d01e60dfc03580430062002401f802500ae10440fc874d010d000600c801d08961094088806b00620174004836d06ce0d7400080cb01aa00fc00b90c1006e003200bc5970036006400e800908961094018835d019600fc1b3804307160db4213806b004e0fbc26c8016804f02ec0608027232100862c9858b00d60202003c00900c1000e0038002803f101c001401980aa000a009c2a50005003e0508004801b1d340778130800b007c001c003015200c4001807d000a0284001800d0a6a027400780130a021d0c91682b3223e17340478d9a802700340078003013a0014050837d02de366c19492f70112004c9818c8f01ca02ba007c02114ee006400280a100d6000c006853500de0df40148143017a067c063802b01ca28bc00780a502f100ae014814301920014001809d0142036c98781f8801f0014050800f145e0ad4029850480530014050800d0a6a042406f402189d2162c0df800306f201b403580030b463bfc1be80c70051006603580190b1602b2009c53500f5003602e807900d60122002c0310026000c03e809d004200ac04a807f1f3a000c24580710bce48ec36c800d0dca00142a783468043004c010802b81360194023800d07d50086001807d09ae0252009c0a90007004c001806b016a1664001c0c5004202ac001910d27660512010c0ab10a6000a00bc0210b16162404c400f945e01742804003830a01ac00180c701aa03b406b846d05a6171c028400380060dec01790670f6a144a001d067002600b4002806b005602ac1b6800f06f601b400b8d27221a05e400584e901c201cc00140178156005c055800f0cca116c04a402f809a3da41bb80510b8a00f4026805d00d6004c073873516be0112016c013005a031404181fb0fa2006c01a402d818a004c296402b80de019c0f4807680432c6c2c98b18802f005c036837b00d233ca00bcef90b46003c00b84fd1d01005e0358038801f003c009c09f00a1003e035800f1e42321c009808b002e203c03b85930101005e6438013043e44cc43781a1018607f40f280b0801f06fc268800f025e414406287d0801f1344062800f002e02dc828401786c23c4c4518f1b06ba01741b3836d0a0201b467b8f8f0b160f5a007c1fb03fa00bc684400389fa3a1a000c0010006002404e8043003a003c7bd900d20ce144c05d80210056111421284eb071a005c01681531d1a3a2422d845f12fd00b60598f331afe3cf479b845d073625fa015c021013a0074001800f0a2600047bd800908960d8c643802b1e663cf422e80948057054c7468e9708b603644d0402180da000c0078f7b20ce034405d809d003a144c00090910012349c025900d1f0201747258e251a7a021c08e8401014e00bc00b8e43004218fc7fd802b011e016c03d8e088057002422284eb1c7a1a947264021a0e238240528445011a010471e401786da003e02180330006003c00b8cb2801f00cc01040018066000c00780010086005c65980218056331a00bc00900da217407e82a1004229dc9b680a7019632e4005801701a60e32015c09d02a6343a000c00f013a007402180090002000c02e806d1ef63e048068d272122007c053851301760a1401d90c1014a06dc005802d09d600c4031802b1cf639bc6fd8e971d1e3a341098e728057013c01583df02a61ba2027cf3d02a6393201dc00100da000c053801f001e0024693809d003a424414282bd20ce144c0258f810076027400e817d059e08cc051403b813a0074081400f80060174036804f1f02049450890670e52029c07e88010f6a131c007803a809f000c019805d00d600c4394804f19ad00ee39480dd0226024403680551d91003e03e836d10390006001806d0002012c848800f024a007c95092f70546155a007c06d000600047bd9067017640347c0805d207a002404e801d1a4e144c03a80a1053e0a8c018914f00c608cc275800f0c2a01ec7654001800600cc02e806d207a0004004805f014e00c401d806d1ab6453c019809d1a1e010c0048003054e32cc07180bf017203340f980631a0a0dfc22d805901ba100415c823281c701b4151914f25c207e202fc001013a343c036805f054e32cc0a98cc680bf00c49184001800200c412a92f703f1003e007805e80af003c02b40e1801e23b203dc00f0759001e03d800681bb003c4f340d7801e16e206ac00f04f1031e0078764818b1b2c00340c38352001a05bc00f1d4d02d600789f281672a9400340b1801e3db2057ca0b000d02b600788f08157454c00340a98966001a053c607000d02862f88006813f17b4003409d8962001a04dc00f15a102660078ae0812b003c0994093801e2a72045c00f04f902060078ae680f3003c56c4077801e2b8a038c00f14a5) (ReplayFast.packedGroup 0 0x2e80030002008401880cf01590006001800100fe008401880970126))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29357 : (runProg 6 (evenMask 217) (s29357,get4 s29357 0) p29357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h55 h63 h64 h76 h80 h84 h90 h93 h100 h109 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s29357 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4513,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z971,(R Z5266 u22 22),Z971,Z971⟩,⟨(R u100 Z2069 100),Z6182,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7202,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4674,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5486 u109 109),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2237,Z6658,Z2237,Z2237⟩,⟨Z3515,(R (R Z7446 u28 28) u80 80),Z3515,Z3515⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5013 u14 14) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1666 1),Z5723,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6859,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3763,Z7709,Z3763,Z3763⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5140 u84 84) u109 109),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1871,(R Z5818 u109 109),Z1871,Z1871⟩,⟨(R u126 Z2816 126),Z7031,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4147 u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4564,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1105,(R (R Z5286 u22 22) u109 109),Z1105,Z1105⟩,⟨(R u57 Z2099 57),(R Z6334 u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3322,Z7240,Z3322,Z3322⟩⟩,⟨⟨Z296,(R Z4716 u117 117),Z296,Z296⟩,⟨Z1370,(R Z5605 u32 32),Z1370,Z1370⟩,⟨Z2269,Z6743,Z2269,Z2269⟩,⟨Z3574,Z7497,Z3574,Z3574⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z5032 u14 14) u109 109) u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1729,(R Z5753 u109 109),Z1729,Z1729⟩,⟨(R u57 Z2521 57),Z6890,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3825,(R Z7763 u28 28),Z3825,Z3825⟩⟩,⟨⟨(R u71 Z749 71),(R Z5158 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5843 u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2878,(R Z7079 u80 80),Z2878,Z2878⟩,(R Z4211 u22 22)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4598,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1135 7),(R Z5305 u22 22),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2167,Z6422,Z2167,Z2167⟩,⟨Z3378,Z7269,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4926 u14 14) u22 22),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5623 u32 32),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2321 u61 61),(R (R Z6783 u28 28) u80 80),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3661,Z7543,Z3661,Z3661⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z5058 u22 22) u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1758,Z5772,Z1758,Z1758⟩,⟨(R u116 Z2598 116),Z6914,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3863⟩,⟨⟨(R u65 Z853 65),(R (R Z5179 u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1981 7),Z5962,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),Z7102,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4243 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4634 u109 109) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1201,Z5459,Z1201,Z1201⟩,⟨Z2212,(R Z6542 u28 28),Z2212,Z2212⟩,⟨Z3446,(R Z7406 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4962 u14 14) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R Z5643 u32 32) u117 117),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u63 Z2418 63),Z6814,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3713,(R Z7593 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z5095 u84 84),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5796,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u116 Z2694 116),Z6968,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4062 u14 14)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5219 u22 22),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2024 u119 119),Z6058,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7148,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4527,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5271 u22 22),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u100 Z2073 100),Z6202,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u116 Z3117 116),Z7210,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4682,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5491,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2241,Z6723,Z2241,Z2241⟩,⟨Z3524,(R Z7463 u80 80),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5017 u14 14) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1692 65),(R (R Z5728 u109 109) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2485,Z6866,Z2485,Z2485⟩,⟨Z3780,Z7727,Z3780,Z3780⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5144 u84 84) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1898,(R (R Z5824 u109 109) u117 117),Z1898,Z1898⟩,⟨(R u63 (R u55 Z2827 55) 63),Z7042,(R u63 (R u55 Z2827 55) 63),(R u63 (R u55 Z2827 55) 63)⟩,(R Z4165 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4571,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1112,(R (R Z5290 u22 22) u109 109),Z1112,Z1112⟩,⟨(R u121 Z2123 121),Z6366,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3328,Z7245,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4906 u14 14) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1376,(R Z5610 u32 32),Z1376,Z1376⟩,⟨Z2274,Z6750,Z2274,Z2274⟩,⟨Z3613,Z7506,Z3613,Z3613⟩⟩,⟨⟨(R Z491 u90 90),(R Z5037 u14 14),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1734 u36 36),(R Z5757 u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2535 121),Z6894,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3829,Z7800,Z3829,Z3829⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R Z5163 u84 84),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1955,Z5850,Z1955,Z1955⟩,⟨(R u116 Z2923 116),Z7086,(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R (R Z4222 u22 22) u109 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4607 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1143 7),(R Z5433 u32 32),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2180,Z6450,Z2180,Z2180⟩,⟨Z3385,Z7279,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4930 u14 14) u22 22),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5628 u32 32) u109 109) u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2391 126),(R Z6789 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3671,Z7557,Z3671,Z3671⟩⟩,⟨⟨Z545,(R (R Z5064 u22 22) u84 84),Z545,Z545⟩,⟨Z1782,Z5777,Z1782,Z1782⟩,⟨Z2611,(R Z6935 u80 80),Z2611,Z2611⟩,Z3875⟩,⟨⟨Z864,(R (R Z5187 u84 84) u117 117),Z864,Z864⟩,⟨(R u7 Z1990 7),Z5978,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),(R Z7118 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4318 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4642 u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1207 u32 32),Z5467,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2219,Z6570,Z2219,Z2219⟩,⟨Z3488,(R (R Z7413 u28 28) u80 80),Z3488,Z3488⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4982 u14 14) u32 32),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1584,(R (R Z5648 u32 32) u117 117),Z1584,Z1584⟩,⟨(R (R Z2448 u109 109) u127 127),Z6826,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3719,Z7614,Z3719,Z3719⟩⟩,⟨⟨(R Z625 u29 29),(R Z5099 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5800,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6979,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,(R Z4103 u14 14)⟩,⟨⟨Z926,(R (R (R Z5239 u22 22) u32 32) u109 109),Z926,Z926⟩,⟨Z2045,Z6082,Z2045,Z2045⟩,⟨(R u57 Z3033 57),Z7159,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4439 u32 32) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4537 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z5275 u22 22),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2080,(R Z6294 u80 80),Z2080,Z2080⟩,⟨(R u126 Z3207 126),(R Z7217 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z287,Z4699,Z287,Z287⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z5499 u117 117),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R u12 Z2246 12),Z6728,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3550,(R Z7475 u80 80),Z3550,Z3550⟩⟩,⟨⟨Z440,(R Z5022 u14 14),Z440,Z440⟩,⟨(R u65 Z1700 65),(R Z5739 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6875,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3786,(R Z7743 u28 28),Z3786,Z3786⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5149 u84 84) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5829 u109 109),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u63 (R u55 Z2834 55) 63),Z7050,(R u63 (R u55 Z2834 55) 63),(R u63 (R u55 Z2834 55) 63)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4579,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1121,(R Z5295 u22 22),Z1121,Z1121⟩,⟨Z2138,Z6382,Z2138,Z2138⟩,⟨Z3351,(R Z7253 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4913 u14 14) u84 84) u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1387,(R Z5614 u32 32),Z1387,Z1387⟩,⟨(R u100 Z2282 100),Z6757,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3635,Z7518,Z3635,Z3635⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z5043 u14 14) u117 117),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1746,(R Z5762 u109 109),Z1746,Z1746⟩,⟨(R u121 Z2548 121),Z6898,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3837,Z7820,Z3837,Z3837⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5169 u84 84) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1966,(R Z5858 u117 117),Z1966,Z1966⟩,⟨(R u57 Z2941 57),Z7090,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4227 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4611,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u55 (R u7 Z1149 7) 55),(R Z5437 u32 32),(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨Z2187,Z6498,Z2187,Z2187⟩,⟨Z3425,(R Z7322 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z334,(R (R Z4934 u14 14) u22 22),Z334,Z334⟩,⟨(R u93 Z1490 93),(R Z5633 u32 32),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2401,(R Z6796 u28 28),Z2401,Z2401⟩,⟨Z3689,(R Z7578 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z5068 u22 22) u84 84),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1790 u36 36),(R Z5783 u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2637 u52 52),(R Z6940 u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3883⟩,⟨⟨(R u26 Z884 26),(R Z5211 u22 22),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u55 (R u7 Z1996 7) 55),Z5994,(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7129 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4334⟩⟩,⟨⟨⟨Z141,Z4655,Z141,Z141⟩,⟨Z1222,(R Z5473 u109 109),Z1222,Z1222⟩,⟨Z2223,Z6602,Z2223,Z2223⟩,⟨Z3498,(R Z7419 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4986 u14 14) u32 32),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1604 u127 127),Z5712,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2452 u127 127),(R Z6840 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3737,Z7637,Z3737,Z3737⟩⟩,⟨⟨Z683,(R (R Z5120 u32 32) u84 84),Z683,Z683⟩,⟨(R u100 Z1857 100),Z5805,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u116 (R u100 Z2709 100) 116),(R Z6995 u28 28),(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,(R (R Z4122 u22 22) u84 84)⟩,⟨⟨Z943,(R (R (R Z5243 u22 22) u32 32) u117 117),Z943,Z943⟩,⟨(R u100 Z2057 100),Z6118,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z3048 121),(R Z7188 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4447 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4555,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1054 93),(R (R Z5281 u22 22) u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u57 Z2091 57),(R Z6314 u80 80),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3317,Z7223,Z3317,Z3317⟩⟩,⟨⟨Z291,(R Z4711 u117 117),Z291,Z291⟩,⟨(R Z1363 u28 28),Z5506,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2254,Z6735,Z2254,Z2254⟩,⟨Z3568,(R Z7483 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R Z5026 u14 14),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨Z1706,Z5744,Z1706,Z1706⟩,⟨(R u57 Z2512 57),(R Z6886 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3806,(R Z7754 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5153 u84 84) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1928,Z5838,Z1928,Z1928⟩,⟨(R u63 (R u55 Z2840 55) 63),(R Z7069 u80 80),(R u63 (R u55 Z2840 55) 63),(R u63 (R u55 Z2840 55) 63)⟩,(R Z4194 u22 22)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4590 u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1127 u94 94),(R Z5300 u22 22),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6406,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3359,Z7262,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4917 u14 14) u84 84) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1391,(R Z5619 u32 32),Z1391,Z1391⟩,⟨(R (R Z2316 u46 46) u61 61),Z6774,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3645,(R Z7526 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z531,(R Z5048 u14 14),Z531,Z531⟩,⟨(R u100 Z1752 100),Z5768,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6909,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3859,Z7834,Z3859,Z3859⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5174 u84 84) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1974,Z5866,Z1974,Z1974⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7097 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4235 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4626 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1167 71),(R Z5441 u32 32),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2196,Z6514,Z2196,Z2196⟩,⟨Z3437,(R Z7400 u80 80),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z338 7),(R Z4957 u14 14),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5638 u32 32),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2408,Z6802,Z2408,Z2408⟩,⟨Z3707,(R Z7589 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z5089 u32 32) u84 84),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u100 Z1799 100),(R Z5791 u109 109),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u116 Z2648 116),Z6947,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3967⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5215 u22 22),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2012 71),Z6014,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7134 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4343⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4663,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1229 u84 84),(R Z5481 u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2232,Z6618,Z2232,Z2232⟩,⟨Z3505,(R Z7437 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z398 1),(R Z5006 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5717 u109 109),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2461,(R Z6845 u28 28),Z2461,Z2461⟩,⟨Z3758,(R Z7690 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5124 u32 32) u84 84),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5811 u117 117),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u126 Z2809 126),Z7019,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4138 u32 32) u84 84)⟩,⟨⟨(R Z966 u84 84),(R (R Z5260 u22 22) u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 Z2062 100),Z6150,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R Z3069 u127 127),(R Z7195 u80 80),(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R Z4458 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4515,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z973,(R Z5268 u22 22),Z973,Z973⟩,⟨Z2070,Z6190,Z2070,Z2070⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7204,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4675,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5488,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2238,Z6674,Z2238,Z2238⟩,⟨Z3517,(R (R Z7448 u28 28) u80 80),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z422 65),(R Z5014 u14 14),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1672 1),(R Z5725 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6860,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3775,Z7715,Z3775,Z3775⟩⟩,⟨⟨Z705,(R Z5141 u84 84),Z705,Z705⟩,⟨Z1879,(R (R Z5819 u109 109) u117 117),Z1879,Z1879⟩,⟨(R u126 Z2818 126),(R Z7038 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4566,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1106,(R (R Z5287 u22 22) u109 109),Z1106,Z1106⟩,⟨(R u121 Z2112 121),Z6350,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3323,Z7241,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z302 7),Z4722,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1372,(R Z5606 u32 32),Z1372,Z1372⟩,⟨(R u100 Z2270 100),Z6744,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3579,Z7498,Z3579,Z3579⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z5033 u14 14) u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1730,Z5754,Z1730,Z1730⟩,⟨(R u57 Z2522 57),(R Z6891 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3826,Z7778,Z3826,Z3826⟩⟩,⟨⟨(R u71 Z751 71),(R Z5160 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5844,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u55 Z2888 55),Z7082,(R u55 Z2888 55),(R u55 Z2888 55)⟩,(R Z4213 u22 22)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4602,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1137 7),(R (R Z5307 u22 22) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2169,Z6430,Z2169,Z2169⟩,⟨Z3380,Z7273,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4927 u14 14) u22 22),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5625 u32 32) u109 109),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2386 126),(R Z6785 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3663,Z7548,Z3663,Z3663⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R Z5060 u22 22) u32 32) u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1763,Z5774,Z1763,Z1763⟩,⟨(R u116 Z2599 116),Z6926,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3864⟩,⟨⟨(R u65 Z854 65),(R Z5180 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1984 7),Z5966,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),Z7103,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4246 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4635 u109 109) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1203 u22 22) u32 32),Z5461,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2213,(R Z6550 u28 28),Z2213,Z2213⟩,⟨Z3447,(R Z7407 u80 80),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z343 7),(R Z4963 u14 14),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u93 Z1580 93),(R Z5644 u32 32),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u63 Z2420 63),Z6815,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3715,(R Z7594 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z5096 u84 84),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u100 Z1848 100),Z5797,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6973,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,(R (R Z4071 u14 14) u32 32)⟩,⟨⟨Z917,(R Z5220 u22 22),Z917,Z917⟩,⟨Z2030,(R Z6062 u28 28),Z2030,Z2030⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7153,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4530,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5272 u22 22),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u100 Z2074 100),Z6206,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R Z3120 u128 128),Z7211,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z247,Z4683,Z247,Z247⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5492,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2242,Z6725,Z2242,Z2242⟩,⟨Z3525,(R Z7464 u80 80),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z430 65),(R Z5018 u14 14),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1694 65),(R Z5730 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2501 u128 128),Z6869,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3782,(R Z7736 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u7 Z714 7),(R Z5145 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1919 u109 109),(R Z5825 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u63 (R u55 Z2830 55) 63),(R Z7043 u28 28),(R u63 (R u55 Z2830 55) 63),(R u63 (R u55 Z2830 55) 63)⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4573 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,(R Z5292 u22 22),Z1114,Z1114⟩,⟨(R u121 Z2125 121),Z6370,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3335,(R Z7249 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4908 u14 14) u32 32) u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1379,(R Z5611 u32 32),Z1379,Z1379⟩,⟨(R u100 Z2276 100),Z6751,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3620,(R Z7512 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5038 u14 14) u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1735 u36 36),Z5758,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2541 121),Z6895,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3830,Z7808,Z3830,Z3830⟩⟩,⟨⟨Z811,(R (R Z5165 u84 84) u109 109),Z811,Z811⟩,⟨Z1957,(R Z5853 u117 117),Z1957,Z1957⟩,⟨(R (R Z2928 u119 119) u128 128),Z7087,(R (R Z2928 u119 119) u128 128),(R (R Z2928 u119 119) u128 128)⟩,(R (R Z4223 u22 22) u109 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4608 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u55 (R u7 Z1145 7) 55),(R Z5434 u32 32),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨Z2183,Z6462,Z2183,Z2183⟩,⟨Z3386,Z7283,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4931 u14 14) u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5629 u32 32) u109 109),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2393 126),(R Z6790 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3672,Z7558,Z3672,Z3672⟩⟩,⟨⟨(R u12 Z547 12),(R (R (R Z5065 u22 22) u84 84) u109 109),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1787 u36 36),(R Z5779 u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2613,(R (R Z6936 u28 28) u80 80),Z2613,Z2613⟩,Z3880⟩,⟨⟨(R u26 Z866 26),(R (R Z5188 u84 84) u117 117),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u7 Z1992 7),Z5982,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),Z7123,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4326⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4643 u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1210,Z5468,Z1210,Z1210⟩,⟨Z2220,Z6574,Z2220,Z2220⟩,⟨Z3489,(R Z7415 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4983 u14 14) u32 32) u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1585,(R Z5650 u32 32),Z1585,Z1585⟩,⟨(R Z2449 u109 109),(R Z6829 u28 28),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3724,Z7623,Z3724,Z3724⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z5116 u32 32) u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u100 Z1853 100),Z5802,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u116 Z2703 116),Z6986,(R u116 Z2703 116),(R u116 Z2703 116)⟩,(R (R Z4105 u14 14) u117 117)⟩,⟨⟨Z938,(R (R Z5240 u22 22) u32 32),Z938,Z938⟩,⟨(R Z2052 u36 36),Z6102,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z3034 57),Z7163,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4443 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4539 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1046 u22 22),(R (R Z5277 u22 22) u109 109),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2083,(R Z6298 u80 80),Z2083,Z2083⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7219,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z288,Z4702,Z288,Z288⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5500,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2248,Z6731,Z2248,Z2248⟩,⟨Z3551,(R Z7476 u80 80),Z3551,Z3551⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R Z5023 u14 14),(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨(R u65 Z1701 65),Z5740,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2506 u80 80) u128 128),Z6878,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3801,(R Z7744 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R u7 Z722 7),(R Z5150 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5832 u109 109) u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u63 (R u55 Z2836 55) 63),Z7054,(R u63 (R u55 Z2836 55) 63),(R u63 (R u55 Z2836 55) 63)⟩,(R Z4177 u84 84)⟩⟩,⟨⟨⟨Z35,Z4582,Z35,Z35⟩,⟨(R Z1123 u94 94),(R Z5296 u22 22),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2140,Z6386,Z2140,Z2140⟩,⟨Z3352,(R Z7254 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4914 u14 14) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1388,(R Z5615 u32 32),Z1388,Z1388⟩,⟨(R u100 Z2285 100),Z6759,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3641,(R Z7522 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u12 Z500 12),(R Z5044 u14 14),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u100 Z1749 100),(R (R Z5764 u109 109) u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2556 u117 117),(R Z6902 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3840,Z7823,Z3840,Z3840⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5170 u84 84) u109 109),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1971,Z5860,Z1971,Z1971⟩,⟨(R u57 Z2945 57),Z7091,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4228 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4614,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1158 71),(R Z5438 u32 32),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2188,Z6502,Z2188,Z2188⟩,⟨Z3427,(R Z7357 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4935 u14 14) u22 22),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5634 u32 32) u117 117),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2402,Z6798,Z2402,Z2402⟩,⟨Z3690,Z7581,Z3690,Z3690⟩⟩,⟨⟨(R u12 Z553 12),(R (R (R Z5069 u22 22) u84 84) u117 117),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1791,(R Z5784 u117 117),Z1791,Z1791⟩,⟨(R u116 Z2642 116),(R Z6941 u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3885⟩,⟨⟨(R Z887 u22 22),(R Z5212 u22 22),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u55 (R u7 Z1997 7) 55),Z5998,(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7130 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4338 u109 109)⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4658 u117 117),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1223,Z5476,Z1223,Z1223⟩,⟨Z2224,Z6606,Z2224,Z2224⟩,⟨Z3500,(R Z7429 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R Z386 u80 80),(R (R (R Z4987 u14 14) u32 32) u117 117),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1637,(R Z5713 u117 117),Z1637,Z1637⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6841 u28 28),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3738,Z7674,Z3738,Z3738⟩⟩,⟨⟨Z685,(R (R Z5121 u32 32) u84 84),Z685,Z685⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5807 u117 117),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z6996 u28 28),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,(R (R Z4123 u22 22) u84 84)⟩,⟨⟨Z954,(R (R Z5244 u22 22) u32 32),Z954,Z954⟩,⟨Z2058,Z6126,Z2058,Z2058⟩,⟨(R u121 Z3058 121),(R Z7189 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4450 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4556,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1060 93),(R Z5282 u22 22),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u57 Z2093 57),(R Z6318 u80 80),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3318,Z7224,Z3318,Z3318⟩⟩,⟨⟨Z293,(R Z4713 u117 117),Z293,Z293⟩,⟨(R Z1364 u28 28),(R (R Z5600 u32 32) u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u12 Z2255 12),Z6737,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3569,(R Z7491 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z5029 u14 14) u109 109),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1712,(R Z5747 u117 117),Z1712,Z1712⟩,⟨(R u57 Z2515 57),Z6887,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3808,(R Z7755 u28 28),Z3808,Z3808⟩⟩,⟨⟨(R u71 Z745 71),(R Z5154 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1931,(R Z5839 u117 117),Z1931,Z1931⟩,⟨(R u63 (R u55 Z2842 55) 63),(R (R Z7072 u28 28) u80 80),(R u63 (R u55 Z2842 55) 63),(R u63 (R u55 Z2842 55) 63)⟩,(R (R Z4201 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4591 u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1128 u94 94),(R Z5301 u22 22),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6410 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3372,Z7266,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4918 u14 14) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1392,(R Z5620 u32 32),Z1392,Z1392⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6779 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3647,(R Z7527 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z532,(R (R Z5051 u14 14) u117 117),Z532,Z532⟩,⟨(R u100 Z1753 100),Z5769,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6911,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3860,Z7837,Z3860,Z3860⟩⟩,⟨⟨(R u65 Z847 65),(R Z5175 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1975,(R Z5869 u117 117),Z1975,Z1975⟩,⟨(R u121 Z2949 121),Z7098,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4237 u22 22) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4627 u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1169 71),(R Z5456 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2198,Z6518,Z2198,Z2198⟩,⟨Z3439,(R (R Z7401 u28 28) u80 80),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4958 u14 14) u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1553,(R (R Z5639 u32 32) u117 117),Z1553,Z1553⟩,⟨(R u63 Z2411 63),Z6803,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3708,(R Z7590 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u12 Z561 12),(R Z5091 u84 84),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1805,(R (R Z5792 u109 109) u117 117),Z1805,Z1805⟩,⟨(R u116 Z2649 116),Z6953,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R (R Z4049 u14 14) u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5216 u22 22),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),Z6030,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),Z7140,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4346⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4666,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1231 u84 84),(R Z5482 u109 109),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2233,Z6634,Z2233,Z2233⟩,⟨Z3506,(R Z7439 u80 80),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z402 1),(R Z5007 u14 14),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5719,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2463,Z6852,Z2463,Z2463⟩,⟨Z3759,(R Z7692 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5125 u32 32) u84 84),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z5812 u117 117),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u126 Z2812 126),Z7023,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4139 u32 32) u84 84)⟩,⟨⟨(R Z967 u84 84),(R Z5261 u22 22),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2064,Z6154,Z2064,Z2064⟩,⟨Z3071,(R Z7197 u80 80),Z3071,Z3071⟩,(R Z4459 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4522 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z976,(R (R Z5269 u22 22) u109 109),Z976,Z976⟩,⟨Z2071,(R Z6194 u28 28),Z2071,Z2071⟩,⟨(R u116 Z3105 116),(R Z7205 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4679 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1276 121),Z5489,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2239,Z6690,Z2239,Z2239⟩,⟨Z3519,(R (R Z7449 u28 28) u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z424 65),(R Z5015 u14 14),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1678 1),(R Z5726 u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2481,Z6864,Z2481,Z2481⟩,⟨Z3776,Z7723,Z3776,Z3776⟩⟩,⟨⟨(R u7 Z707 7),(R Z5142 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1893,(R Z5820 u109 109),Z1893,Z1893⟩,⟨(R Z2821 u117 117),Z7039,(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4567,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1108,(R (R (R Z5288 u22 22) u109 109) u117 117),Z1108,Z1108⟩,⟨(R u121 Z2117 121),Z6358,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3325,Z7243,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z304 7),Z4723,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1373,(R Z5608 u32 32),Z1373,Z1373⟩,⟨Z2271,Z6745,Z2271,Z2271⟩,⟨Z3610,Z7501,Z3610,Z3610⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5034 u14 14) u109 109),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1731,Z5755,Z1731,Z1731⟩,⟨(R u57 Z2524 57),Z6892,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3827,Z7779,Z3827,Z3827⟩⟩,⟨⟨(R u12 Z765 12),(R (R Z5161 u84 84) u117 117),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1951,(R Z5847 u117 117),Z1951,Z1951⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7084,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4215 u22 22)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4603,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u55 (R u7 Z1139 7) 55),(R (R Z5308 u22 22) u117 117),(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨Z2171,Z6434,Z2171,Z2171⟩,⟨Z3382,Z7275,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4928 u14 14) u22 22),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5626 u32 32) u109 109),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2388 126),(R Z6787 u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3665,Z7549,Z3665,Z3665⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z5062 u22 22) u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1765,(R Z5775 u117 117),Z1765,Z1765⟩,⟨(R u116 Z2602 116),(R Z6933 u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3866⟩,⟨⟨(R u65 Z856 65),(R (R Z5183 u84 84) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1986 7),(R Z5970 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),Z7104,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4247 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4638 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1205 u22 22),Z5462,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2214,(R Z6554 u28 28),Z2214,Z2214⟩,⟨Z3472,(R Z7408 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4980 u14 14) u32 32),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u93 Z1581 93),(R Z5645 u32 32),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2432,Z6823,Z2432,Z2432⟩,⟨Z3716,Z7608,Z3716,Z3716⟩⟩,⟨⟨Z599,(R Z5097 u84 84),Z599,Z599⟩,⟨(R u100 Z1849 100),(R Z5798 u117 117),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u116 Z2697 116),Z6976,(R u116 Z2697 116),(R u116 Z2697 116)⟩,(R Z4082 u14 14)⟩,⟨⟨Z921,(R (R Z5237 u22 22) u32 32),Z921,Z921⟩,⟨Z2032,Z6066,Z2032,Z2032⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7155,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4434 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4531,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5273 u22 22) u117 117),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u100 Z2075 100),Z6214,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u126 Z3204 126),Z7212,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4686,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u30 (R u26 Z1293 26) 30),Z5494,(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨Z2243,Z6726,Z2243,Z2243⟩,⟨Z3546,(R Z7469 u80 80),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z431 65),(R Z5019 u14 14),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1695 65),Z5733,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6870,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3783,(R Z7737 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R u7 Z716 7),(R Z5146 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1920 u117 117),(R Z5826 u109 109),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u55 Z2832 55),Z7048,(R u55 Z2832 55),(R u55 Z2832 55)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4574 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1115,(R Z5293 u22 22),Z1115,Z1115⟩,⟨(R Z2131 u109 109),Z6374,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3337,(R Z7250 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4910 u14 14) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1381,(R Z5612 u32 32),Z1381,Z1381⟩,⟨(R u100 Z2279 100),Z6753,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3632,Z7513,Z3632,Z3632⟩⟩,⟨⟨Z493,(R Z5039 u14 14),Z493,Z493⟩,⟨(R u100 Z1740 100),Z5759,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2542 121),Z6896,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3833,Z7812,Z3833,Z3833⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5166 u84 84) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1959,Z5854,Z1959,Z1959⟩,⟨(R u57 Z2939 57),Z7088,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4224 u22 22) u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4609,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1146 7),(R (R Z5435 u32 32) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2185,Z6466,Z2185,Z2185⟩,⟨Z3388,Z7284,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4932 u14 14) u22 22),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u93 Z1485 93),(R (R Z5630 u32 32) u109 109),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 Z2394 126),Z6793,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3675,Z7561,Z3675,Z3675⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z5066 u22 22) u84 84),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1788 u36 36),Z5780,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2629,(R Z6938 u80 80),Z2629,Z2629⟩,Z3881⟩,⟨⟨(R u26 Z873 26),(R Z5190 u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u55 (R u7 Z1993 7) 55),Z5986,(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨(R u121 Z2963 121),Z7124,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4330⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4650,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1212,(R Z5469 u117 117),Z1212,Z1212⟩,⟨Z2221,Z6582,Z2221,Z2221⟩,⟨Z3491,(R Z7417 u80 80),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4984 u14 14) u32 32),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u93 Z1590 93),Z5710,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6832,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3733,Z7624,Z3733,Z3733⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z5117 u32 32) u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5803 u117 117),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6989,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,(R (R Z4107 u14 14) u117 117)⟩,⟨⟨Z940,(R (R Z5241 u22 22) u32 32),Z940,Z940⟩,⟨(R Z2053 u36 36),(R Z6110 u80 80),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z3046 121),Z7164,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4445 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4543,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1049 u29 29),(R Z5278 u22 22),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u57 Z2086 57),(R Z6306 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 (R u55 Z3231 55) 63),Z7220,(R u63 (R u55 Z3231 55) 63),(R u63 (R u55 Z3231 55) 63)⟩⟩,⟨⟨Z289,Z4703,Z289,Z289⟩,⟨Z1341,(R Z5503 u117 117),Z1341,Z1341⟩,⟨(R u12 Z2249 12),(R Z6733 u80 80),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3563,(R Z7479 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R u26 Z450 26),(R Z5024 u14 14),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u65 Z1703 65),Z5741,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,Z6884,Z2507,Z2507⟩,⟨Z3803,(R Z7750 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R u7 Z723 7),(R Z5151 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1924,(R (R Z5833 u109 109) u117 117),Z1924,Z1924⟩,⟨(R u55 Z2837 55),Z7064,(R u55 Z2837 55),(R u55 Z2837 55)⟩,(R Z4178 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4583,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1124 u94 94),(R Z5298 u22 22),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2145,Z6390,Z2145,Z2145⟩,⟨Z3353,Z7258,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4915 u14 14) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1389,(R (R Z5617 u32 32) u109 109),Z1389,Z1389⟩,⟨(R Z2291 u76 76),Z6760,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3642,(R Z7523 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u12 Z503 12),(R Z5045 u14 14),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u100 Z1750 100),(R Z5765 u109 109),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2560,Z6904,Z2560,Z2560⟩,⟨Z3854,Z7827,Z3854,Z3854⟩⟩,⟨⟨(R u65 Z840 65),(R Z5172 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1972,(R Z5863 u117 117),Z1972,Z1972⟩,⟨(R u57 Z2946 57),Z7092,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4230 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4616,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1161 71),(R (R Z5439 u32 32) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2189,Z6506,Z2189,Z2189⟩,⟨Z3428,(R Z7358 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z336 7),(R Z4955 u14 14),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5635 u32 32),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u63 Z2404 63),Z6799,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3691,Z7584,Z3691,Z3691⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z5070 u22 22) u84 84),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u100 Z1793 100),Z5786,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u116 Z2643 116),(R Z6942 u80 80),(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R Z3903 u84 84)⟩,⟨⟨Z897,(R Z5213 u22 22),Z897,Z897⟩,⟨(R u71 Z2007 71),Z6002,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7132 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4339 u109 109)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4659 u117 117),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1224,Z5478,Z1224,Z1224⟩,⟨Z2225,Z6610,Z2225,Z2225⟩,⟨Z3501,(R Z7431 u80 80),Z3501,Z3501⟩⟩,⟨⟨Z387,(R (R Z4988 u14 14) u32 32),Z387,Z387⟩,⟨(R (R Z1654 u94 94) u128 128),Z5714,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2454,(R Z6843 u28 28),Z2454,Z2454⟩,⟨Z3739,Z7675,Z3739,Z3739⟩⟩,⟨⟨Z687,(R (R Z5122 u32 32) u84 84),Z687,Z687⟩,⟨(R u100 Z1859 100),Z5808,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u55 Z2735 55),(R Z6997 u28 28),(R u55 Z2735 55),(R u55 Z2735 55)⟩,(R Z4130 u84 84)⟩,⟨⟨Z958,(R (R Z5245 u22 22) u32 32),Z958,Z958⟩,⟨Z2059,(R Z6130 u28 28),Z2059,Z2059⟩,⟨(R u121 Z3059 121),(R Z7191 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4454 u32 32) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4558 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1072 u117 117),(R Z5283 u22 22),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2095 57),(R Z6322 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3319,Z7234,Z3319,Z3319⟩⟩,⟨⟨Z294,(R Z4714 u117 117),Z294,Z294⟩,⟨(R Z1365 u28 28),(R Z5603 u32 32),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u12 Z2258 12),(R Z6738 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3570,Z7494,Z3570,Z3570⟩⟩,⟨⟨Z473,(R (R Z5030 u14 14) u109 109),Z473,Z473⟩,⟨Z1718,(R Z5748 u117 117),Z1718,Z1718⟩,⟨(R u57 Z2516 57),Z6888,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3823,(R Z7759 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u71 Z746 71),(R Z5155 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1937,Z5840,Z1937,Z1937⟩,⟨(R u63 (R u55 Z2843 55) 63),(R Z7077 u80 80),(R u63 (R u55 Z2843 55) 63),(R u63 (R u55 Z2843 55) 63)⟩,(R (R Z4203 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4595,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1129,(R (R Z5303 u22 22) u117 117),Z1129,Z1129⟩,⟨(R (R Z2162 u46 46) u58 58),Z6414,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3373,Z7267,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4922 u14 14) u22 22),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1393,(R (R Z5621 u32 32) u117 117),Z1393,Z1393⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6780 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3649,(R Z7528 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z535,(R (R Z5052 u14 14) u117 117),Z535,Z535⟩,⟨(R u100 Z1754 100),(R Z5770 u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6912,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3861,Z7843,Z3861,Z3861⟩⟩,⟨⟨(R u65 Z849 65),(R Z5176 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1976,Z5954,Z1976,Z1976⟩,⟨(R u121 Z2951 121),Z7099,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4239 u22 22) u117 117)⟩⟩,⟨⟨⟨Z87,(R Z4630 u109 109),Z87,Z87⟩,⟨(R u71 Z1172 71),Z5457,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,Z6522,Z2207,Z2207⟩,⟨Z3443,(R Z7403 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z340 7),(R Z4959 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u63 Z1571 63),(R Z5640 u32 32),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u63 Z2413 63),(R Z6808 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3710,(R Z7591 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u12 Z564 12),(R Z5092 u84 84),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1817,(R Z5793 u109 109),Z1817,Z1817⟩,⟨(R Z2665 u119 119),Z6956,(R Z2665 u119 119),(R Z2665 u119 119)⟩,(R (R Z4050 u14 14) u84 84)⟩,⟨⟨(R Z913 u84 84),(R Z5217 u22 22),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2018 71),Z6034,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3021 57),Z7146,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4350⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4667,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1233 u84 84),(R (R Z5484 u109 109) u117 117),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2234,Z6638,Z2234,Z2234⟩,⟨Z3509,(R Z7440 u80 80),Z3509,Z3509⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5008 u14 14) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1659,Z5720,Z1659,Z1659⟩,⟨Z2472,Z6857,Z2472,Z2472⟩,⟨Z3760,(R Z7693 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5138 u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5814,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u126 Z2813 126),Z7024,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4145 u84 84)⟩,⟨⟨(R Z968 u84 84),(R (R Z5264 u22 22) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u100 Z2067 100),(R Z6174 u80 80),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7198 u80 80),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R Z4462 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4523 u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z982,(R Z5270 u22 22),Z982,Z982⟩,⟨Z2072,Z6198,Z2072,Z2072⟩,⟨(R u116 Z3106 116),Z7208,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4681,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5490 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2240,Z6713,Z2240,Z2240⟩,⟨Z3521,(R (R Z7450 u28 28) u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z427 65),(R Z5016 u14 14),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1689 65),(R Z5727 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2482,Z6865,Z2482,Z2482⟩,⟨Z3778,Z7724,Z3778,Z3778⟩⟩,⟨⟨(R u7 Z710 7),(R Z5143 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1894,(R Z5821 u109 109),Z1894,Z1894⟩,⟨(R u55 Z2826 55),Z7040,(R u55 Z2826 55),(R u55 Z2826 55)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4570,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1109,(R (R Z5289 u22 22) u109 109),Z1109,Z1109⟩,⟨(R u121 Z2119 121),(R Z6362 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3326,Z7244,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4904 u14 14) u22 22) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1375,(R (R Z5609 u32 32) u109 109),Z1375,Z1375⟩,⟨(R u100 Z2273 100),(R Z6749 u80 80),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3611,Z7503,Z3611,Z3611⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5036 u14 14),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1732,Z5756,Z1732,Z1732⟩,⟨(R u57 Z2525 57),Z6893,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3828,Z7791,Z3828,Z3828⟩⟩,⟨⟨(R u12 Z776 12),(R Z5162 u84 84),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1952,(R Z5848 u117 117),Z1952,Z1952⟩,⟨(R u116 Z2917 116),(R Z7085 u28 28),(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R Z4218 u22 22)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4606 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1141 7),(R Z5310 u22 22),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2177,Z6438,Z2177,Z2177⟩,⟨Z3384,Z7278,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4929 u14 14) u22 22) u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5627 u32 32) u109 109),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2390 126),(R Z6788 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3668,Z7554,Z3668,Z3668⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z5063 u22 22) u84 84),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1779,Z5776,Z1779,Z1779⟩,⟨Z2605,(R Z6934 u80 80),Z2605,Z2605⟩,Z3868⟩,⟨⟨Z859,(R Z5184 u84 84),Z859,Z859⟩,⟨(R u55 (R u7 Z1987 7) 55),Z5974,(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨(R u121 Z2957 121),Z7113,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4248 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4639 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z5465 u109 109),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2217,(R Z6558 u28 28),Z2217,Z2217⟩,⟨Z3475,(R Z7412 u80 80),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4981 u14 14) u32 32),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u93 Z1582 93),(R (R Z5647 u32 32) u117 117),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2434,Z6825,Z2434,Z2434⟩,⟨Z3718,Z7609,Z3718,Z3718⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z5098 u84 84) u117 117),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5799,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6977,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,(R (R Z4091 u14 14) u109 109)⟩,⟨⟨Z924,(R (R Z5238 u22 22) u32 32),Z924,Z924⟩,⟨Z2044,Z6074,Z2044,Z2044⟩,⟨(R u57 Z3032 57),Z7158,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4438 u32 32) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4535,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,(R Z5274 u22 22),Z1023,Z1023⟩,⟨Z2076,Z6218,Z2076,Z2076⟩,⟨(R u126 Z3205 126),Z7216,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4695 u117 117),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u30 (R u26 Z1294 26) 30),Z5496,(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨Z2245,Z6727,Z2245,Z2245⟩,⟨Z3547,(R Z7474 u80 80),Z3547,Z3547⟩⟩,⟨⟨Z436,(R (R Z5021 u14 14) u109 109),Z436,Z436⟩,⟨(R u65 Z1698 65),(R Z5734 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6874,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3784,(R Z7742 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R u7 Z719 7),(R Z5148 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5828 u109 109) u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u63 (R u55 Z2833 55) 63),Z7049,(R u63 (R u55 Z2833 55) 63),(R u63 (R u55 Z2833 55) 63)⟩,(R (R Z4174 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4575 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1118,(R (R Z5294 u22 22) u117 117),Z1118,Z1118⟩,⟨Z2136,Z6378,Z2136,Z2136⟩,⟨Z3339,(R Z7252 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4911 u14 14) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1384,(R (R Z5613 u32 32) u117 117),Z1384,Z1384⟩,⟨Z2280,(R Z6754 u28 28),Z2280,Z2280⟩,⟨Z3633,Z7515,Z3633,Z3633⟩⟩,⟨⟨(R u12 Z497 12),(R Z5042 u14 14),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u100 Z1741 100),(R Z5761 u109 109),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2547 121),Z6897,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3835,Z7818,Z3835,Z3835⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1962,(R Z5857 u117 117),Z1962,Z1962⟩,⟨(R u57 Z2940 57),Z7089,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4226 u22 22)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4610,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u55 (R u7 Z1148 7) 55),(R Z5436 u32 32),(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨Z2186,(R Z6494 u28 28),Z2186,Z2186⟩,⟨Z3390,Z7287,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4933 u14 14) u22 22) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u93 Z1487 93),(R Z5632 u32 32),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2396 u109 109),Z6795,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3677,(R Z7568 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z5067 u22 22) u84 84),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1789 u36 36),Z5781,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u55 Z2632 55),(R Z6939 u80 80),(R u55 Z2632 55),(R u55 Z2632 55)⟩,Z3882⟩,⟨⟨(R u26 Z879 26),(R (R Z5209 u22 22) u32 32),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u7 Z1995 7),(R Z5990 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7125,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4331⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4654,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1217,Z5470,Z1217,Z1217⟩,⟨Z2222,Z6586,Z2222,Z2222⟩,⟨Z3495,(R Z7418 u80 80),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4985 u14 14) u32 32),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u93 Z1591 93),Z5711,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6835,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3735,Z7627,Z3735,Z3735⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z5118 u32 32) u84 84),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5804,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u116 (R u100 Z2706 100) 116),(R Z6993 u28 28),(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,(R Z4115 u14 14)⟩,⟨⟨Z942,(R (R Z5242 u22 22) u32 32),Z942,Z942⟩,⟨(R Z2055 u36 36),Z6114,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z3047 121),Z7167,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4446 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4554,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1051 93),(R Z5279 u22 22),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u57 Z2089 57),(R (R Z6310 u28 28) u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7222,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z290,(R Z4709 u117 117),Z290,Z290⟩,⟨Z1358,(R Z5504 u117 117),Z1358,Z1358⟩,⟨(R u12 Z2252 12),Z6734,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3564,(R Z7480 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u26 (R u12 Z454 12) 26),(R (R Z5025 u14 14) u117 117),(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨(R u65 Z1704 65),(R Z5743 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2509 57),Z6885,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3805,(R Z7751 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R u7 Z725 7),(R Z5152 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1925,(R Z5835 u109 109),Z1925,Z1925⟩,⟨(R u55 Z2838 55),(R Z7068 u80 80),(R u55 Z2838 55),(R u55 Z2838 55)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4584,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1126 u94 94),(R (R Z5299 u22 22) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6402,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3357,Z7261,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4916 u14 14) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1390,(R Z5618 u32 32),Z1390,Z1390⟩,⟨Z2310,Z6761,Z2310,Z2310⟩,⟨Z3644,(R Z7524 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z519,(R (R Z5047 u14 14) u117 117),Z519,Z519⟩,⟨(R u100 Z1751 100),(R Z5766 u109 109),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6906,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3858,Z7833,Z3858,Z3858⟩⟩,⟨⟨(R u65 Z843 65),(R Z5173 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1973,(R Z5864 u117 117),Z1973,Z1973⟩,⟨(R u57 Z2947 57),Z7096,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4231 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4623 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1163 71),(R Z5440 u32 32),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2194,Z6510,Z2194,Z2194⟩,⟨Z3433,(R Z7398 u80 80),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z337 7),(R Z4956 u14 14),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5636 u32 32),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u63 Z2407 63),Z6801,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3696,(R Z7588 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z5071 u22 22) u84 84),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u100 Z1796 100),(R Z5790 u109 109),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u116 Z2647 116),(R Z6943 u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3939⟩,⟨⟨Z909,(R (R Z5214 u22 22) u109 109),Z909,Z909⟩,⟨(R u71 Z2010 71),Z6010,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3018,(R Z7133 u28 28),Z3018,Z3018⟩,Z4342⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4662,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1228,Z5479,Z1228,Z1228⟩,⟨Z2226,Z6614,Z2226,Z2226⟩,⟨Z3503,(R Z7436 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4989 u14 14) u32 32),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5715,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2459,(R Z6844 u28 28),Z2459,Z2459⟩,⟨Z3756,Z7679,Z3756,Z3756⟩⟩,⟨⟨Z696,(R (R (R Z5123 u32 32) u84 84) u117 117),Z696,Z696⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5809,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7003,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4137 u32 32) u84 84)⟩,⟨⟨(R Z964 u84 84),(R Z5259 u22 22),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z2061 100),Z6142,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z3060 121),(R (R Z7192 u28 28) u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R Z4455 u32 32) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4559 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1103,(R (R Z5285 u22 22) u109 109),Z1103,Z1103⟩,⟨(R u57 Z2097 57),(R Z6330 u80 80),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3321,(R Z7238 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z295,(R Z4715 u117 117),Z295,Z295⟩,⟨Z1369,(R (R Z5604 u32 32) u117 117),Z1369,Z1369⟩,⟨(R u12 Z2261 12),Z6739,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3572,Z7496,Z3572,Z3572⟩⟩,⟨⟨Z484,(R (R Z5031 u14 14) u109 109),Z484,Z484⟩,⟨Z1720,Z5750,Z1720,Z1720⟩,⟨(R u57 Z2518 57),Z6889,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3824,(R Z7760 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5157 u84 84) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5841,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u55 Z2848 55),(R Z7078 u80 80),(R u55 Z2848 55),(R u55 Z2848 55)⟩,(R Z4209 u22 22)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4596,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1132 7),(R Z5304 u22 22),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2166,Z6418,Z2166,Z2166⟩,⟨Z3375,Z7268,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4924 u14 14) u22 22) u32 32),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1427,(R Z5622 u32 32),Z1427,Z1427⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6782 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3651,Z7542,Z3651,Z3651⟩⟩,⟨⟨Z538,(R Z5054 u14 14),Z538,Z538⟩,⟨Z1755,Z5771,Z1755,Z1755⟩,⟨(R u116 Z2590 116),Z6913,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3862⟩,⟨⟨(R u65 Z851 65),(R Z5178 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1977,Z5958,Z1977,Z1977⟩,⟨(R u121 Z2952 121),Z7100,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4240 u22 22) u117 117)⟩⟩,⟨⟨⟨Z88,(R Z4631 u109 109),Z88,Z88⟩,⟨Z1182,Z5458,Z1182,Z1182⟩,⟨Z2210,(R Z6538 u28 28),Z2210,Z2210⟩,⟨Z3445,(R Z7404 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z341 7),(R Z4961 u14 14),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u63 Z1572 63),(R Z5641 u32 32),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u63 Z2417 63),Z6811,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3712,(R Z7592 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z5094 u84 84) u109 109),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u100 Z1846 100),(R Z5794 u109 109),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u116 Z2693 116),(R Z6961 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩,(R (R Z4051 u14 14) u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5218 u22 22) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),Z6050,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3022 57),Z7147,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4354 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4668,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1235,(R Z5485 u109 109),Z1235,Z1235⟩,⟨Z2236,Z6654,Z2236,Z2236⟩,⟨Z3512,(R (R Z7445 u28 28) u80 80),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z418 65),(R Z5012 u14 14),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1663 1),(R Z5721 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6858,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3762,(R Z7694 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R Z703 u94 94),(R Z5139 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1866 100),(R Z5817 u109 109),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u126 Z2815 126),Z7027,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4146 u84 84)⟩,⟨⟨Z969,(R Z5265 u22 22),Z969,Z969⟩,⟨(R u100 Z2068 100),Z6178,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7199 u80 80),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4463 u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29357 ok29357)
