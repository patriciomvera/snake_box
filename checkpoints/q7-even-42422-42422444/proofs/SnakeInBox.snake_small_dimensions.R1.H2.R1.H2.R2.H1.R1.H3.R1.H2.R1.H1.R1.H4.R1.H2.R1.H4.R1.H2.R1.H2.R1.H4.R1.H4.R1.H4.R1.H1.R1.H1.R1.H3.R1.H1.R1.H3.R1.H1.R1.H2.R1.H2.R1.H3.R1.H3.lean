import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s24122 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918833285667848244) (lf 57349) (lf 57349)) (node (lf 11476967587) (lf 7305577262904345001996) (lf 11476967587) (lf 11476967587)) (lf 12027736546106338197510) (lf 2105565)) (node (node (lf 352267) (lf 1035947769116541018) (lf 352267) (lf 352267)) (node (lf 26941055131685) (lf 101165136936982) (lf 26941055131685) (lf 26941055131685)) (lf 16040730831) (lf 3277089)) (node (node (lf 1812111379) (lf 1103490770423824406) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 7674737337554715590692) (lf 12148170915) (lf 12148170915)) (lf 69825498701915) (lf 9060483096)) (node (node (lf 15944730714125) (lf 134703328591940) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575599) (lf 7453376422963449479230) (lf 12953575599) (lf 12953575599)) (lf 15168258218) (lf 918839882200645656))) (node (node (node (lf 1597573) (lf 918836586618650682) (lf 1597573) (lf 1597573)) (node (lf 12148056227) (lf 855785093665898508) (lf 12148056227) (lf 12148056227)) (lf 1613961) (lf 140203706269886)) (node (node (lf 112711552966797) (lf 1080990362460094566) (lf 112711552966797) (lf 112711552966797)) (node (lf 1433647) (lf 828753601236353050) (lf 1433647) (lf 1433647)) (lf 132505178595533) (lf 3178801)) (node (node (lf 29139004497941) (lf 1103512761327796256) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098979476296319140) (lf 7231916403891613597738) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 6510215200) (lf 1035926877187244043)) (node (node (lf 990879889489084556) (lf 666607518621007880) (lf 990879889489084556) (lf 990879889489084556)) (lf 4362584096) (lf 140203907735727) (lf 126450683084824))) (node (node (node (lf 4630683653) (lf 1080969471739166784) (lf 4630683653) (lf 4630683653)) (node (lf 1324114368157466630) (lf 6125039689778361270292) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 44535388921869) (lf 3211529)) (node (node (lf 1695889) (lf 1103490769484300296) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 7674593220167616217120) (lf 12819226795) (lf 12819226795)) (lf 46734747664404) (lf 3227975)) (node (node (lf 1252013892092182534) (lf 1103492970520854566) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 104465954029718) (lf 7674701315354766327856) (lf 104465954029718) (lf 104465954029718)) (lf 55531914428452) (lf 9060483156)) (node (node (lf 12819112095) (lf 7305631303900850290696) (lf 12819112095) (lf 12819112095)) (lf 1597507) (lf 141303419363537) (lf 8412526031313100505116))) (node (node (node (lf 319495) (lf 8053850196) (lf 319495) (lf 319495)) (node (lf 101166882275492) (lf 6493992586751244533782) (lf 101166882275492) (lf 101166882275492)) (lf 990904631520952460) (lf 3326223)) (node (node (lf 3288604689) (lf 1103469879568367636) (lf 3288604689) (lf 3288604689)) (node (lf 16174686383) (lf 7674755349754201849888) (lf 16174686383) (lf 16174686383)) (lf 122610379350171) (lf 3277151)) (node (node (lf 85232590957989897410068490) (lf 134702926594110) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 104466155454634) (lf 107764488405060) (lf 104466155454634) (lf 104466155454634)) (lf 130857387475110) (lf 864776894657298456)) (node (node (lf 87046200935750735069642768) (lf 7453277314084833198088) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 55531042086981) (lf 2007251) (lf 1144000075715772444)))) (node (node (node (node (lf 548869) (lf 981883682867068980) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 666609717644263436) (lf 12013854883) (lf 12013854883)) (lf 1630403) (lf 69826438225983)) (node (node (lf 80999653353768227677749252) (lf 125352379449440) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26391299309604) (lf 7674737329858134196246) (lf 26391299309604) (lf 26391299309604)) (lf 14966972615) (lf 3227941)) (node (node (lf 12013707411) (lf 1103512760656707606) (lf 12013707411) (lf 12013707411)) (node (lf 1466515) (lf 8191291207615796346916) (lf 1466515) (lf 1466515)) (lf 12913288357932668928030) (lf 8053260299)) (node (node (lf 15944663597068) (lf 134703462809670) (lf 15944663597068) (lf 15944663597068)) (node (lf 140200686117023) (lf 7674755370644922777670) (lf 140200686117023) (lf 140200686117023)) (lf 69826572574767) (lf 112156629106712))) (node (node (node (lf 1335443) (lf 1026922977675739194) (lf 1335443) (lf 1335443)) (node (lf 12148121765) (lf 936849886958714892) (lf 12148121765) (lf 12148121765)) (lf 99739700883462732043010058) (lf 141304291786944)) (node (node (lf 918828892453732493) (lf 1103458883646619656) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 7449485359) (lf 7674638252865355120666) (lf 7449485359) (lf 7449485359)) (lf 132505178579089) (lf 3309873)) (node (node (lf 83417800140907063963435012) (lf 134702523777060) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819308723) (lf 7305766430581369323562) (lf 12819308723) (lf 12819308723)) (lf 1876195) (lf 1035930175722176523)) (node (node (lf 2214846491) (lf 6493929528659879837704) (lf 2214846491) (lf 2214846491)) (lf 106115691389089) (lf 17114718415) (lf 1035953265466703896))) (node (node (node (lf 11074084997) (lf 112158239883340) (lf 11074084997) (lf 11074084997)) (node (lf 1892519) (lf 720657311219318804) (lf 1892519) (lf 1892519)) (lf 43985633099788) (lf 3326217)) (node (node (lf 1433759) (lf 134699302060040) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 7453277327278972731424) (lf 16040583343) (lf 16040583343)) (lf 1827015) (lf 3162443)) (node (node (lf 1302679) (lf 1103478677137915946) (lf 1302679) (lf 1302679)) (node (lf 1581241) (lf 8781541988576371720240) (lf 1581241) (lf 1581241)) (lf 1099004218327990436) (lf 8053751819)) (node (node (lf 14966579355) (lf 6493992579054663139336) (lf 14966579355) (lf 14966579355)) (lf 13356277955) (lf 140753663541456) (lf 9371810766343270563868))) (node (node (node (lf 1368199) (lf 125352379449428) (lf 1368199) (lf 1368199)) (node (lf 101166882259080) (lf 7674584207470803320854) (lf 101166882259080) (lf 101166882259080)) (lf 5436465223) (lf 3227927)) (node (node (lf 10805715085) (lf 134702523645972) (lf 10805715085) (lf 10805715085)) (node (lf 16174686381) (lf 7453250307880231714852) (lf 16174686381) (lf 16174686381)) (lf 120410684874907) (lf 3342697)) (node (node (lf 120407060603027) (lf 134704134553680) (lf 120407060603027) (lf 120407060603027)) (node (lf 855786745484361882) (lf 999907981276201030) (lf 855786745484361882) (lf 855786745484361882)) (lf 66528037642343) (lf 810742494416699416)) (node (node (lf 106113677893777) (lf 101164197412872) (lf 106113677893777) (lf 106113677893777)) (lf 11953940565910645915652) (lf 1728691) (lf 864785694508711980)))) (node (node (node (node (lf 548875) (lf 8855464075059188760628) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 7674521151578461880332) (lf 1351717) (lf 1351717)) (lf 14027382981) (lf 69826371108926)) (node (node (lf 95117487743109) (lf 131949449314400) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292645) (lf 8191264178321450680342) (lf 97318390292645) (lf 97318390292645)) (lf 1712209) (lf 3260711)) (node (node (lf 14161207443) (lf 1103473178908606496) (lf 14161207443) (lf 14161207443)) (node (lf 29140480991253) (lf 882806693175001126) (lf 29140480991253) (lf 29140480991253)) (lf 14967070879) (lf 1035913683047514123)) (node (node (lf 121506840682651) (lf 1103512764549021776) (lf 121506840682651) (lf 121506840682651)) (node (lf 140200551866543) (lf 8781587036667273412678) (lf 140200551866543) (lf 140200551866543)) (lf 110621361578709332299202606) (lf 119852807913496))) (node (node (node (lf 1089541) (lf 105561170018368) (lf 1089541) (lf 1089541)) (node (lf 15369412773) (lf 7305766414088694906892) (lf 15369412773) (lf 15369412773)) (lf 13893214411) (lf 3219847)) (node (node (lf 253963) (lf 1103469878763061256) (lf 253963) (lf 253963)) (node (lf 4228243495) (lf 6125057710773940551712) (lf 4228243495) (lf 4228243495)) (lf 6107603027) (lf 3326271)) (node (node (lf 85771907383428) (lf 1103496268921569316) (lf 85771907383428) (lf 85771907383428)) (node (lf 12819308695) (lf 7674737340853250474026) (lf 12819308695) (lf 12819308695)) (lf 15504007363) (lf 1026926277217255488)) (node (node (lf 2080595991) (lf 675614717875765256) (lf 2080595991) (lf 2080595991)) (lf 106115288670369) (lf 62129856913489) (lf 1080990361923141656))) (node (node (node (lf 13221601413) (lf 1026932873280389196) (lf 13221601413) (lf 13221601413)) (node (lf 12416589991) (lf 8781541973183208931348) (lf 12416589991) (lf 12416589991)) (lf 121510062301387) (lf 3260685)) (node (node (lf 1187857) (lf 1103473177566429196) (lf 1187857) (lf 1187857)) (node (lf 62126769446957) (lf 936849888300892192) (lf 62126769446957) (lf 62126769446957)) (lf 14966907031) (lf 3342667)) (node (node (lf 18143619751945) (lf 134702523875376) (lf 18143619751945) (lf 18143619751945)) (node (lf 34088820293674) (lf 999895881279586352) (lf 34088820293674) (lf 34088820293674)) (lf 61029942616103) (lf 9060679776)) (node (node (lf 8191210140627843104918) (lf 8191093033839028895752) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 13624729795) (lf 140753663295664) (lf 85769960816668))) (node (node (node (lf 9739988966106397196292) (lf 1144040757645852756) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10994520702000933650442) (lf 7305676347593705472022) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 6375989323) (lf 3162395)) (node (node (lf 11879456905) (lf 134700107366420) (lf 11879456905) (lf 11879456905)) (node (lf 16174817457) (lf 999900283352629284) (lf 16174817457) (lf 16174817457)) (lf 990912328639266970) (lf 3252619)) (node (node (lf 837756402579759250) (lf 1103489673596534846) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 69823350956091) (lf 999910180299456586) (lf 69823350956091) (lf 69823350956091)) (lf 1621361844068098148) (lf 94566053412888)) (node (node (lf 864779649745649808) (lf 5903624713299868942348) (lf 864779649745649808) (lf 864779649745649808)) (lf 125907840311491) (lf 8523817079) (lf 94566053838892)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371981916323250487348) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528357404677) (lf 6494019602851450667020) (lf 55528357404677) (lf 55528357404677)) (lf 14027382921) (lf 140203773386943)) (node (node (lf 112711552868493) (lf 9371981942711529554020) (lf 112711552868493) (lf 112711552868493)) (node (lf 96768634470564) (lf 6272613645666841002010) (lf 96768634470564) (lf 96768634470564)) (lf 12396644407632502292496) (lf 3195179)) (node (node (lf 1220629) (lf 1103490771094913056) (lf 1220629) (lf 1220629)) (node (lf 3557064724) (lf 999900283486847014) (lf 3557064724) (lf 3557064724)) (lf 53332689952801) (lf 98965106884660)) (node (node (lf 121506840682637) (lf 6051162634893771505672) (lf 121506840682637) (lf 121506840682637)) (node (lf 9371810785588751483038) (lf 999913473465630800) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 16175194287) (lf 8053751832))) (node (node (node (lf 4630585349) (lf 1144019866924875840) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 5903633724897170210836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14698504387) (lf 3318163)) (node (node (lf 81605370723245044590002182) (lf 1103478674856214536) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 738678306798600224) (lf 11879702695) (lf 11879702695)) (lf 14698569923) (lf 3227973)) (node (node (lf 98966516703364) (lf 134702523793446) (lf 98966516703364) (lf 98966516703364)) (node (lf 12819161239) (lf 891813893100847152) (lf 12819161239) (lf 12819161239)) (lf 1876069) (lf 105562176946240)) (node (node (lf 6375596055) (lf 6125039683181291503624) (lf 6375596055) (lf 6375596055)) (lf 1153027620231119024) (lf 62129789796432) (lf 139646433427480))) (node (node (node (lf 7231862348606289805445) (lf 1080976068808933452) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879620745) (lf 7305631311597431685142) (lf 11879620745) (lf 11879620745)) (lf 114912724033677) (lf 3211535)) (node (node (lf 5435957261) (lf 1103490769752735756) (lf 5435957261) (lf 5435957261)) (node (lf 11216124835161333678096) (lf 7453376406470775062560) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 51683154083914) (lf 3260753)) (node (node (lf 50031738740763) (lf 1103496269726875696) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911276715) (lf 104465953521726) (lf 105015911276715) (lf 105015911276715)) (lf 131407143297191) (lf 126451891093515)) (node (node (lf 53328528777241) (lf 7674611221371986198536) (lf 53328528777241) (lf 53328528777241)) (lf 15235375299) (lf 811091) (lf 1026906485001322524))) (node (node (node (lf 1122437) (lf 8486529214475047567450) (lf 1122437) (lf 1122437)) (node (lf 12550791339) (lf 7453277321781414592534) (lf 12550791339) (lf 12550791339)) (lf 7449862223) (lf 3293467)) (node (node (lf 14027202705) (lf 1103473178237517846) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 7674701308757696561188) (lf 1466419) (lf 1466419)) (lf 14832738461) (lf 85770966892568)) (node (node (lf 981886983952621714) (lf 134702925938750) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11732696719070832476190) (lf 114361558171728) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 15235375275) (lf 1026919677798285336)) (node (node (lf 2617548835) (lf 6493920523659648335884) (lf 2617548835) (lf 2617548835)) (lf 125907840311429) (lf 8121139304) (lf 1080958476622889004))))) (node (node (node (node (node (lf 90117) (lf 918833288083767348) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 7453151215494289850380) (lf 12013838499) (lf 12013838499)) (lf 1468229558381068294) (lf 2007261)) (node (node (lf 614411) (lf 1080983765390327898) (lf 614411) (lf 614411)) (node (lf 26941055131661) (lf 7674701301061115166742) (lf 26941055131661) (lf 26941055131661)) (lf 13893198023) (lf 3326241)) (node (node (lf 1812127763) (lf 1103496267982045206) (lf 1812127763) (lf 1812127763)) (node (lf 12148170899) (lf 8781541981979301953572) (lf 12148170899) (lf 12148170899)) (lf 69825498701855) (lf 126452897726488)) (node (node (lf 18143888187405) (lf 1103492972668338246) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575583) (lf 8781541996272953114686) (lf 12953575583) (lf 12953575583)) (lf 1957999) (lf 105558753935384))) (node (node (node (lf 1204359) (lf 1026922976333430842) (lf 1204359) (lf 1204359)) (node (lf 15369281699) (lf 882806691430170636) (lf 15369281699) (lf 15369281699)) (lf 1712265) (lf 17249067249)) (node (node (lf 774704907479523460) (lf 9372026979807314968678) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3288719403) (lf 7453250302382673575962) (lf 3288719403) (lf 3288719403)) (lf 16174948559) (lf 3211569)) (node (node (lf 46731190542357) (lf 1103473179177041956) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098979476296319124) (lf 7674638261661448142890) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1859683) (lf 98964099989511)) (node (node (lf 990878240020267148) (lf 5903633718300100444168) (lf 990878240020267148) (lf 990878240020267148)) (lf 35738289045536) (lf 17114718439) (lf 131948912312344))) (node (node (node (lf 4630814725) (lf 1144019866925072448) (lf 4630814725) (lf 4630814725)) (node (lf 1324114368627269638) (lf 828750302298767380) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 42336231399437) (lf 3227913)) (node (node (lf 1302663) (lf 1103492968507588616) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 747685506053357600) (lf 16040452267) (lf 16040452267)) (lf 5704810516) (lf 3260743)) (node (node (lf 1252017190694215686) (lf 1103496269055787046) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 104465551376534) (lf 7453367408067613327408) (lf 104465551376534) (lf 104465551376534)) (lf 125909316706469) (lf 126452897726548)) (node (node (lf 14966595743) (lf 7674566185375712411656) (lf 14966595743) (lf 14966595743)) (lf 4765294659) (lf 141303419363505) (lf 810733702887145500))) (node (node (node (lf 581639) (lf 139646433230932) (lf 581639) (lf 581639)) (node (lf 96768164659336) (lf 7010501420816051503126) (lf 96768164659336) (lf 96768164659336)) (lf 990906280989720716) (lf 3178773)) (node (node (lf 5436088337) (lf 1103472078591655956) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607919) (lf 828753601907441700) (lf 132504104607919) (lf 132504104607919)) (lf 121510733373595) (lf 3318163)) (node (node (lf 102815008792731) (lf 134703329247300) (lf 102815008792731) (lf 102815008792731)) (node (lf 104466155454618) (lf 1071964475802632260) (lf 104466155454618) (lf 104466155454618)) (lf 1071983720075411622) (lf 1026906483658555416)) (node (node (lf 87046201075363972919820304) (lf 7674638242969750470664) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 46734412128261) (lf 2007219) (lf 810742496564248620)))) (node (node (node (node (lf 548871) (lf 1026919677798645812) (lf 548871) (lf 548871)) (node (lf 15235080355) (lf 8781316788803793485836) (lf 15235080355) (lf 15235080355)) (lf 15503777987) (lf 69826908110942)) (node (node (lf 81000833945388945089052676) (lf 1144039658134208608) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26391299309580) (lf 8191246163922941165590) (lf 26391299309580) (lf 26391299309580)) (lf 16040714439) (lf 3162407)) (node (node (lf 14161191059) (lf 1103478676064174106) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 828755801064947750) (lf 12550824099) (lf 12550824099)) (lf 12913288357382577569822) (lf 139647037456408)) (node (node (lf 17594132365324) (lf 1103512763877933126) (lf 17594132365324) (lf 17594132365324)) (node (lf 12819325103) (lf 8191264204709729747014) (lf 12819325103) (lf 12819325103)) (lf 69826438291503) (lf 1080976068271767576))) (node (node (node (lf 1597587) (lf 9371981919621785370682) (lf 1597587) (lf 1597587)) (node (lf 11611185285) (lf 999900281742016524) (lf 11611185285) (lf 11611185285)) (lf 12175202411205714526218) (lf 3162371)) (node (node (lf 253969) (lf 1103463281693196296) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 891813891624452122) (lf 3154468903) (lf 3154468903)) (lf 16174948497) (lf 3326257)) (node (node (lf 99516339626131) (lf 1103486373316771876) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416606375) (lf 7674701312056231444522) (lf 12416606375) (lf 12416606375)) (lf 15369789635) (lf 102262634921995)) (node (node (lf 2214846487) (lf 828744803935240200) (lf 2214846487) (lf 2214846487)) (lf 106115691323553) (lf 17114718383) (lf 1080989262411497496))) (node (node (node (lf 13221568645) (lf 1144026463994642508) (lf 13221568645) (lf 13221568645)) (node (lf 11879637157) (lf 828753600833699860) (lf 11879637157) (lf 11879637157)) (lf 42336164282380) (lf 3178765)) (node (node (lf 1695903) (lf 1103512759717183496) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 7674638256163890004000) (lf 1450033) (lf 1450033)) (lf 1826967) (lf 3195211)) (node (node (lf 18143619768341) (lf 134702523826218) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953526453) (lf 7674755358550294872112) (lf 12953526453) (lf 12953526453)) (lf 134155788124324) (lf 1035947767908483083)) (node (node (lf 12819095703) (lf 7231862342004387381256) (lf 12819095703) (lf 12819095703)) (lf 13624713411) (lf 140753663541424) (lf 1026906483659014172))) (node (node (node (lf 1630343) (lf 1144039658134208596) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 828753600967917590) (lf 1400875) (lf 1400875)) (lf 6376005711) (lf 3277079)) (node (node (lf 11879456909) (lf 1103489670777962516) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 7010555471708161441828) (lf 106114751766673) (lf 106114751766673)) (lf 999920078253867210) (lf 3285391)) (node (node (lf 120409073885339) (lf 134705074077790) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 108864000032838) (lf 1564735) (lf 1564735)) (lf 66528037642341) (lf 864785690750451736)) (node (node (lf 864779649745649808) (lf 7453340364479616499720) (lf 864779649745649808) (lf 864779649745649808)) (lf 11953940565911115702276) (lf 134155586912434) (lf 918828890037256236)))) (node (node (node (node (lf 286739) (lf 1026919679140855860) (lf 286739) (lf 286739)) (node (lf 55528357404707) (lf 828750301761896460) (lf 55528357404707) (lf 55528357404707)) (lf 1630405) (lf 141304358887647)) (node (node (lf 112709673787525) (lf 139646433427552) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390292621) (lf 936831192845123606) (lf 97318390292621) (lf 97318390292621)) (lf 62128917192783) (lf 3309863)) (node (node (lf 12013756563) (lf 1103478676466827296) (lf 12013756563) (lf 12013756563)) (node (lf 3557179428) (lf 891813892429758502) (lf 3557179428) (lf 3557179428)) (lf 17114587343) (lf 85770967646236)) (node (node (lf 86322065875085) (lf 134705073422430) (lf 86322065875085) (lf 86322065875085)) (node (lf 140200551866527) (lf 8781650087062056714310) (lf 140200551866527) (lf 140200551866527)) (lf 16175194343) (lf 6443139096))) (node (node (node (lf 872488965) (lf 1144019866924777536) (lf 872488965) (lf 872488965)) (node (lf 15369281669) (lf 7453376395475658784780) (lf 15369281669) (lf 15369281669)) (lf 13758980291) (lf 3252619)) (node (node (lf 385055) (lf 1103472077786349576) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 7305649331493499338784) (lf 7449468967) (lf 7449468967)) (lf 1794259) (lf 3350935)) (node (node (lf 98966516703378) (lf 134701181108260) (lf 98966516703378) (lf 98966516703378)) (node (lf 12416508055) (lf 8781541985277836836906) (lf 12416508055) (lf 12416508055)) (lf 15504007331) (lf 1035933476472012864)) (node (node (lf 4228112411) (lf 6493947543058389352456) (lf 4228112411) (lf 4228112411)) (lf 141300197695665) (lf 62129856913457) (lf 126451891093528))) (node (node (node (lf 11074183301) (lf 9371972922318135263308) (lf 11074183301) (lf 11074183301)) (node (lf 11879637129) (lf 7674539171474529533974) (lf 11879637129) (lf 11879637129)) (lf 114912724082829) (lf 3293453)) (node (node (lf 1140957193) (lf 1103475376589717516) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446929) (lf 999900283084193824) (lf 62126769446929) (lf 62126769446929)) (lf 122059885166742) (lf 3178833)) (node (node (lf 17593863929864) (lf 1103486374122078256) (lf 17593863929864) (lf 17593863929864)) (node (lf 34088820293658) (lf 882809992917844030) (lf 34088820293658) (lf 34088820293658)) (lf 57731273252903) (lf 8053850123)) (node (node (lf 1318945) (lf 828753600028393480) (lf 1318945) (lf 1318945)) (lf 14161600707) (lf 974947) (lf 1144000075715575836))) (node (node (node (lf 1188959098322862084) (lf 131949449314388) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11745468587) (lf 7453250300183650320406) (lf 11745468587) (lf 11745468587)) (lf 7449731147) (lf 3195163)) (node (node (lf 14026940553) (lf 1103512760522489876) (lf 14026940553) (lf 14026940553)) (node (lf 16174686353) (lf 101166076461092) (lf 16174686353) (lf 16174686353)) (lf 999919527894007962) (lf 3187075)) (node (node (lf 981871590655615122) (lf 1103490773108179006) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 69823350956063) (lf 111063023288394) (lf 69823350956063) (lf 69823350956063)) (lf 16040878283) (lf 1144008871808172056)) (node (node (lf 105563922088080) (lf 6051198665889813790732) (lf 105563922088080) (lf 105563922088080)) (lf 15369609413) (lf 8121147495) (lf 8486529189186280128556)))) (node (node (node (node (lf 1106053) (lf 1080962874669400116) (lf 1106053) (lf 1106053)) (node (lf 10773348923200854310916) (lf 7010528436916257636364) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1630345) (lf 140754603065566)) (node (node (lf 95118293049477) (lf 1080989262948466788) (lf 95118293049477) (lf 95118293049477)) (node (lf 96768634470540) (lf 7674566195271317061658) (lf 96768634470540) (lf 96768634470540)) (lf 12396716465226540220432) (lf 3244331)) (node (node (lf 29138736029715) (lf 1103496268653133856) (lf 29138736029715) (lf 29138736029715)) (node (lf 101716973740181) (lf 101166210678822) (lf 101716973740181) (lf 101716973740181)) (lf 6510329936) (lf 981883683873701940)) (node (node (lf 121506572181645) (lf 6493884492663606050824) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581121) (lf 1071978764487688286) (lf 1581121) (lf 1581121)) (lf 140203907735783) (lf 139646433132568))) (node (node (node (lf 1409392645) (lf 8486529200181396406336) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 828744804740546580) (lf 1368103) (lf 1368103)) (lf 981897982156300482) (lf 3326211)) (node (node (lf 1187975) (lf 134702523547656) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 828753601639006240) (lf 12819243183) (lf 12819243183)) (lf 14698569875) (lf 3342661)) (node (node (lf 1237015) (lf 1103486373450989606) (lf 1237015) (lf 1237015)) (node (lf 104465954128038) (lf 101166881767472) (lf 104465954128038) (lf 104465954128038)) (lf 57731139018789) (lf 105561169854475)) (node (node (lf 6375858207) (lf 6493974564656153624584) (lf 6375858207) (lf 6375858207)) (lf 1153027620231119008) (lf 62129789796400) (lf 6641602571436743295004))) (node (node (node (lf 1105927) (lf 1144026463994839116) (lf 1105927) (lf 1105927)) (node (lf 12416491657) (lf 7674566193072293806102) (lf 12416491657) (lf 12416491657)) (lf 121510062301325) (lf 3244303)) (node (node (lf 2214731785) (lf 1103496267310956556) (lf 2214731785) (lf 2214731785)) (node (lf 11216124835161333661712) (lf 7674737335355692335136) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 51683154083866) (lf 3342673)) (node (node (lf 50031738707987) (lf 1103503966308384816) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911276699) (lf 909834889216999492) (lf 105015911276699) (lf 105015911276699)) (lf 130857387704518) (lf 1144040757645852683)) (node (node (lf 53330676293661) (lf 765686710423339016) (lf 53330676293661) (lf 53330676293661)) (lf 8338874188302428700867) (lf 811059) (lf 9371972895929856196636))) (node (node (node (lf 1187977) (lf 8855464095949909688410) (lf 1187977) (lf 1187977)) (node (lf 12550758563) (lf 7674638250666331865110) (lf 12550758563) (lf 12550758563)) (lf 14027448523) (lf 3178785)) (node (node (lf 7674638256168252833928) (lf 1103478675795738646) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959857203) (lf 7453367401470543560740) (lf 3959857203) (lf 3959857203)) (lf 121510666272924) (lf 98965106622488)) (node (node (lf 1286173) (lf 1103490773510832196) (lf 1286173) (lf 1286173)) (node (lf 12953575611) (lf 122058139566174) (lf 12953575611) (lf 12953575611)) (lf 15973761226) (lf 98964099989528)) (node (node (lf 2885984291) (lf 828743704692031500) (lf 2885984291) (lf 2885984291)) (lf 1026932878448541828) (lf 991350) (lf 1144008871808794668))))) (node (node (node (node (node (lf 155653) (lf 1026919677798547508) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 7674512144379207122956) (lf 15235063971) (lf 15235063971)) (lf 1468229558850871302) (lf 17181868252)) (node (node (lf 1155085) (lf 1035953265466703968) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 7674728322658879438870) (lf 24741897609229) (lf 24741897609229)) (lf 14966972619) (lf 3178789)) (node (node (lf 10134659219) (lf 1103503964563554326) (lf 10134659219) (lf 10134659219)) (node (lf 1532083) (lf 7674755351953225105444) (lf 1532083) (lf 1532083)) (lf 12913153249393756454942) (lf 8053260295)) (node (node (lf 17594132414484) (lf 1103496271203270726) (lf 17594132414484) (lf 17594132414484)) (node (lf 17114341567) (lf 7453376426261984362564) (lf 17114341567) (lf 17114341567)) (lf 69826572574823) (lf 105561169854488))) (node (node (node (lf 1335431) (lf 102262635135034) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 891813890684928012) (lf 125905692565667) (lf 125905692565667)) (lf 114362498449544) (lf 17249067201)) (node (node (lf 918820095555379332) (lf 1144040757646000230) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3288719399) (lf 765696606027989018) (lf 3288719399) (lf 3288719399)) (lf 16174948557) (lf 3244337)) (node (node (lf 46732801155093) (lf 1103475378200330276) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002839869819446395028) (lf 891813892698193962) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6913040483) (lf 98964099989515)) (node (node (lf 990879889489035404) (lf 6051207670890045292552) (lf 990879889489035404) (lf 990879889489035404)) (lf 4362469408) (lf 16040911055) (lf 8053850136))) (node (node (node (lf 9463472261) (lf 112158239785036) (lf 9463472261) (lf 9463472261)) (node (lf 1368227) (lf 7305631310497920057364) (lf 1368227) (lf 1368227)) (lf 44535388872717) (lf 3260681)) (node (node (lf 1433735) (lf 1103496267042521096) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 828755800662294560) (lf 12819226791) (lf 12819226791)) (lf 1728711) (lf 3293511)) (node (node (lf 1252017190627065862) (lf 134701315325990) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12953526453) (lf 7674728336952530599984) (lf 12953526453) (lf 12953526453)) (lf 134155788370116) (lf 126450682986507)) (node (node (lf 10671579287) (lf 720650714149552136) (lf 10671579287) (lf 10671579287)) (lf 5033730115) (lf 132507191877809) (lf 837755300651417628))) (node (node (node (lf 1122439) (lf 1035953265466703956) (lf 1122439) (lf 1122439)) (node (lf 101166211170440) (lf 7305649325995941199894) (lf 101166211170440) (lf 101166211170440)) (lf 1695823) (lf 3162391)) (node (node (lf 5436219409) (lf 1103473178103300116) (lf 5436219409) (lf 5436219409)) (node (lf 12953460909) (lf 6494019616045590200356) (lf 12953460909) (lf 12953460909)) (lf 122610245066955) (lf 3342687)) (node (node (lf 120407194837147) (lf 134703463465030) (lf 120407194837147) (lf 120407194837147)) (node (lf 104466155389082) (lf 909835988728627270) (lf 104466155389082) (lf 104466155389082)) (lf 62129454243941) (lf 85769960259608)) (node (node (lf 87046201075363972919787536) (lf 891813890416492552) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 11953868503918561476612) (lf 1859795) (lf 810742498980167724)))) (node (node (node (node (lf 155659) (lf 98964100350004) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 6051207673089068548108) (lf 12013887651) (lf 12013887651)) (lf 1695943) (lf 69826908110910)) (node (node (lf 81000834017446539126980612) (lf 1080990361923141728) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741830492172) (lf 8781541974282720559126) (lf 24741830492172) (lf 24741830492172)) (lf 16040845519) (lf 3211559)) (node (node (lf 10403111059) (lf 134700510019610) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 828759099599880230) (lf 12550824083) (lf 12550824083)) (lf 14967070927) (lf 810733703893778460)) (node (node (lf 88521223397525) (lf 134703731245130) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325087) (lf 8781560015069509140550) (lf 12819325087) (lf 12819325087)) (lf 13503521126143398363182) (lf 112158239719448))) (node (node (node (lf 1597603) (lf 1080966173204283450) (lf 1597603) (lf 1597603)) (node (lf 15369347237) (lf 101164465848332) (lf 15369347237) (lf 15369347237)) (lf 12175256455500754599946) (lf 3187075)) (node (node (lf 385041) (lf 1103464381204840456) (lf 385041) (lf 385041)) (node (lf 4228243499) (lf 7453376403172240179226) (lf 4228243499) (lf 4228243499)) (lf 1080978823360118928) (lf 3244351)) (node (node (lf 99516339626117) (lf 1103489671851704356) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416606359) (lf 7453367404769078444074) (lf 12416606359) (lf 12416606359)) (lf 15369789603) (lf 105562176651328)) (node (node (lf 4228128799) (lf 7453160220494521352200) (lf 4228128799) (lf 4228128799)) (lf 141300197744817) (lf 9372026984762097385646) (lf 125352379449368))) (node (node (node (lf 10000375941) (lf 8486529206778466173004) (lf 10000375941) (lf 10000375941)) (node (lf 12416508069) (lf 891813891221798932) (lf 12416508069) (lf 12416508069)) (lf 43985633050636) (lf 3195149)) (node (node (lf 1695919) (lf 1103463281961631756) (lf 1695919) (lf 1695919)) (node (lf 35737416622125) (lf 855785095008075808) (lf 35737416622125) (lf 35737416622125)) (lf 1630359) (lf 3244363)) (node (node (lf 13745439023113) (lf 1103490771766001706) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 8191264192615101841456) (lf 1531963) (lf 1531963)) (lf 1892455) (lf 119854821228555)) (node (node (lf 14966579351) (lf 7453223270889304653832) (lf 14966579351) (lf 14966579351)) (lf 14161584323) (lf 132507124760752) (lf 85769960718364))) (node (node (node (lf 1122313) (lf 1080990361923141716) (lf 1122313) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 7674593214670058078230) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 7449747535) (lf 3293463)) (node (node (lf 14026940557) (lf 1103490770289606676) (lf 14026940557) (lf 14026940557)) (node (lf 132504104607917) (lf 7674638258362913259556) (lf 132504104607917) (lf 132504104607917)) (lf 999920078253867162) (lf 3309935)) (node (node (lf 120409073901723) (lf 16443179112) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356244527) (lf 1071965575314260038) (lf 35738356244527) (lf 35738356244527)) (lf 1621357445551800420) (lf 94563637493784)) (node (node (lf 88521290514576) (lf 5534689831825006821388) (lf 88521290514576) (lf 88521290514576)) (lf 13758931139) (lf 2007269) (lf 1080958476085788716)))) (node (node (node (node (lf 548883) (lf 8855473082258443518004) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 7674566187574735667212) (lf 55528894275619) (lf 55528894275619)) (lf 13356277897) (lf 141304358887615)) (node (node (lf 95118293082253) (lf 8855473108646722584676) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119232770189) (lf 8781587010278994346006) (lf 95119232770189) (lf 95119232770189)) (lf 62128917192781) (lf 3326247)) (node (node (lf 14161240211) (lf 134702523744288) (lf 14161240211) (lf 14161240211)) (node (lf 3557179412) (lf 909828290939273254) (lf 3557179412) (lf 3557179412)) (lf 17114587295) (lf 85769960259595)) (node (node (lf 88521223348365) (lf 134706147213416) (lf 88521223348365) (lf 88521223348365)) (node (lf 17114325167) (lf 1071965570348154950) (lf 17114325167) (lf 17114325167)) (lf 17114734831) (lf 125351037141016))) (node (node (node (lf 1409359877) (lf 9371927879724791709760) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565637) (lf 7674737324360576057356) (lf 125905692565637) (lf 125905692565637)) (lf 14698520779) (lf 3260675)) (node (node (lf 647199) (lf 1103473177297993736) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 7453223284083444187168) (lf 7449600047) (lf 7449600047)) (lf 1728707) (lf 3178821)) (node (node (lf 98966046916740) (lf 1103512761596231716) (lf 98966046916740) (lf 98966046916740)) (node (lf 12819259559) (lf 8191264189316566958122) (lf 12819259559) (lf 12819259559)) (lf 1859779) (lf 1035933474257109003)) (node (node (lf 6375596059) (lf 7453178234893030866952) (lf 6375596059) (lf 6375596059)) (lf 141300197630113) (lf 62129856716849) (lf 1144040757645852696))) (node (node (node (lf 13221666949) (lf 8855473095452583051340) (lf 13221666949) (lf 13221666949)) (node (lf 12416508041) (lf 6125039690877872898070) (lf 12416508041) (lf 12416508041)) (lf 112713566560397) (lf 3326221)) (node (node (lf 2214731789) (lf 1103478675124649996) (lf 2214731789) (lf 2214731789)) (node (lf 11215908654132681342992) (lf 101165808025632) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1794139) (lf 3211601)) (node (node (lf 1269787) (lf 1103489672657010736) (lf 1269787) (lf 1269787)) (node (lf 34088820228122) (lf 909831590682116158) (lf 34088820228122) (lf 34088820228122)) (lf 61029808136231) (lf 1080990361923141643)) (node (node (lf 53328528793625) (lf 7231889363602151653384) (lf 53328528793625) (lf 53328528793625)) (lf 15235342531) (lf 974931) (lf 8486529180390187106332))) (node (node (node (lf 1188963496369373188) (lf 139646433427540) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11611234467) (lf 7674611229068567592982) (lf 11611234467) (lf 11611234467)) (lf 6375989319) (lf 3244315)) (node (node (lf 11879587985) (lf 1103469879702585366) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607889) (lf 7305766427282834440228) (lf 132504104607889) (lf 132504104607889)) (lf 14832853197) (lf 3219847)) (node (node (lf 981886983952629915) (lf 1103496270666399806) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11732417495893935505438) (lf 1071967774337515594) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 16040878251) (lf 864790088797028376)) (node (node (lf 105563922071696) (lf 6124985642184786214924) (lf 105563922071696) (lf 105563922071696)) (lf 13758931077) (lf 8523800679) (lf 1026915281094344748)))) (node (node (node (node (lf 1204357) (lf 1144013269855305780) (lf 1204357) (lf 1204357)) (node (lf 10773348927598900822020) (lf 7010555458514021908492) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 1712325) (lf 140754603065534)) (node (node (lf 112710479093893) (lf 9372026978707803340900) (lf 112710479093893) (lf 112710479093893)) (node (lf 95119165653132) (lf 8191075029336124031002) (lf 95119165653132) (lf 95119165653132)) (lf 12396716473473078771728) (lf 3260715)) (node (node (lf 46730922074131) (lf 1103503965234642976) (lf 46730922074131) (lf 46730922074131)) (node (lf 99517816152213) (lf 1071957877524906022) (lf 99517816152213) (lf 99517816152213)) (lf 6510329888) (lf 98965106982964)) (node (node (lf 720662262378037388) (lf 828743704423596040) (lf 720662262378037388) (lf 720662262378037388)) (lf 35738356162593) (lf 132507192058031) (lf 119854821228568))) (node (node (node (lf 2483134469) (lf 1026926276210622528) (lf 2483134469) (lf 2483134469)) (node (lf 1324083581831888902) (lf 7674521155976508391444) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 1679437) (lf 3350935)) (node (node (lf 1302673) (lf 1103486371437723656) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 7231871362397781671968) (lf 16040468655) (lf 16040468655)) (lf 5704925252) (lf 3162439)) (node (node (lf 10256524826167014998022) (lf 1103489671985922086) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 104465954128022) (lf 7231979457584931782704) (lf 104465954128022) (lf 104465954128022)) (lf 57181383442500) (lf 1144019867529101376)) (node (node (lf 10805829787) (lf 828750301493461000) (lf 10805829787) (lf 10805829787)) (lf 1153027620231053472) (lf 62129789599792) (lf 774704903452196892))) (node (node (node (lf 73735) (lf 119854821228628) (lf 73735) (lf 73735)) (node (lf 12416589961) (lf 8191075027137100775446) (lf 12416589961) (lf 12416589961)) (lf 990906280989769924) (lf 3260687)) (node (node (lf 3288473609) (lf 134699570495500) (lf 3288473609) (lf 3288473609)) (node (lf 11879702701) (lf 891800694129475616) (lf 11879702701) (lf 11879702701)) (lf 51683154018330) (lf 3162463)) (node (node (lf 85231410240267290920763402) (lf 134701986414640) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911211163) (lf 936856486981271620) (lf 105015911211163) (lf 105015911211163)) (lf 130857387704486) (lf 131949449314311)) (node (node (lf 53330676293657) (lf 7010555456314998652936) (lf 53330676293657) (lf 53330676293657)) (lf 1613893) (lf 679987) (lf 1035913684256079900))) (node (node (node (lf 106507) (lf 1026940569861783642) (lf 106507) (lf 106507)) (node (lf 837765199746654370) (lf 891813891356016662) (lf 837765199746654370) (lf 837765199746654370)) (lf 14027448519) (lf 3211553)) (node (node (lf 1204243) (lf 134702523662358) (lf 1204243) (lf 1204243)) (node (lf 1482931) (lf 7674728330355460833316) (lf 1482931) (lf 1482931)) (lf 1826911) (lf 105562176487448)) (node (node (lf 18143888236565) (lf 1103496271069052996) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691405487) (lf 1071978769453793374) (lf 106115691405487) (lf 106115691405487)) (lf 15973761194) (lf 1144013269854748696)) (node (node (lf 2886000675) (lf 7010429357724455305228) (lf 2886000675) (lf 2886000675)) (lf 1630279) (lf 991336) (lf 837768494790950964))))) (node (node (node (node (node (lf 286725) (lf 98964100251700) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 8191020978444014092300) (lf 11476983971) (lf 11476983971)) (lf 12027736546106338197510) (lf 2089087)) (node (node (lf 42334217805837) (lf 1080989262411497568) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 7453376400973216923670) (lf 26941055082509) (lf 26941055082509)) (lf 16040714443) (lf 3195173)) (node (node (lf 10403094675) (lf 134700241584150) (lf 10403094675) (lf 10403094675)) (node (lf 1466531) (lf 8191264186018032074788) (lf 1466531) (lf 1466531)) (lf 105785658228184424664121374) (lf 9060679704)) (node (node (lf 17594132414476) (lf 1103503967784779846) (lf 17594132414476) (lf 17594132414476)) (node (lf 140200686117039) (lf 8781541999571487998020) (lf 140200686117039) (lf 140200686117039)) (lf 62129856897071) (lf 1144019866924613656))) (node (node (node (lf 1597575) (lf 102262635233338) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 909828289194442764) (lf 125906229436579) (lf 125906229436579)) (lf 1663051) (lf 17248952513)) (node (node (lf 918828891648401540) (lf 1144046255204139120) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4228259887) (lf 7453277323980437848090) (lf 4228259887) (lf 4228259887)) (lf 14027432081) (lf 3260721)) (node (node (lf 46732801187861) (lf 1103478676735262756) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098979476296204436) (lf 7231979454286396899370) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 15504023779) (lf 1144013270459334708)) (node (node (lf 1302559) (lf 6272568599774962565128) (lf 1302559) (lf 1302559)) (lf 106115691389105) (lf 16040911023) (lf 139646433230872))) (node (node (node (lf 10000343173) (lf 981896877006602316) (lf 10000343173) (lf 10000343173)) (node (lf 1433767) (lf 7674566191972782178324) (lf 1433767) (lf 1433767)) (lf 43985633099844) (lf 3293449)) (node (node (lf 1695879) (lf 1103503963624030216) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 7453250305681208459296) (lf 16040452263) (lf 16040452263)) (lf 1728663) (lf 3342663)) (node (node (lf 1237139) (lf 1103512761730449446) (lf 1237139) (lf 1237139)) (node (lf 1515701) (lf 7453376415266868084784) (lf 1515701) (lf 1515701)) (lf 134155788370084) (lf 9060679764)) (node (node (lf 12819095707) (lf 6272631650169745866760) (lf 12819095707) (lf 12819095707)) (lf 5033746499) (lf 141303419117745) (lf 864776898415689756))) (node (node (node (lf 1237127) (lf 1080989262411497556) (lf 1237127) (lf 1237127)) (node (lf 101166882275464) (lf 7453223278585886048278) (lf 101166882275464) (lf 101166882275464)) (lf 5436465227) (lf 3211543)) (node (node (lf 9731940489) (lf 1103478675661520916) (lf 9731940489) (lf 9731940489)) (node (lf 11879686289) (lf 7010528450110397169700) (lf 11879686289) (lf 11879686289)) (lf 122610245001371) (lf 3309929)) (node (node (lf 102814874558611) (lf 134703731900490) (lf 102814874558611) (lf 102814874558611)) (node (lf 102816283967642) (lf 936857586492899398) (lf 102816283967642) (lf 102816283967642)) (lf 66527500755045) (lf 1144000075715018776)) (node (node (lf 106113677910173) (lf 999900281473581064) (lf 106113677910173) (lf 106113677910173)) (lf 11953940561512599404548) (lf 1859763) (lf 837764096744439852)))) (node (node (node (node (lf 286731) (lf 8486529193584326639668) (lf 286731) (lf 286731)) (node (lf 15235113123) (lf 7305586270103599759372) (lf 15235113123) (lf 15235113123)) (lf 1892551) (lf 69826907979838)) (node (node (lf 81000834017453136398098442) (lf 126451891093600) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26391299260428) (lf 7674755344256643710998) (lf 26391299260428) (lf 26391299260428)) (lf 8781650092566125297862) (lf 3227943)) (node (node (lf 12013723795) (lf 1103472079396962336) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 855785095410728998) (lf 1482805) (lf 1482805)) (lf 17114587355) (lf 85770967351324)) (node (node (lf 88521223397517) (lf 134704133898320) (lf 88521223397517) (lf 88521223397517)) (node (lf 17114325179) (lf 8191291226307494019142) (lf 17114325179) (lf 17114325179)) (lf 13503584177088541343790) (lf 1144026463994478616))) (node (node (node (lf 873787397950718084) (lf 918839885153534016) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12148056197) (lf 1071957875780075532) (lf 12148056197) (lf 12148056197)) (lf 120410416455883) (lf 3195139)) (node (node (lf 647185) (lf 1103466580228128776) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 8781541976481743814682) (lf 7449468971) (lf 7449468971)) (lf 1728595) (lf 3309887)) (node (node (lf 810733704834072708) (lf 1103490771363348516) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12819308711) (lf 7453376411968333201450) (lf 12819308711) (lf 12819308711)) (lf 1892579) (lf 981890280943468608)) (node (node (lf 6375612447) (lf 7674521149379438624776) (lf 6375612447) (lf 6375612447)) (lf 141300197744801) (lf 1974385) (lf 1144039658134208536))) (node (node (node (lf 11074117765) (lf 8855464088253328293964) (lf 11074117765) (lf 11074117765)) (node (lf 11208532105) (lf 101165002719252) (lf 11208532105) (lf 11208532105)) (lf 114912724082885) (lf 3244301)) (node (node (lf 927837191354318982) (lf 1103472078054785036) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 62126769446959) (lf 891813892027105312) (lf 62126769446959) (lf 62126769446959)) (lf 14967005383) (lf 3260747)) (node (node (lf 18143619768329) (lf 134701583761450) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638576050203) (lf 8191291214212866113584) (lf 34638576050203) (lf 34638576050203)) (lf 61029942616135) (lf 126450683084811)) (node (node (lf 14966841503) (lf 7674584199774221926408) (lf 14966841503) (lf 14966841503)) (lf 15235326147) (lf 1153054011731607728) (lf 1026906483659112476))) (node (node (node (lf 9739988966106397196292) (lf 126451891093588) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10994466657705893576714) (lf 8781397859094644441110) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 5302214727) (lf 3326231)) (node (node (lf 10805715081) (lf 1103496267847827476) (lf 10805715081) (lf 10805715081)) (node (lf 12953460881) (lf 891813892295540772) (lf 12953460881) (lf 12953460881)) (lf 999920078253801626) (lf 3342703)) (node (node (lf 120409073868947) (lf 134706147819630) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244511) (lf 936859785516154954) (lf 35738356244511) (lf 35738356244511)) (lf 1621361844068098150) (lf 94564442800152)) (node (node (lf 105563922088092) (lf 5682263784414951669772) (lf 105563922088092) (lf 105563922088092)) (lf 15369543875) (lf 2007221) (lf 94566053740588)))) (node (node (node (node (lf 548899) (lf 1035926878395613236) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 828753600296828940) (lf 55528894341157) (lf 55528894341157)) (lf 1712327) (lf 141304358756543)) (node (node (lf 112710479126669) (lf 1035953266674679908) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390243469) (lf 999881587628425238) (lf 97318390243469) (lf 97318390243469)) (lf 62128917192721) (lf 3162411)) (node (node (lf 7748434236364146507923) (lf 1103489671583268896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 29140413874196) (lf 936849888703545382) (lf 29140413874196) (lf 29140413874196)) (lf 1144036915530023070) (lf 864790093561856052)) (node (node (lf 121506840682645) (lf 5460866824533992112136) (lf 121506840682645) (lf 121506840682645)) (node (lf 17114325151) (lf 8191291228506517274698) (lf 17114325151) (lf 17114325151)) (lf 16175194319) (lf 131948912214040))) (node (node (node (lf 2483101701) (lf 105561170116672) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436549) (lf 8781541968785162420236) (lf 125906229436549) (lf 125906229436549)) (lf 14698537163) (lf 3285391)) (node (node (lf 647215) (lf 1103475376321282056) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 7674584212968361459744) (lf 11879702699) (lf 11879702699)) (lf 1728659) (lf 3195205)) (node (node (lf 810733704834072708) (lf 1103478676869480486) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12819259543) (lf 8191291210914331230250) (lf 12819259543) (lf 12819259543)) (lf 1859747) (lf 1080969472745799744)) (node (node (lf 4228112407) (lf 7674539163777948139528) (lf 4228112407) (lf 4228112407)) (lf 869299194036617376) (lf 62129454063665) (lf 131949449314328))) (node (node (node (lf 13221798021) (lf 1035940072535146572) (lf 13221798021) (lf 13221798021)) (node (lf 12416589989) (lf 828750302432985110) (lf 12416589989) (lf 12416589989)) (lf 121509793849485) (lf 3162383)) (node (node (lf 3288473613) (lf 134702523580428) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795126800) (lf 7674728328156437577760) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 52232909840411) (lf 3244369)) (node (node (lf 50031738724379) (lf 1103490772168654896) (lf 50031738724379) (lf 50031738724379)) (node (lf 32438948806682) (lf 999903583229689918) (lf 32438948806682) (lf 32438948806682)) (lf 4353927054535982596134) (lf 126452897874022)) (node (node (lf 35736342732825) (lf 7453250292487068925960) (lf 35736342732825) (lf 35736342732825)) (lf 14161633475) (lf 974899) (lf 8855464061865049227292))) (node (node (node (lf 1188963496839159814) (lf 119854821277786) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12550774955) (lf 7305703369191469744150) (lf 12550774955) (lf 12550774955)) (lf 7449731143) (lf 3277083)) (node (node (lf 14027071633) (lf 1103472078725873686) (lf 14027071633) (lf 14027071633)) (node (lf 8855301943827497320592) (lf 7453340379872779288612) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14832853149) (lf 9060384779)) (node (node (lf 981886983818403986) (lf 1103503967247908926) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11732696719620923834398) (lf 999913478834339920) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 16040681643) (lf 98962489376792)) (node (node (lf 1335331) (lf 6272559594774731063308) (lf 1335331) (lf 1335331)) (lf 15369543813) (lf 8121139304) (lf 1035922480349102124)))) (node (node (node (node (lf 1335429) (lf 864793391090106426) (lf 1335429) (lf 1335429)) (node (lf 11611185315) (lf 7674638245168773726220) (lf 11611185315) (lf 11611185315)) (lf 14027366537) (lf 140754602934462)) (node (node (lf 112711552835717) (lf 1144039658134372452) (lf 112711552835717) (lf 112711552835717)) (node (lf 96768634421388) (lf 7453223280784909303834) (lf 96768634421388) (lf 96768634421388)) (lf 14027448525) (lf 3309867)) (node (node (lf 46731190509587) (lf 134700912672800) (lf 46731190509587) (lf 46731190509587)) (node (lf 101716973625493) (lf 8781541983078813581350) (lf 101716973625493) (lf 101716973625493)) (lf 53332622835744) (lf 1035926879402246196)) (node (node (lf 990879889489084564) (lf 7674512142180183867400) (lf 990879889489084564) (lf 990879889489084564)) (lf 4362584112) (lf 140203907735759) (lf 125351037239320))) (node (node (node (lf 4630618117) (lf 9371981922920320254016) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 675621314945531924) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 44535388921925) (lf 3178761)) (node (node (lf 1433745) (lf 1103489669972656136) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 7305658338692754096160) (lf 11745452199) (lf 11745452199)) (lf 5704925204) (lf 3211591)) (node (node (lf 10256524826167014998022) (lf 1103490771497566246) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 101167016493206) (lf 7453340386469849055280) (lf 101167016493206) (lf 101167016493206)) (lf 57181383442468) (lf 1035940071326973963)) (node (node (lf 10805829783) (lf 7231844327605877866504) (lf 10805829783) (lf 10805829783)) (lf 1153027619828400288) (lf 62129386946608) (lf 774704905868115996))) (node (node (node (lf 188423) (lf 125351037239380) (lf 188423) (lf 188423)) (node (lf 828759099600830600) (lf 720658410730946582) (lf 828759099600830600) (lf 828759099600830600)) (lf 990906280989769868) (lf 3293455)) (node (node (lf 5435957257) (lf 1103464382010146836) (lf 5435957257) (lf 5435957257)) (node (lf 12953460911) (lf 8781541979780278698016) (lf 12953460911) (lf 12953460911)) (lf 50033282596890) (lf 3244383)) (node (node (lf 85232590831888008332066826) (lf 1103512762401538096) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 102816351084699) (lf 999906881764573252) (lf 102816351084699) (lf 102816351084699)) (lf 127008761233574) (lf 774704900767711256)) (node (node (lf 87045020344130017658339344) (lf 7231916385199915925512) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 55531042021443) (lf 2007267) (lf 1080949680529866780))) (node (node (node (lf 221195) (lf 9371972930014716657754) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 936849887629803542) (lf 1417261) (lf 1417261)) (lf 14966989007) (lf 3244321)) (node (node (lf 1543675923) (lf 1103489670912180246) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 7453376408669798318116) (lf 12550840499) (lf 12550840499)) (lf 53332690034767) (lf 9060384792)) (node (node (lf 18143888236557) (lf 1103503967650562116) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200686117051) (lf 130854232637544) (lf 140200686117051) (lf 140200686117051)) (lf 15973564586) (lf 102262634922008)) (node (node (lf 11208532131) (lf 7231790286609372577804) (lf 11208532131) (lf 11208532131)) (lf 1468216364241534982) (lf 2105589) (lf 864790092555223092))))))
set_option maxRecDepth 524288 in
private def p24122 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18c1ff440780c6101a202c06308090906030824084870184121414580be05120a0c05f0281050e02f8142827b017c09e4429810610a2045c07d0115023e03e808e888f12542234271810209c2216c08308591a2637886888dd31bcc639462b8de618aa364c6f30d911ace35986ee8dcf1acc37446e58d661b9236dc6b30db51aee35986ba8dc71b8c37646e18dc61b9a35bc6eb0dc11a0637586808c5f1bd431746878dea1ada31dc6f50d0d006631d80188c6b18d400c462f8c5e0062315c62b003101be06d805d00dd331e1a781b3055a0dd2600c06118013066081805f183133160d48cc48a8f17b42a343258bde0c922a2c5ed0a89152e2f6854a8a9317b42a443238bde0c8a193c5ef064d0c862f78320978f17bc5e34c3d8592310a34bc69704dd01be61e806e998b01fc080817d02b9330e29a802e998318a43024c21854e03841ce82d48cef02040d9834f0cee057234ccc210d3132fe0e181ec8cef19dc1384cbd8a2e1a7625984f08cef1a7433b4cbb984a1abe37186ae997318041dc46d18d661b42338c6f30ce132de12a8342996b03fc0a5813c996700ac1fd4cb183923292657c1bf019d310601683fa97f7310413840b9817216d45fd4cad8a76225211fc061047d32ae0e683428cbb197405c4ca981f2329e23e80ce994b03e4651c47f019d192e325808c9943122c06742df85be033a64fc2e1019d327607880ce993716d424d41df873a077a64cc4cb0685325e0408632992b1af431f40a381da028a32cc0b90d961962649c3c7085930061558c0099231afc365c6f50d95323e15b80ce8caf017405c86570de618fc03980071805323607a81ec991701440524c8981f2321a360c4cb067d196e05c86570cb61bcc378863f0d8201c400483fe990b02e432b865b0de61bc431f86c1190a0ffa643c0690572033a622c1b300fe3112642c00900e5320e019808c986303742378c309903119c02e8c2898ff1b4c24d4c7d81d6174263dc4a9019d198633080b88a17182428543798c120de263cc0b90cae1bcc31f807298ef0144051413f80ba053c09f4bb38a322eca63ac6430dad30c602e8c3098e7195c05c4bfb97f60b62601cc03047d31c61b5834298d301746344c6f85621a4a636c6430d4931ae06d807780ba01da634c03700dd319e0a780db054a1a4a632c05d17f1318e02e803900e131861ce82d8981b146424e469380ba30943718693047a004c0038c0c984b0174323866d1849317e02e814f0285304605c8c1103c918c600c80b90c6218ba34fc6e30d3d316e0d9807f18b51ae637886b898bb080414d46c78d661b1a62dc37502ba1abc37186788c97192c05c4c598cb202e231bc34f017218dc0ae4bb3817212745d98656987b30f40ef4c5780ba034c044807118ab190c327426d869e09b2629c08104d931461b8839e8d3b1bac34e4c4f8db61acc32a46538d3e1b8c3294c4d896212fa32fc65f0171312e17d8314979f122c26946978d2e2f3c16a4c4985f60d5a623c24d06852fde0748bf6988b040c3194c438902033a31ec0e70c79310605c86310d3130fe37986968d1f1bc43474c3d8cfe190e37886429877053c0ef463380be18ca334c2fb062518ce05c865b0c6619a40a24c398d32308416b464d8dea19325fecbfd05ad30de37a869898570184615464b8cae1bcc3254c3581da1164345c051014d18f602280a28c73011402381a28c5b1b1c05c863d0cc1100634586930c5a18e431f86c5080130ce32d80b8986302e432b865b0c5a18cc31f86c1080310040394c2f8de21b02616c6930dc61b12615c1fd047d30a61e38406984f03dc0f94c2580de001409e4c2381120b543268c218dea1a8a60fc47b019d307637886688d5318e43544401801210025fbc19517ed1996379866497f301bc05c8bf90c7d306e3758676980f018460380b8981330243454c19836204f260bc2c5067d3056379868a8ce71bd433946bd8de61af2609c15f0d9f02e431bc6730c631bd432c400b82be19cc33b86310c6e196436780b9001610a2603cc070cbd30465fc867a981f02e432d86330cd204fa335c66b0dd61a42606c13d00de302e3328c098de618fa603c23d180b18e43494c038d2602e431c865e980307f411e4bff85aa2ff605c8bfb8d422fe6379865697ef01340514bf58be218325f9c5f50c192fc62f885f897df0bbc1df4bed8bba136a5f5c09708c52fa60ab818497cf17c43074be38bde2f8a5f2c2cb073d2f8e17e832297c32f0c0174bdf8962136a5eec1dd07410bd60ed83a085c70bd417180ce97b7177c5d34bd9858209f25ebc3e500321ad4379862a97ab13d421a845c899f13442678116975f18040f781ed03820ee242ac3d1175d213e2f7834b06412136426884f0aca15ac42b484f90b2159c42a484d90a2213c2b4884c97a70b5c5e8c68b179f1bcc3504bcd8c4a18125e5c6c317931bac3354bc785fe0c825e2c0c7005d2f0e10182050bd52f062e485d1057a2efe24680ce977b140428f4bbb81de2ee60df81ec8dbb1bcc36e41f5820a04c20f7c1f5017a07ba5dbc499176b1af45d9c6f30da52ec615e85ac975f120c21d4bad8bde08c42a54ba987962ea25d5c1c308fe145a5d4c44f08f610ea113c237044e00ba5d3c4f90c092e96103827c974704540b94ba18bf6175c1894b9f85a216fa5cec2d10511) (q (ReplayFast.packedGroup 6 0x10d42304de58a4a14f26f1c0870899378628084d89bbf028414d4ddd87de0fdc0174cb3803a32ca6edc40f0abd34b669680729bb313f428f4dd78bca134a6eac3e10a79374e27c845e9ba3160c3064dcf8962049425f4dcd8c4a187a6e5c0331aab11bc6aa4dc98bde18126e3c50109b5371604082a30cbd10b623783c7080e32442164dc381f212b26e0c473078e15542034dbf810611c43744aed81ba037c5764dbd81d60a4c0534dbb838e0d740b84db981ea365a6dbc0f51b6b070c0674291856e0a44100827c9b6728b401d8a4e9b63110421f89fe9b5f0b441cf4d439a860ffa6d6c0f701d228126d5c4691aa210126d4c0330882022a6d3c4d70851194e141865298a7014c09a46538112194c6294da5983619440454da399a6193a6d0cc550111367e16080ce9b3b03fc08189ee9b37044c0bc4d998c5e19026cbc1c1019d303e02f8c0e9b2b015c0174d938a6217aa34cc2a305aa1a646294d91854607ec140826e9b1f11dc2a784069b1b16d416c4d8b86ba2f626c4c36b04d60d826c3c0eb014d36161bd830506c1360e27c80a10349360621f851a9aff149429f4d7d85ca0efa3acc229064104e60838170826704e400e813286ab0d543ac4d7b81da12b26bcc5db0a8135de07680a69aeb140428e4d7384ee0d9a6b8c5290af535be0b58cc9860a0d8a3a2c4f50e891d6e106820f0bd50d561aa875b0eab17c42fd474b8c4e0bc41df473f85820e62394c6270c09137625f85d50bf50dfe0ee852086af14b4664435586aa0d5c287874a86af0d5427e84dc86ab1cfc3a5875506aa1d642ff837f0bd60d5c394838f0c4215d41b0435780fe02041ab85d70bf50dfe03f808105f20c141bf475580fe020c25784de8e9f1244290473f89660d5431187550e9e1804041807d09d610d4224873e9adb05ac6b5c4b309d935a62d080ce86ab0d543a74d67824e06223a2c43509d51cd62f086048e430dac1d0471184ee15f21bfc3570e510d561aa87450e960dfc39a87210e5218142f08d610e2205ac28784ec9acb14a42a3437f86aa0dfc39487218c0a01fc04085ef18921c821bfc7450e960dfc287861e8e8b01fc0418d5f0e89358e13b836086ab01fc04183551aca1c421aac3551ac21cd21aac3550e520dfc30f861d09fa16543aa8d6309bb01fc04184dc9acb13dc3a28d5f0e950d5603f808301020d541b5861f0c3a13f42ca84dd0eaa358e3a58d6309ea1cfa6b1c08300fa112624a84489ac301fc03e818783b6061a6afc4b109bd357603086c5185e3014619800f047d356e07480ce9ab313d42784d578c9a1afa50fc0df01a6037450f4d55878e354e2038d51992a01ca6a7c1c301ee328a5d7c05f175e2f2c0a24d4d854e0e741ba4d4b8072352606e80729a8f14bc2bd4d45854e0e7432f86af06e9350e64a80709a8301140524d3f8a1a12cc2754d3d818214bc679458d8b62153c2c64d3b836e04f269cc0d9007e11140464d3782e205d408a84ea98730a040fd8c389a6b06fc1d581f29a17342c0ca81ee9a6700dc0394cfb99f616b2661c53719852e26699846b08ea2e22699cb9708d22e2a698c05304c9342e1d88bf7032a013414b8d0a87a70f541e985ea9a5f1b1c1ff463781020ab431b4bfb81020ab41a78bfa9a5b302411f4d2b876a1812694c59f0c35349e25884d899fb33f41204d2585fa0c82691c46b0dd13486019844500e2347e62a808a9a3b16a430d4d1b8a52151268cc5950afd301e15581fd0102301a657c067195d171e2e386049a2f14942a04d158c4a1872689c34f03660572688c399060a0d9a687c2bb039e3292686c1cf177d342e098813902120c82684c5ad0a5e1602683c3c307fd34162cb80ce987b072c0338c3c8cfb0784045864d0cf9340e11f8017080d33e62468cf89a030a942a885b30b192efe1648bbe99ff14a42c04cfd985a101267dc52f0abd2d962668b6499f318646794cf785f60d42665c4450115116e6658c68833703b40cd845b014933d600483fe97a70a942a885b317a608fa201c6950d8e100a63fc6e918fd33ce16485ac99e300a411c4cef8256088401746178c2e1812676c5810a5214dc11c4ceb869a0572674cbc30471339e0398c0918013396321807299c718fc60a823c99c3154c6398c2a99bf154c66ec3c3080d336e1648ca099b312942e84c39854630e41374615859218541cc4cd78052043c191823897b70fcc5ed854499ab190c03b4cd38c8601c2037c1a902fa00d40374cd181c2053c08180710c7e199409f463d82f618f234bc081050207ec34b43cf879e0f342f54ccf836a1ba2666c07118163062665c63f0cca04f2611c0d7007a0a1c6114cc98a5600ba65acc1d02891a463488bc9028932a60a78c1899271a3c11e4c83848631ce616840698cf040c0a2400b8106002a34bc2a30d2d308e03e8c228c9701f43254c0380c2300a618c0831861100603184008cef0ab433b426d810209b2630c0df093130362358c0c98af0a9c6304c458106324a285c4790a1530a61588c44975f11c461446f580fa315a379c4f9175d1bc60d58cb48ddf01ac654413f835604fa376c1ab18cd1bae03e8c8280e70174039407580ba01d2038c05d00e1057603f815c847b018411e408d80fa0232137c08104dd057e03f815e82c301fc0b0440380c6100a044c07d011110ae041842a87ff) (ReplayFast.packedGroup 6 0x3d0c1b04f4d81ee2faa7a5c06500d602ec06384ad08493d267a083631e8f07040cf4f4586c63d0e185830d005d3d060cf81a301d207ca79fcb7116be110c5154f199e320c4a79ec15509bd3cee2ed83129e730b447844f3782aa3cd6182838f06c53cce182838f06c13cc630585b10a353cbe0438eb29e5b0b447734f2b85a216f218bc127062d3ca624a8e289e4f14043074f2583b20612789cf13020e0d9a296c5e706c1088e29682230a8d388671085fa9e4714b411285469e43021c0c34f1f860a0e2c1b04beb89f22faa6bccd7906253c761f084bc9e3709247374f1985f20d8278bc4a51c1d3c5609284dc9e270c1476a4f118bbe156a787c6e10d893c361f08e828e43074c3904f0b85e61742784c3a51e120a3a5f2c36b17c93c260c183189e0f0bc41dc4f018c4e3c02773c1db07490c5e25f84c30bba0f7477383169e0b13a42f54f03819207aa780c2f119b13bfe10b8e969dfb074c1d24c9f85e6327a77dc5f30bf5359e0438d669df3049c7424ef79ba2172277ac4f702d618142f084ec9de71d543ed4ef1890e033a777c30506f60d8a146c0870519112e043844a9ddb013c0524eeb85d20a62774c2490abd3b9e108854a9dc3049c7704ee5897605bc2764ee3810a0a7a741ce8309813b861f084c29dbf049c26e4edd8bd20d8a74ac3cb1d293b6e1828ed9871a0d8276bc1cb09a53aae75581729dab0d9c769c361038e05ca768c07f00fa359a767c34906813b360e383989d9700ac01081349d93129c0674ec7896a00ba762c2490ac13b0e07b81a09d83189430d4ebf82ae312275cc12718950f661ec8eb89bd715a46f54bf58b0a2fd275ec33d1d77071408681729d730f2c2a24eb7871e188275ac38f0c3d3ace0ed818a9d6314942b2853c9d5f12dc2f54ead89623782755c4b7028e134a754c0e518fd3a9e175829e9d4b0b9414f4ea380ae118a750c3f9046a152274fc7df024e21ca74ec58517e53a6e0de80ce9cb30bb472c4e99824e0c5274bc12706313a5611685489d27076c748c37107413a3e116854a9d1b08b42a34e8b824e130a744c1db03093a1e0ed88409d0b12fc741c5dd0629306e06f8c1a84db0a9c1364cef845e33ba31bc1b30c6d2fee0d98bfa99af041466b4e818ace37aa33ec0d50cf937de06f8df69b1b03946c64dab81be36aa5d7c1b9175d163623b858c9a6b03d469a4e31807a38c271bc0611c6d05860da81609bcf13d46f34ccb81b2332a6dcc2bb1b71348606c8d2080df05440374c0d81c6303262bc0e118ad31162378c448a1706ec2854e7989ee39e2214c467085139560e48e549c6b00ec71a4e0f89f2383a73fc5651afd35b627b8d6c8de3017c37846eb81a61baa735c6251cd5066e026819a974b0afc5d24e7d809e08e273dc555080139e60b584ee9cef13b42f483669ceb01fc0408c489ce7123416180ce9ce3046418c4e6f860a0cea736c50f0c3539ae1c2861c8cb7196c00180111a8539a66a9824098df053c6374e6781ba1002732c5e9067d398e1408c208803354c2004e61891a073c30c85169cbf143c6b5479787c2378a3c5c7ab0f160f843cb4e5d90de0f8442b46f580661bd25dfc06501ce2efa6a0c0e71a81396e0e481388a6714cc0174e598c4e173a214c3c5087e10a272bc0430a760f9a72ac48509ce145a729c535086615ea728c2770531393e03f8103036218c2672c55519c939360c780a49c9712bc25e467d807619f2724c68d0479391e27381729c8b17842694e43835603846074e418c46181271fc0ff0279324e0fc82a51c7e324c3274e3f850e022271ec1b9027938ee16883a49c7313d422f4e35830638d271bc08103fa18ba71ac0d5011519f60c1867c9c6701ac034855e9c630a1c0464e2f87661812716c6cb08551b9633086e50a0938ae0fc823c9baf01ac0338dd69c53076c2904e2781ba0a943748c0f0c7e00140384e25842e0c62615c2ab1855388e011801b0bde04d2710c5d70629387e3618c2f179230cc006813c9c3b149c2a34e1b83561a4a70cc4dd0e852fe60198bf89c2f171c1334e15964a0a0c59c4e138be2182a708c4350af5383e05084629c1b0f1c2144e0b896212f2704c0c3017607cc5214d53802e001c6a94a4380ce01945214e078c7e1af41ff4d579aae022a702c125098531b663682d698e30be46384e038bea295e2c2860a948728ec521899d00ce01944d5c14b1355290e0338a3b00ca26f251dca43029e054451d4a439486053452b46918d2208fa4cfc9af0296267a700c4f702d6067a386c14f02a228f22cdc06b00d2166c2b046f98e1a1be26ffc4f70c0937f6034806705fa0cfa6fdc06b00d237e6293855e9bef191436183ff001201c26a6c1ad1a9934a660581428803100411f4ce5856608fa60dc4990d9b339436b469f8d721b3233cc6231a51194e22a8651879610ea136c34f050609b40ae80050026194a136c67918361a7c328826d000e02220b0c4d702c10de60dd82b506f1194e151865298cf06c46334df580be06e432f4df3896a0f642f54df180aa0fea6f7c1b702891e562b985ea8ec7048c25f46fb8df61de43b181250f951de609081270f291bee3bc87c10246201237cc6f90dfe049c37d470d9bde1c34092870e9bdf048c09087189bdb021c0c54deb8be617da6f4c5d5097d37361c28dcc8bf314fc2e985f89bcf))) (q (ReplayFast.packedGroup 6 0xf5a83fca1f006631e252ec1b1035206d452e507d81ba038407289c2934706c40d489a283c714640f14acb81be036c565507b873a0a9c611469f878a10ac34f83e69fe701147f94f059e0a0d9a7f2c52f1fc941e6229804d1aed41de1a38d24a0eb0b0c7ff5073854a41c62a98d5c9907154c1588c82954b020403f8aa49cf711dc73d506f81a601ca7c0c5011f02182a836c625070e187a82cc25320b11a9e34086a68eb71d6c13e506b890a139c3285069838e0d7469b506789aa1214328506589aa05ca831c75b17b1418630c856298230a9c608505f878e11bc203505d806601c282dc0870ee1416619c8333076d150e2a1904681730aa405c469983f60a0434c469793f227cc34b89f6a0af052c4fd50558d761952829c0ef037e07ca828c047026935766ae84070022300e00b8c029073414441c878703b21f22828d0510fa6075c3d3505183ba076c3b3504f886a3562826c0dd18da01ca620c057188208e2825c467093541262078ee8a08f015c11c5045890a10ea821c52f0ab9410621c84eaa07f1d543e8503d868a2f8a81dc3451a4940e6072846b17fd40de31383bca06b015c3584d7b88a635ea7dec50f1f7926de06e80e5136d399e1528e66a06706f407b8c1ea0630664302502f831e06f40b880231ab540b60728c9aa0570f14021863498f3017463c502981ca0b5c24d86db0d55409e21f8e56a04b06e471f502388de0f1c1ff420f84fa083c2bd5021875e181280fc1b902894076076847b08a60294010843aa03714a42be50198b2a172a80bc4950a3d3d6e2ca857c9e970dac7ad4bdb97b63d2a80ac0d31aa90db61b6839ea02708441324f738a5e1c42639c4f71ee51d4623b81f918e51d06213857a86a70bec1a9471d80d6019c25990128e0340443a0871d0ea23c5438050138a1e134a808c3471bf9403e0a6814b1389403603480672017179c19f4d999b3201ca804c6230c39401e1358298a00b01ac03480670abe179c1a150038e2209dc2964df788d237da6c6c2a91b192e2627e8b889f5b02847d64fa989ee3ea25dfc1cf177d38c606b8e30875b13dc1d64c9381a6324a6a2c1ad1a89387e02f8e1e985b30b41214c738aaa31cc6724d43829e37dc5e4813f002a00146a150018a8a088c6ee4fff81ee310a1d1c2d1074535a609083148b3f167c6b4476389621d8a7fec2bd1b6d0e1e1c48387019d3a9e04a8ea69ff7014402a819c9f8708c41a38fc29ff3051c19f4c47988e0cf27fbc47109ae38327fac5e906793abe7d78eae9fe7039c053426d81ae09b27f6c4f71fd93fc62f3833c9fdf073c1cc4fed9f5613c469f81c9019d3fae07982669fd306940d0810718a53f9e02a8134947707040ce43db805e059c7a24237896a0f6a113c237044d26ae18181a4933b28ec4de89ab13393f962c9857c96c707047e281f296bf28a428c8a1296a72d4c5af860916c53f8e0e783629fc33ebc7af43ad82d20eb27efc2b7057a15f27eec0570a89332e01f8cca9fb70bfc1914fd9838e05e2358c3cb005d163e2c786b30d610f66294857d0b02165c1ec843a9faf0bb414f4b8988e22e221ebc3d70875316e1568c5a9fab052419f4c5b869e316a7e9c2fd0bd53f4625b811682cb05942764fcf806e36aa7e5c8250cd2201a113c22706023f2a7e6cfaf0bd53f2e09583229f9300d40384fc19f8235c27e3c33f022217aa7e2c0bf017a0e627e1c5470bce0c827e0c5810b3209f2181c12b005d0c061808303005d3ebe1838fae865b0cb42f54fbf898e17aa7dec4b31f553ebe184802e9c4f01847134f419f5e3d027ddc4b7061217aa655ce611956145a7dcc61117e62204280888e9f6f02846e9465b80c6196a1a8c37106a13ed6084810b0bd53ece06080cb03e53ec662981a29f5f070c0cf4fad89f211827d5c4f709d53e362948e8c9d2b2d041a78aa89cef07f45fd4dfb86e23a721d6c4bb09d90df60a484d285d714a413b857d05d60df40b584f71cee0d941648619039e34421bec3ad04ee0284116829c85d714a413b857d0bda0bac1be816b09ee39dc1b287291a1a37ec67c437d875a17b413b85290b0215f424382eb06fa13e47508ddf08663e345e68f431bf62ec21d6c2770a5216042be84871d2a10ea1bec36706c2058c0b5837d019e009c21d8bdb075a377a175c09505d60a6a40ac5670ad620527d4c16b09e13bde2f88ef69f4f3e541904fa581b601ca7d1c7f9042e206a7d0c39302c60d8a368c6d10855316e0808c5a9f3f16dc5fe45338bd614c629885329f3b0c4c7cdc15517d93e661a48f078c4e3c1a7cbc4fd0a393e56110822f005d3e4e124840b8a62102c2af484f8422213a7c8c16b1ddd3e3e280879c9f1b189c5d34f8b989e12627c4c0e50b6a0aa45fe4f878c462e9a7c2cdaf10e53e0e0aa819e99e3014c6784f818baa136a762c40f1d893dfe24a85209efb0f4c6f984b5079e14c41ed4f7b824a3a127bcc12506313dde1688f589d93127c7644ca180d632827bac21706253dce0b58f489ee3013409a4f6f819612b27b6c4b508120f6a7b5c4b50bd53da62138d5e9ecf077428e4f659bba15127b1c24d0abd3d8609283149ebf12cc2f54f5d8232067a7adc4fd0c3d3d660ee83a49eaf067c0d180e9014d39be1bd8e6e9eab12c46e34f538466152a6b6c50f1ad93d461f8854890ef21dc25888609e9f) (q (ReplayFast.packedGroup 6 0x1e41cb85590826346c20b841b03960e0c19781c106d6160c16585c30ed204644ce8209073e1e1a3b4c2090ec20e7c41f8e8110851d8643584dd113d115e3ed886b0ec621fa1fac833106a1d8c3e4420b8efa1d9c3dc8edf0f35082677b8fb883df0ba4860407984160f4433b85730ed2115c2ff86010c4e170c2e081490ae601e419581d1898a17aa03cc3d103a2070c0de8d6b10aa01a419e875f00f2082417e83f508c607bc134809b1cf907461e881a700d207443af8079099209a402789bd158a2b345688ad314260204156846b20fd07461e881d100f301a403c875e83a30f44034833d0ebe0bf413484c90826013c029822b1fd20744231899d107205543b0876b03b61ddc3c98edf0f491dae3aa87648ec31dac3c087750ec2359c3c1445788ae0d1c0a482fd06791da603485470a8a0fdc12687688f77036c61d44578992115a34fc8310f8e049c3ff445784160f44034869f10aa129466c824b04a2094c20984cd067a178c7d7876d08ae18123b6c46300b213e4099476982921d7e7d7833c8d3f1a7c1748a628d3f12cc0b28745017a02a434f8a628d9b1b343af87bd024a1eea3afc12102461f8a366c76d0ebe049c3b4469f84160f44034824b04a2094c259816502920cf47d78413026601620b2c4f702c919de311908287ab13e422e420b858e122c03485af14f2189c2e185c10b02179c105836102920cf46238255053219dc1ea869f14ce1b342098afa8d9b00dc039863f187e1b346c8841316591b362098b428d3f275c4d689a513990f561ea85e70bca1a7c3668999134a104c4ea49a583f626944d78c670cce30dc6c889dd055a0d3c13849a5837a104c4df49999352269a366c083034e02f401b86cd01be119c0398c790c921b6c24d843d0882266415182a714361a2c593499993321a2c59082ad1679266650c82ad14391b3636680dd143e2d145658bf700a240bc86e46cd806e01cc4cc8c390d9a0ab45a049998c8e1aa431f8665034e26cc5918b2b14ea070c0e48c5718ce2a62366c03700e618fc61f81a703f626d461c827103923a5234fc69f15da2664366841315f91b3604184670d9926664cc8ae5054e2b9a4ccc2a3055a2baa366c05d034e02f432e8c7918fe2f240188005006610f4053814514191a7e04181a7017a27244e389a5139e272c151805f08ce039463f8bfd087a1a2c4cc4677834e132433b80830d3e1b344e489d1138e26944e782a308e2017c21f8ea88d9b020c01c86cd15da2c244d98af908e20ab463c469f834e010c34f86cd136607ec4da80dd143e2b2c53d902f20562aa24dac05d00e630e431f8b4f16820ab46df49b381062c8c59b8b2b01ba11c41538c788d9b037c366904a8d3f010c4d989db13b214ec233843f0d3d26ce04181a703f626a402f902b135e06f459a89dd1376278c15680e3087e119c63f49af936626dc61c49a993522ad44d74677834e2c1c4ef81bd03de05ec4f0804314c2275c4d689eb136a07ec081867694c30174533807314c218fc5398aa30cca319a533c0dd01be2d2a530c1fb18722d2c5538b3f08d62fea4f0c9cd153e2c145748a6715ee2bb402e846b219d277e4ef8043158e2cd45648a6113c12cd683e8c38958f2b1c53089d6960f2d3459a8b07172e2ad60728c3894f316042f38149067a0944531c4170ba1277e55a89cd0072277a530c0db00e618fc61f866518be29e46c88a7293bf036c039863f0c8e19943548c5f14c2315c53149bf93be43dc4df502b8106017c0818c67179240aa87bc0e1187143d61e18d8e9cbb397444b50f3932a26242aa8944a1e313340a688fca1df015c1fd50ed809a04da855c0510bda0f2c855504b887e412a875c2b30cad410e82185510aa6262a821c9470a9e24fa627cc4f0935164e2c99042a1d3303c70f90e7802a0ffa872c1c909c205d2871c11302e143862cc85caa1bf077474850dd822e00ba5f4c1db17d1436e27c81a0a1b3137408c90d4a1af021c093818aa1ab0d1c5f150d382423882868c4fd1b99433e08186369c2b00cc64a906e8dcf00cc2b8906f0dce1922684cd090afd266e70a8a249333433c4cc82811335433e14182851391433612a855ea19727cc29d89fea19305fc0f050c78bce0cea862c4b309e53d16017816f1e890c36294802b04ee0c343888cff06ce121c0b7843aa18709dc728829d01d60292860c229053142fe164857ca17b121c67950b5a16a201a844c5ef1036422443950bb89fa1d1285cc5ff0ba142de40a880f0ad2204285ac3e1100542ce06f80dd12b1050607f8140a16301d4857cc95204540fe13b8d848fa740fc3e950ad992a01d210ac2151cfd42ae22a83faa15311646454d5781b2408c2208d56a14f06dc71f50a581be318a851c201206942862208c1a8cf3144c33c509f8fa2049c4304bc1819617fc23f8bc0a13b17b484a509b8ad21eaa84cc77b042e1eb284bc7cd024a1f0a84ac869212721cc2b2886ea093177c82445a18b42172a848c5ed212215a42b58864a12317b4433856710d9423e2ff8f0b89563c2a846c7dd0aca1f7a845c4ab0ba1422609287b68b3b16742e540b981ca02e2843c1bd191935666ac8e5b9cb613aa2fcc2170bf1156e297840f0b46156a842c0ef03d93abe757802e9ffb12347fe4e79886a39e2841c5150c3d3f8e0e48fe28abb168c2ae50818966) (ReplayFast.packedGroup 6 0x1d634a8c150d8e18fc203800900e9100e70f83fe84873014615401384862814201846b140e004c3b3c4c91401100e1218a0508061ade06f80e313b5100e0098a010806106c4cb4657893238b436a440388061e0c4ec89f48807004c500878313ea069c2098a0913fe195c01c8a0b18f2072e040808313ee15dc50140138f0627d400989ed039627f41588243140a06fc4f880e30806265c23484010aaa282c1218a05002627b40df89f101c611a40e289ef00fe069c3c189f500c2072c4fe82b10dd21b4c0e68a070a32100c4cb8499087a26ec2d7865d0d6e032c064854d0b5a181c28384d509ae280c63c8651007227fa201c243140a11a400989ed038a27bc03f81a70f0627d403081bf13e2038c0e589fd056230cc61784211412337c4ff40138486281400989f101c611a43c189f500c2069c3f189fd038e27bc03f8a1b08061d9c61944038f0627d415289f90486281400989f108d2038c6a1840294371e0c43589f48fc7090c502801313e211a4071878313ea0ac443586908027090c50284690f0627d400981bd0382265c4f789fd01be30a2121c24313f2286c201c7e3132d090e5048a1b132e21fc4f8878313ea069c15280e10832107c50089ff0aa60f0c6ae84030485286e504878313ea286c53180db13e207044fe8a610aa6320c00b8cfc94c7286c3c189f5034e105c50085531aba276615889fd14c62764605807694c707040e589f1029e27b232bc2b30cad286e0578a1b14c6281a50dc78313ea069c0e681cf038627b450d89fc848702dc3c189f50aa6090a50dcc6f13e11e0e0d3878313e221fc0de81c30382265c4f78a0713fa01fc4fd8251049a27e44f980dd054e00dc50d8a0518f2298e23a8a61882e28023c1c9eb0f06069c0a780db13da27ec0e581c5039a093412889fd13de281c4f989f9054e01fc01b84cd140211d463c49e381c203744edc9f110fe265a4ecc1a70396071c4f68d9d02791ef615487bc8f07170c4f989e3106a265c01b80dd00e218fc33289db13f60ccc50489ed199a27643c189ee93b707040e581c713e2276c4f64a1f8f0227f250ec0df143711ac63c4a198d6e1b0a509cbc9203d28362668a0093d720d44cb49e393ba27e24ecc9dd13b1276e65489ee93b3278c505899701b627f40d380cb019227e4153839d13b6309430386af0d52353461082d9069a09fc2d78ba50b5a27dc2ac834f14021a5c4f789d90392281a4f1c99701b627f44ee89f90b66315c35285c30c86278663489f293bf02044fb49dd84a227ea4edc0db073a32ec1bb49d981b6069c23a865b054e092c4fc47bd8b660b622c8c06b019e367c15082c5057627dc4fa89f903fa1ef411f86950d663402281c2b308ca122423e84830b22281c5028a0301be1634281849c93af037c63c49d5854e0ad44fc8a0b01f2120464349d18aa639a24e7c6db0cdd273607a8cae9397119c1e2842a8f0f27fc1e187868f93094c3e489f89393094c1db487f802620d612a89fa8027004c20d8a00802721fc503842113fe20d44fa8a0901de01942a983c308ea101c3628c2f180a1b5c61589f70586004c4f681bf195e3ffc2438a0514061f8c4fc824181ca16dc825401393ea28242a9842113fe0f0c43f8a0708ea101c3628c050d862f241208013203d20d650484230836281441a8a0093670f1481347bd8aa615445008cdb14151b8e50585b508da03942a682a1099a27b402f81b70d2227d415f89f71b8a1b8c2c88609137d1a460db805f0d2230cc319868f13651a46006800f0d211dd62da80e505420b1416089f513ee1dd44f98c2b17a21ef24e3c5b51d5126fe2648a06867327b419c89fc937b00dc6948070937711ac5d949b78aa228224dac77313e526ce009823e935f019464e49ad869a05ec0b849ab835a0a9c37449a981020ab461949a79812090a4d2c3cf1b2926664fd833313d921fe03280ef0842070c4ff84c90846280450283c308d2282441a848d019e0a8416182c713ee33844fa486b8aa6282241fc0371073037c039456d8ada101a41ac42113fe0f0c505856f0b6227e412c8786906727e43f1c25d13f51f6e07285b709391f262b78a088f7b0a0416b47af866627ea3c7c47708091e1e2a790cb1b1e15b6787856c8f0706f44f84781865e27ea3bac7750efb03943bbc2b31cf5195e2a8865721d51dd64cb877384b627ea3b5c9ed09a2281a3b4c33113f5195e001800f1a59163604184670cad15be3b48d8d0a9e0aa4234856f080e1b14371858c8adf16d415480e50a9e11a40318011080a1b1461786e10dc61b5c619856f0b2212741b9850317cd1da62a784690d4a1d9e61784048ec327e415480e51cf627d41fac3f50b8709344fd43f59412153c7e789f28417339450042098aaa0f0c23b840680f3131403c41ef86422f8c029813080f3156403c81cb039e10241cb8383065e0cd40e381c106d602f42c180690826106c20b8d1b0b8608240ff824b0ba242e430081d10ae6117410581ef045e2f8c05389ab02321da441c83f50ee61d9c6f6878e87eb0e841fa445788ae1eba105c20b05363bb40cf81190ed21dac3b0877511262f7442147759d0217ec6f488708ed71ee426e879a841733b473e801d00a63ec44ce820b0ed318342f88fb8841301e40e781c7066a170c20d832f041209a22e1c4f31ad615cc3018f5e8413)))) (q (q (ReplayFast.packedGroup 6 0xc41e48bc485730a94321868f0cbd0ade0418a028557131c1964243932e082606d89f113c627e435b8a05002627ec1d88c268397004c06886b7140a278c4fc878314161bbc0678a0108f6363c1e38a0282c303e43c1413f93e2265c0a780af016a02dc09f80690d2627d209fc013027e0af4652413f93e2265c4fc813f08ca004c06786ed13ea05844fe837713e20e744cb80b508ca004c4668517039627bc62f866d0d5e331c4fb85751ebe0cac4fd41cb9caa280c237876682c327c44cb86ed028b1e044fa413f858e1bb44fa413d919a04f4500863713de044c08a813f08ee11bc5338a0a827f05141b48a070cd604fc4fa813d140205844f682ab039627c40d5868c839704f4500813f13ea008c0e58a0b06d2281c7fe89f910fe265c4358e66839705141b48a07027a280409f89f50aaa19ac0b089ed055635740d589f110fe2a7a0a2c13f13ea04f4500816113da0aac0e581450572282c2aa869113fa0aec16089f913ee1dd46158a050d2a1b1c6e0820914062ea44ff4145827e27d409e8a0102c227b407e80ab13c627e415e82b7028a282c4fb866d0aaa090a15cc16113da0aac07e82c9058627f44fb81b7192d072e1b48a070c6e27bc0b089ed055603f42738a030106072c15c8a0b059227f40db8632857318dc4f78369140e139c50184d5027e27d409e8a010aaa10b20e5c369140e05844f680fd0156051433386cb0cb504fe0e582bf13ee020415582b913f2278c0b089ed00be0b144fe81b71866307407e83f513e2303c09f905704aa265a32dc63713de04f450084d509ce311450143f590fe265c0e582b9058a0b1c50580bf06d2281c31b89ef027a28040098cbf0ec205a40f98a051a2a2eaa0e5c369140e05844f682ab01fa19ac1fa8a0b039618cc0db8a1e87eb196c3678997027a0fd450046cf827a1f24500465b86d2281c335816113da008c0098a051a9e11fc4f880cf035603cc4cb814f027a2804155865a8cd7008c00980d10d6e033c23f8a0486d30da44fa86cf058a05844f681b90c6e27bc08a8113055603f4466866b0c66020404189f7140615e42f5466b827a280450c8a0b14c619aa367c6cf02c218dc4f7811306791b3e09e8a0101fa05844f6901f0cde1b1c1b489f503720aac12889f907fe278c008863286d31e544fc813d140220ac50585550d9e05844f680fd056e27dc1b4901e8d9f19ac367482b8f2a27e40b089ed03720aac07e82bd1432072c31947bd8aaa35723cac9e30d9f05844f681b9027a2804155868d90d63572335c13d140205844f680fd0046004c06886b7019e281423f847b140e2ebc501463782aa05841848fd089a320d44fa420b86ba27da09ec16113da0aac07e813d08ca1224241847d140e280c50281b901061adc319413d89a22f24322841b132e18dc4fa813d13f2104c6a589fe827b004c466813d05721bbc4ea820b140918de20d899709a22f24322866d180a0aac32f863713f202bc09e4637855618dc039465f9a9218de003823c89a305844f684d10a1706e44df44d182c227b407e8144827b05844f6805f055603f409e82bb056e27f44fb81b7010232d461986b7099f105c50243698cd630aa09ec16113da0aac07e80230026033c4d780d101ea265c4f8814f035604f46078bc900061914038427193ba27d2105c4671416286c5014161855603f4466810d021e04444f7807f0a162a9c1058a0b057a0b2416182c713f227f44fb89f513c60d3c03082711402134450387951406058423886ce84e3142c1058a0b058e27d416189f703fa0aac138886b047d09c6285820b14160b1c4fa810d13de0b244fe82c313ee0d3c0fe82ab14f1082e285863713f20adc15c89f713ea09c4346820b0a9a30aa105c2710d1a142c31b89f9057227d415b89f703fa082c285863713f20ae44fa810d13de0aec4fe82b713ee0d3c08783690b06133c3108a07141218242a8882a84e304344f7850b0c6e27e415d89fd056e27dc1a782b913ea07f415582708c6f283453989f51552265c02e810d13de142c16289fd057e27dc4f18aa7017e01fc15580fd002611dc32f86370d5205ec3de839b073a07ac4f847bd93c61ef45044aa9821a27bc2858a7313ea0b144fe82bf13ee0d3c4fe887f13e20e744f18699049e27ca539c9e30996281c23c8aa700c204344f7807f055629ca553c10d13de06d4551c4cb140d2a7e73d8996953330bc811450b8a161da63b489fc94f31a34138cc3704e1142e2858a19021a27bc3d789f5021e044453c8061119a17ac2ba8e7713ed29e64668a79140e11c45334a79919a1344500846f14cf1e545014a198046004c06886b7019e1204502450b821a27bc3d789f50046004c5058a6701a21adc0678a0508fa11fc23d8a01140e280c26b8dc11432142a533ca0b021a27bc0d987af13ea018403f82ab14ce29ce6198c2f099a28042aa8c03080d299e087810d08f211dc50384cf1401298e2a78a0885570aac4ee89f9054e287a50dc5731f7527860a28bcb20450aae4fa82ab13ee0acc50588cd0aea3eea4ddc1bb066227f2359c1af1375140e2a882b3047e1a5436d86b30a0527562368477140a1bbc50043778c0e27c40d580d113f2004c036814f01f627ec19789fd13aa0e741bb86ad0c8609344f049db893210f43f1885493b30af44d747e389aa14123c1c2bd1885) (q (ReplayFast.packedGroup 6 0x348a058cd7b0849016602886b0802716b42438580801f02741ed400d88aa1a2a002c00f04e227ec00681cb13da03cc4cb801313e2053c00280d100b227cc634863f0cca02cc0a14059801a0a9412b89f88027001407a800f93f2003415389fd054a0512006c00d002627d400781cb13da00140798997140a36b407c89f10dda27e2009c0b5039627b400280d101e6265c2e189f3001e36b44f8814f1379003e007842d1401003e0e589ed000a03cc234847708ea28146d68a0b027e281a006c00f13ea1e04006400f801e27cc0fc8ce3001e27cc0798997006e08ea007c1cb13da001405d80f3132e04f4009814f13e236b4007863f0a0627fc02c8695180a1b1c0588081010627dc8518a02816303cc4cb8005039627b40a789f11b5a03446fa8a070992280467a883880b300140e589ed01e6265c009814f13e236b4007863f047a03cc4cb80071071003e00680f3132e072c4f6801313f6053c4f883a9000a034402e813d119a305400786e9036206e460089ef140e27dc6dd835d0322185c7e2400f801e08f2009c00d039627b400280d101e6265c02e80130736090c31f864500b21a044f881ab0f761ba403f818880b30ea44fd401380b227e400681cb13da001405f80f3132e004c0588179036206e40d589ef140e27c46d682430c7e305415b8a010efa282c30c83991802082a15bc1cb0a1627b2121c00501a203cc03b899682f301644fc81cb13da03cc71389968163072c4f6800501a203cc4cb80b10d2501660e589ed000a0344079899701ea386c4f8400d93fa01644fa8179001a000c0e589ed048618fc3328dee848703cc4cb823b800a03440394179839627b40db800501a203cc4cb805d0dd230cc31f867b183a08ec0bc850313fd08ee0e589ed036e001406880f3132e017409e8013140a36b407c89f113f232a41ce8d4513de26b43dd4179839627b40db80f3132e001406880bb027a23344fd832b02f227cc01b8c7882f307fc4d2405981e6265c00281cb13da08ec4fe81b701a202fc05d813d00262334614834313de17a4182817102f2090c2648fab07a2104c7d7803100b208ac63c875b13bd090e0798997000a072c0688a0109a608fc27382b6840f146428441cb839609c400281cb01ea27c407c8a05099a132c5008a0708d206bc10382b10ed1072e50682430c7e1ebc4fa886b0996072c503424393f21ebc4fa8aa3054a03cc4cb800508ea081c0d789f11b5a20e432f80091a5e1a52103c00501a21a320e5c4750d7a1012002c243140200140e58489040e281a0e5c1cb13fa001419c8243140201ac00982bf13da06e45038d0d0802282a0e5c0050486134450040058b1a27dc2678a050672090c500806b039600144fa82a501e6265c4f1805d002615bc61980831406120c6cf80cf13fa0b0c50586e3000a27d44db83548b1b0ce40e5800513ea278c603456f81e6265c0e58005057227d2281c039107113460db81bb0ed5133e1218a608803164450443398486280419c8a0708d6133a19cc2430ecd0afe5068243848602d415f424381e6265c0e589e3000a27d41528242857f072c00289f5054a278c15f8a0b08ee1ef215fc2bf140a072c00289f5054a03cc4cb8a090aa630c4501857713ee30ac60a863f1a9610744ff42bf839600144fa82a501e6265c4f18469048721ac200423f80ba3212104c03700e618fc61f8d90800b001415f89f7058e282c0e589e3141216cc2e18c3913e500160348013000a281460f8a03047e0824500423f800a28140348013194d08260028a0500d2004c1048ca3140d08260028a0500d228240e580f3132e004c06784811416153c1548c31040f08244fd400580d2072c16580f3132e004c50480cf040e28042b78a0b091a121c5038a03067226644f09023000a1b1c3248838841326ec0dc89ec839727e450482710396004c2a885531416280415e8ca0839703cc4cb81cb00d201ac10489f5140227ec12b89f303f200dc039863f0d7a305411f80b70809072e13884d1141603cc4cb80130566072c64789f7048630ac60a863f0a06280423b84008a0703cc4cb80730072104c4ff41cb856603cc4cb8013019a11940e5840114021bbc2448483140a281c50185b10b1a140c0da81bb03fa27bc4fe89f706ba0a440fc89f2839730b40e544d181e6265c0098161057a281406786b708ca122c2438a01140632043628c051aaa00dc4f9824b13ea03cc4e8899686ef0aa461940f390661dcc31b8a0b00ca0ddc50280f3002618cc23e80cf13e6134450485b30542278c43f89f10aa207e411f8bd30d1e0a0435289f718ae0b044fe463780ca0ddc50280f3002618cc23e80cf13c60b2c43f89f105860b244fe839d0ee61a5a319c377140a03cc43f89f100ca004c50086330c6e282c24080cf058e0b0c16489f513ee27f4615868f0d4a398c4da463794020ddc5028a090b661dcc20f87868c6703cc50480650026154c2a789f514160b1c621437789a2282431989ed06ee283415284690aa61f6c36b8c2f0d1e340a319c2a513c6282443f89f10356106c500846920e110b623589be87eb121c4ec437790fe27c428c8aa286d311a466e420793f216dc4f1836903fe081c4f98c3913ed0da62418a030912281c2458a0b13c604f419c836913d50ce60dc81bb06710da602e8083055211944e38c791b62) (ReplayFast.packedGroup 6 0x4c4380870b03b6166c3ab87070e8e048c5208a450dff154c524459b8b361c0437e870b03b601a4033870f0dfe1c646b48c7107411c3e38580c51dbe3bec38f470b8e1e1c4c2cd86f909b9166e1a385fa8ac301ac034806714aa29642a98a5e818b031437e8e330e0e375c38084fd1ecd031637e806b00d215842c180c50b3638cc6eb84fd1c261c2c7b38700818b01a40358561018a157c38e8dd71cc24012062c06900d6158406380c519f51cb6050829e8e2f0f7468d40ab815601c22fdc72d0be701ac03480670e0e1c5c2fd85f10be61c2c3818341201a4182397c1af03c11cb66fe8023003604d4704471780d601a40338e6509a51bf637e872d167e1cdc39c8b3d0e7a1c743978e0b1b9e0f7438b8b410b361ccc2b38bad0e612d062fe8738967f1ce42fe8569167e1cca2b1c52f0b46158a59fc06b00d215ac6fc8730967b1d5439c4b3787ba109259ac27b06cd2cb61828d728eb717ac1af875a965715ec2c082c30eb52c9e2508c7a8cef0e5c33b4b23871e197a590c02b004643546779076961311043754b078bfe172205cc46d01712c1643e85011111100e4398e0b11050046874801108051396272848507ad11361f0844c952332446224a8b9ed63aba543ca91150e11c45454a9188ea11bc5484afd8bd62a7625d84b9005d297609d81ab14ba06e454e4afb88da16d424e4af981ea0eac17b4af784e2121c3884aed80e627fc01a800495d709dc14d4ae980fe333a573c07f18252b960e3835b21c52b4606e8c6d1a952b3610b866895971fe43fd8e9d0fed229645288a70aca227a564c7f70ff215943fa4ac797963062562c03501b60544038408181020a8c619476b9a0e00e485643459b9a0e141a2876a956b188c80c4aa988be31dc22e4aa78bea3c9a551c36b05e92a7e21389ae94f30f0c35b451d83ba14745ee462b8c561a1410d451d9e96147208bc147022d26fe0ab89be94e73c8c7b2475f9f5e1d7a353c21f045600ba16ac0e105aa1a9c0f2475f982e1d7a533ca67212e048c090880694cf1e643b281270ef5298e17d8f6094c329248078a5e855b0ac41568b0a9477224474387de943f08443344a1b82fa3a4250cc5951cd928361b8835281ab06a406a49c781ee271a505c1ab18bd01de06e8076941311b4816426d836609b2503c46f1c19272e21f89ca940b11a4683413d81f204f22aec1bf184d150e297855c840b08142a14a03a1224272500c0d320b927fe019906e93fb11ec6bd466b832a19aa336c18d0cd927ee07690a893f30c247e349f7891a32aa4fac46d1f1127ce02f8e4e93e3007466b49ef8bde3f4a4f6c0e9191527ae0748e4c93c7014c5f040d581aa4322195c06704020414029802f17b20d6419549e18962382c6c084d893bf124421383d493bb0b3c2c385ba93b312545de48338692189441949d58c4e0bc42e849d19e6a0c141c78ebc89b7055c26d49c982323e0a2dcc5850b71271e24081ca8673189c19c49bf824e06124dec2171afd26ee03e805d01a62fe24dbcfed086e033c0b2c51102c926d6043828e935f168c6a343f38a520fcc2a249ad886a356425d813100aa01346f349998b0215ec16185ac856f161415b4997868e04ca466c0f503e521fe55d8a6b029e274a435cb0b069e2c3a41ac5251ba920ce3b5861e905712542df47bb8b0616d43dd47c98a1e1ef625987448f77376431047af88d2126a1f2c03f07ca415404547959e7614fa3c3c5230ba637442be478384861794827461780c6185a3c0c2e3206d1dce6618580866b0cd42ff87831a1a1e041a48bee866b18643b981a10f020694083837b1fb21e0c686872919f234f47af83350652102c7f080471a611e0e3b98781034a01ac03487730c320b242468cfb1c461ca23c0c2c9039e18643b981a1073205ac730477d88d2350a3bac1ab03c11dce27b8e608dcf14ec373476d87e6152a3b5c62507760ee47fe861c8ed3007c01481308ecf02fc7814761863e314a371c0e901511a66070839d069e1a62367c4711b4d1ade41c84691c0d1abe0d0804d033d1a5e029804f03451a566a890228d27042c763469184ee0c341758ed48d1b396c34e4173820e05ca336c107037a05ca335c0e9009a029232fc5952011196e2c0829d0c6f121c329402d805a09f41618e528c6710d468c462d8a6e090a30bd0f508ee18b22e1c03f01aa05fc6d2815e8b4309dc14e4591892a16e22c6c62305c216822b7d00104460d5c6ee8f528a17189c17685d08a13166468244d1a076014c81e44cf845241da244c02b004204ba216c7f90fe212543f5440180d20b1c7784245890a36d20bbc2b5184502c6058810702ee02c4200818d03260eec3128245025a01540298e55085a215420b876c885b3fd42694245816206341dd86251caa0d0408380691fea091401783d109a510061a0842d031a2722058c0b1068227240de8400885b0d044e48409837a4212058c0b108030ddc19e40b19fe2032c0de83bb0bfe189c7dd80b102ef05dc182833c81630d0403481430ca602c419e840910aa02747d74377860a366a1aac1bb20710ce617683b8865714d47b542bf837a07b215bc5650b7109c613b8580848710d42c0423b8c0211740518460841711ac0dd86e883970b246cb417981c20dda0a2c18320f5050e30081a4827f071c51d413d857a171417b40f381c6))) (q (ReplayFast.packedGroup 6 0x1e7a188c3110fae13743e5853110220f4e1a383d28a63434c3d5431580ce2742188c4dd0ad214c43ea86fb068e1f045d08e2106220c5237dcf1b071e3bca298c4dd0ad214c41a384cf07a61bec0ad88228df722543f945318ad2168c40790d30f510f4e5e3822f099e17bc1828249067e27c4034853107a6157a18ac7c10df60c5244acf2d10751c760a3871c900b0e0c06744dd89ba20142d1856910471d5444c48058eaa22723bcc2d118a1168e124852f1bb513763bc8e6b02b6168c402856909ba2192402c7d710ce3b7c408477994e61de440285438a86168c2978ba50af920163e58569107629243ea47cb9df622523bcca5f0f96208c267880505f61de418a4a73910e15a42ad888494bf133c26ec6fb09b92966083813094ab10e413845fb8962055c6e345a78142436a2d2c4f90bf5083e2d285a7019d019631185950cbe083c0324a499dce16dc71442dd85ba0b9c0674a458b4618820f5c0c1019607aa513c513019d288e5228a27088210fc5114a2796b611145134a4594522dbc2218b5c94870a8c5854a41838e3d1a16fc2ef05bd02a607580a8801300247394a3980123a6a50cc009164d28560048a9c93c7002454549c78012278a353c0090d4d1d7e004875e938b002453949b7801226da4e0c009138d26e60048c9e8ee700243b9424580120912349c0090d2514c600485308a670024299478180121e02284c0090a11003e004800e934b002460f405980120162419c00913491e56004903482c300240b041cb8012072a3abc0091f991d460048f4486af00241ab474f80122f0216fc00905bd1d1e004906c8e8b002483a474380123d3a1c3c009070d1cf60048ffe8e730024819459f8012167a39bc0091ff915be004856e87b700241ed46b180121ac2399c0091fc1089e004822686030024180472780123eba38fc0091d911c760048f948e3700247a1471980123772389c009191d1c3e0048db68e1700246dc47078012356a381c0091a9d1c060048cee8dff002468646fd801232c2171c00905c5033e00480ce805f002401746f984ee3cca342c4f51cbd194e69b84ee8c77143c6e645fb81423eb40d184271e7915860aa826b18910e1610b8794858300241c28832853b028414e420f8582083c2b0906280cb34640328f5a8be716543118ab50b92002430e8d0f0c350d168688bde82b700241a2415982b2056c318459b90aa26ba2b0c3d709ca3472296c3e11d61116e004904f02da10d45ea84a9164e142413c857e876b0024827816f0e8a10d41ae87730afe343425480931c710ec613b852d04e10e9e1d3835d209d0eae2468cbc874f10d4121857f0a5e33e2181c7451cf2179427a8435048641a427740c78c462862062c009153a410401740c38012330a05dc5a31ee501a60048fa680cf00241108f950a6a2bf2032c5352089009e04a8aea804b037422d402386ba05d200dc009025a0c0a004c01b0012009401180c3026900961d580c5004e006c0328257004a35941fd402580ca009400480bb018a13e4717406580ca290c2f940658012031403480670762031a012c01b0bde031400482e5004a17b411c806900ca0ed41d38264876b002403480671d9d0eae00483492022006c01181350176031400482e505e201a4032802504ca08e42f98a43076a2f6a05dc0090176030e1a58dfc8177006c011812f00120eac3838349018602ec0f68a4287570eac37c87190eaa3134393871d0e350eae37c8e2082470f0c3a840c787560d02062c06900ca099c1a4800880d72f246fb4009801215840628efb0e05016e60a863f1a91002637e870103ba1d3c38986fd0e02077406180bb03e61c3c062806b00ca00244e089c50aa61d0c261812520221c7a004c7130dfa1c040ee80c3017607cc2cd812302f6031c035814d00b61bfc342863b0d7a19c432089ff0012291c56d8ad7142a408c0c98ae11536194c0d881030e1500262fd806b004620e400480370dee29143b08ab28def11a41ff405b8b36053437e870103ba030c05d81f30e1e1584035806500b6008c00d830f026a0e841d284dd148a291c0db82b120fa1bdc2348c848dff166c0a686fd0e02077406180bb03e61c3c2fd80230e661bfc00b800703f21adc5238761156d1bfe3878701018602ec0f986fd03ba166c0a687330bf6008c39b87390ec2291c23486ff19f91ce655b846919fa154c55c47378e1e1c0406180bb03e61bf40ee859b029a1ccc2b08037043a3a046d5837e8e67158406285fb00d6008c522876115ba2acc0fc8037043a159c70c471380d6019459b470f8b361bf406180bb00d601a4032870103e6077455f89b9029a29043878ac10e262af4398c03914f11c4e06180bb03e601a403289b900d62afc2b085fb00463f9c5618761061e2ac401b883f1b561adc3208567002e18ec10e470f8e9e1c0221dc4d508751c2e26a815e8b371bf4385859b018a030c05d80670046006c808874303e604d438f81251471166e77d8561818a1d5c38386fd018602ec035806900ca166c38581f30ac205344e089b90aa6403a2cdc59b0dfa1c1c385c1dd0e01166e06180bb03e617ec034802300361c2c2cd8a408e17030c05d81f30bf601ac011801b0e16166c522470b818602ec0f985fb0046006c2a98a490b370d1c09a4123818a1bf406180bb00d601a4011801b03d6) (q (ReplayFast.packedGroup 6 0x8bc0838314898728a453087dd0aca130c3e98569173d176652f8858898315042ec8525098221ba346c3151dc9100e3c48402827312cc2878e5f0d1a04e40e385730c411e263fa87888e1b1c344cf484b8f0a1dc43c687651e5e1e923fbca3b1bd91e863d087e88fa71fac3e987f68feb148471d842c8fa71fbc29687f48f431f1c41787a11bd91c761cc824b00362e9412385ef045e0bf411089e30bca02e403c4399845e088417e85ef13c60cfc29a871c80f30bf43aa833d1fde0e64269841700f217323b9c5090af9186e7668fef09d90e5601784390ee50e0e1ca824706750c563008382818f2f1c17e85ef062901963118595018e019430d47a783ba075c3e843bf877e1e840ee87d08f4712cc85d44c3989a130c1f088468f431e141df87c68517021c145479b81a61a523b1c7ad10d221f43b187d88f2f027c01747918f6e36bc3c242f785ee1d923b7ca0d136226823a5cdf3005d1aee3d985850f7100b60b584f7097210e4278401b803614d401682288bef02fc06085ac8ad32184439849510891346414889b107a227c6fd889688af16044d6857a86970d2c45243bf83b2075c41b43938aca1eda17bc7a503b61e120adc0c9017a0bda05cc15b01710e0e2f7850f1cda285486284390ae60c042f5434b8d7615a42b58898817340f405c834b0e963c1c1c1862705e2422c0f681971b910c7606189e2817340ec110822f017204ac18e80c30bde278a05cc4d1017108a62198580817340ec118834b063a1d5419f824903de0cf425b89ef06d602e442787910726115c5f88881145102e61a581ef096e40ec18e8755067e092c19e824f04520884118822f049202e44f781d306d604641df8311109a2b2c3c48f7f1bda1f7a1dfd03b04620efc2fb8a7307263dfc42845f784622fc41c988991bd622721dfd03b04620efc4478a72877f148c1188bf110c6222c6ea884a81730e0c0f7802b0ebe09f41cd83bf0c020dac015875f096e041c08c876f109e1c7c3c88aa50bee02e467c85170f2712142bf40b989a610346798a9716a22e645cd805f14ba02e23c8c3111452220445245f7947e1e4c2fb8501189a1e6a2fbc79d0bee1e423c9c7a50f461e9c5fa87a08edf00ac3af84b7196629e427e84c9084a12443b783110a361e2644788908edf28fc28d87d30f26286c3c487970edd29e62698d6b10aa1034684488f90c22124444852d111d29265248e7f14c321f46268868914310dc69f489394c2224a440ce9d0fbb1f743d9886f0ec62202441c8a11106229c553889094c33a745304a7390b2226c450883510e5298642b828d0fb9224e3f088931bda216a201c8590806226c52fc3e110e529264408c4d10dd28fe4f48ad5029e2a02514c7df10e6220c3b187b6944f12046e14a1b91122fc44454853886633fa2cec6270b3921464288bf110a528365308151029e28fa4fbca1114ea0a0c53d49b1a01e26c24f8c467088210aa4e8c9d718f2034c51449b7936e15442a98b6c936f2c4c2a78b1c8027004c2be49ad858609f24d5c0c30af9228e5718a17050a2c2a268d03d09a229647774895817e03240f64005806a00cc00248938f72224c0ec87e0910f084473f45f79bd217da442ca0d1436312a2d2cc4d1c1604642d245cf9372173a43dc515144d1d9e3b3870690f31f2c2e8487181ca2bea103c46b040d078e07181e28efb036c3be4023838e008a436c2bb15f11d3e060874e8cb7196c2be486580ba366242fc0331925213e27a89ac83df0bf40f7483b896626da411c0390d290c8607089aa81e706bc0794207835e081a0f1c1af03c5089e11383208a7f132430d4533896614ca034c14700d10e4e29185e7109e14fa1c8c3930722033a40cd0cd0849144e18885fc870f345428983868b4b0f742d246bb913a159c4514297852e361a1f4c0190d760fa240ac0370a9e40522cfc16d064e13bc2f48fe2864f05b427843238c46420c2cf900880370c84117822100350c861908327025a0c0200dc01b06020c8a2cec727197216742e848118f961732390c72105311fce7da8130879b09a4197826286230c44111c5ed0a52359468d87f31d1a088c405879510660f341828b2a901f3874405c223046600ba066c0bf019a12b23f9c5ed0a523eea3ebc5970ca11c86776829a86230c442f987208f6b0ba472845f18be235ba390cefb0e411d560a381ee8e431c843aa87b510e23c5486c88188fab0dec7cc459d93820efa0b2c4b302c90b8e31382e30b3a033a3e7c0bd0182145a3e5c4a30956033a3e0cdf108491e7e1c5838d019d1c9e30085ca8e430c442c9c2490b2519f628889f6851f19f41474701839e033a188c5a30622159c2b5886d0ad6159c3d88f1521b220522f8c7211c0114c66e6848d1cd5137624682bd019d12d6182837b1d7a3bba205c7271ff204ba1e9c34905de0eda188c31107a6221c2b488850816202c42f8f150f3d0f4e18883d3096a17bc17e90d520ee046438088670eaa313444e887b1be63ef2205d0d520ee09242058700896b0f4c40883d30f563c5443343d386220f4c17e85ef0ad24354267907702321c047c987f310ca13740ad88990be212d425f84b11e6221e427e84f71be613aa26ec7a91eee20ea1e9c5690b46203c3d48f1510c90c4626e8311110e15a444283d30a611bee1bd83491e3514c640587cf21a6) (ReplayFast.packedGroup 6 0xcf41bc85ff1b0a15e41828eef1ebe3aea1dcc24b1cdd0de66c28577069209e4777837b07760ee439c82ef048a120c1a4837b07763bbc1a681910c0a25bc4b5896912c225b42d8837889070dec1a483bb1dde0ee40de82df086e120c6c2827905de09147554379856a11e41bc86090b1d1ace0f480ce879f01242a3402581fe0092095c02f079e04aa1edcf8f0f710d5e71c87ce864b0e3c79a8f3302ce0fe413d83571ea20f6a17fc5291d4217b418182770e2209c442987430e3642f46b98ed91746100a14bc52905d609dc2a582ff04860a5a148c2111ac9001600280708443018c041846f186506761528e2a828715941f3413f9a4a3f9a04ec1a50342041c82840498092129404e83f306450126110832300a6013c148820104f20124313813f033a362c0b187810f96165c2e4413f8c4e079c0f486b6809308841488143060a09e4191804900ae3ecc09f8363037a28e43e588cd211e0c9209fc2210646013c0298787027e1c2c3008878864b109419285cc82870a4413c82210646014c0278142864b15d40e84143828606740b187cb10f20bcc34642918ee608841918053040209f406480bf0c4e013c0f981428443346c20e8d1b0402088419282910d661732110c2011b162f643c4859704421804785879e8443346c38c85290bda3ed411047898b9217343008627027206840e088cc8f0f08046c582208ee7080413e829121c10c8e100801b047108ee27a832304750fde2ed83f70f0d1da610b8d168ec711145db83688ebf035c040475988ce10fc6304757806a35523aac0e517fa31fc13f843d1fe51d461ad8d9a8e97199435e847521ce38f2228c4510c0913960d284e503451d0652389c3029a296a244c05d00c62792205c48908151cd60db8c788b5b12042d64727a1321dc238ec029003a08e235dcb1308ea2c62272c1bd11990c262728e0e822f0c2408b46b78f961a32359c5750aee3f0234ec4b11c16146c26c83dd13bd0fe61fc854a8d2715142a3805713c502e629a8a5501711a3628485c88cfb109c2c0438d8fde049c3df438b842e3de2173c30505d22bac6b18d7304ee02541c6867d0ee5009e1828d630df235cc1c5867d041e0b9c013467d8a6a059c06186a70136168233bc1571011196e1848ff880f7026403d4653878e1ada311c43107a9188640d8565102d186e1828d628b9f216c1f088748b8718041dd44b780a608e213ac5831a8d031613a80c4822f12dc08b40c78a12031a2d4c03320990d5615883548b1b15dc2e6409d89f2027475144e5814213e46c184e50341134611c820119d910ce5e1802e875731544ff412d825a13442f283aa825b13e4096873509a104b60b5812c818b13dc1d680c487db10cc1f685351ed9129e2538bea8ad310c424083d489cb041c7f344d1886a3ea21d5c4f9086a384473c816b0b3e0eaa1a9cc4b13920d4a1d8c3b107b5133e10b8288872309dc2d0809f013208a438d87431db20e440a384310afd130617c821109810ec613d8742860710d413883b10bca0c0a261c42704d61602260cd6317ca3942201c52f0ead0fde135835087df0dac79342298a6a08a20acc07f02b10ed600d8ce8874f038c35943998a2a19f2181c3b5074e0c0a1cbc1a90b85083e13b87111db2083c00943158b1a0c521c1c5830e810d1e29485810fae406a19fc57b09ca188219cc34906710c961fb83ef07b50c8e21a8e1109ea09c44cc848d0196194a17fc2770cb50b56153839d05a90a5e86180510b4108ee21a8e11133217dc2408aa8846302f47b7422f812a3b0a110c6971ead051e2d585a9019d04e60278296825b10d427a904f09de17943098e10821717942bd40c78f963962034c86107c2212200dc01b05fa17bc1a38249067e3df4034406590ee3c7200dc5ef00360bfc83b8221045e278c0328b210185019600d80c720ee08bc11085ef05fe278c1a38be30d26084408c8fc300ca144c0618535073229640a3875f04960d9c1b1904f0aea0dac1c6810b14321732085ca491105031e83b822f068e0bfc1c78f35018e043419e40b984ee3c4a00dc0b9068e133c00d8064817304b405c8347099e019438e907681730d1c032851301724354427810a825b0194096834705fa0e0c33b86790c46165450c85ce825b01943e48fc30a26042e83b8211021504ae3a5823a821728a43b18e7f0fb902e611885ef175a14a41f883f90fe60c942f3830107f2152203cc2cb1dc5019e164861a80cb01942f782fd21aa41dc096812b04420c72032c06505fe0d1c09c8bc7045e17bc11089e300f23f6c08c87590422144c05c839900ce14d4125816f0ea20d9c1b5826b0aea15e434e87271596224c08542c58d761eda09cc34700ca2f1c03c850f045e088417f85ef00ce05bc346410b8fbe21643fb87f880f301941a3807905fe2f1c1108fdb045e17bc4f180c3028e0cf41c68f130aea0e641258279017213ec30288110c5101e61a38065178e3f6c17f8759023208c428980b90bde13ec72087a110961e9c20140658a260d1c03284cf1f86435408c80b9058a091c5d29077042208bc12581390262042c03c42c585fa1d5419f413989a2130472e8e7f0bb1019626785ef00ca04e207dc2c5064501ee03d80fa862b0c8c0f7c397019d04e67e1851321aa046405c82fd068e17bc3b487a109863d7c83b81ef0272))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc07a826680072c640018b1300ee285c09f8abb01de008c23e8b14804703bc4e98033040e0fb458b846b183603d458680ef13a60fb458b846b018224e421e84450aee15cc5888b0b079619440fb869b0c86008c02b873283ef0a0c151806304de36440fb8ae30f2a0cac3af81b503722a840868a6a827f01f403183ed162e11ac06881af07a60e9c619813f13a603c458685b716350f4e10383ed162e11ac1e089d301e22c341518b0b096a1b5c617857720462c521e0c1af07da2c5c23580d1018204fc36b86df093210f42208445162a2c443f18650827f01b40e983ed162e24e46178643140221fc0a88a4b020a131c50286f716220f044e3813e840f0fb458b846b01a2081c58a83c70882195a103cb1d07a62c3407a8abb00c60fb458b84150906303436b86d308521b742c5820689070f4c58680f5157606bc1f68b1708d6034406085870b121d8c58884290dae1b7c24c8507087a13543284429985e1e3a20acabb163a01f41f68b17074e16c458d43d380fa018c1f68b1708d603440608939055216d443883a70dae1b543698abb0c861934374820b15d203bc01181b9161e2a844e9847d14d600cc58a810d07a610f42228b1121022f0c3ca407781d6039c133402393a620fc57140039632000c0118b1500ee285c075841480ef2c640018023162a01dc4e980f1082b2c3415482a3163a15dc585407787da2c5c2358415161a03d403b4415896a1b5c195c64313fd01de0118b1501660fb458b846b01a201dc31f86490dba1b6c4ed407780da01da011c3ed162e11ac24186d70daa190c365864d00462c3407580f501e2285c4e9807789c22802011c3ed162e0a9c1518b0f161601dc50b8023162227fc20a89d2804710a466584d509ae05ec0118aa080ef2c2c1f68b171272039c07489d3157601dc41f8ac510fe2b8c52582950655120e1f68b1701a212642208a1701d6120c586400387da2c5c58c846b083e285c07380eb01d22c3424189d315760fb458b80d100061386266887e8007017436b86d30c8603cc0018070896b0fb42418b16883f0fb458b8b1908d6034403e84cd14d6017c0dc841e891f1b6c241c7db163511f64e9803307da2c5c23590a0883f1ba437286d309aa126421e8441083d1036525840d1629107e42a8b14881b05ec0bf8aa1020e391a1f6c0f91fd50f66265887e87a70234045828302f636ec58543bb835e06ac58c83b9899629aa1dbc8f10c090e562b081a285ff05ac59640c5853e0a6404d80c485d70bac17f43839546332203cc1db074a01e4759437b86d60554664437984d60dac78c437586d61d0a1a5c01b102e0d2c437435387e60f621a5cf7b0f65081610283a0863b0dac30f861d09fa160c28f839d0b790bbe3348211073e33dc165900684770a44334420583a60d4a0d2c16f072906462808ead0706182a0bbc3491af9035e273904480eb1884409400788ee155403a8ce5002e001c856840681632efc19a40a98b62126a043c52f1dd1003e0588d8504f209ec777837b010e058c054871f07da003c6e940a98faa40fc1828d8504f609e437d82c1069202c40438f911dde059c0b1837b01520f4c1db83bb0bfe0e6c1a68601019e035c2fe8eef010e059c2b7839b069a0c141bd8d851dde40fc13d82790faa1bec16083490162021c7c8816701520f4c1db83bb0bfe18040b180cf01ae0dec1a483bb0bfe0edc058801b060a40fc19e8e6f20b2092c4f48b7315aa2bcc06d872702a2293c7df84cd01862dac02a882316c1035e18880d70b5a1bf46b8857b06962134863824b06ea10745a98b0507c2424a06bc0d71a3621345118dbd008a103421240d78d16069402a831c81533bbc0438f9102f602c41a4830505821bec3ea8d8504f240fc1bd81e9031a063c0c88e6f14720cf428980a904460d2c426840d01ae1074265848f0aea3efc4b388d7088225a206bca230b5a2eac5a98f3f01ae110c5108609145d035e5aa860916e902a60548177040a103406b420596f228b459d837915e505de4b68d2a815316b423e80d70152094c5b98a2d1b662dac3cd89e881af092c1278b73145a36cc59d8b6b13d2035c34a40a987362d645bf8a2d167605dc57940878a260dec1a48087076e3bbc0de82c10faa1bec05485f703d902a681f82c106920dec04383b7197202a437187d5003602c437d8d8504f215ec7f88483177613f438183b91446081413440a981620d2416086fb0faa361413c903f015215ec24184b50e0638e40748aa8815316b42fb8aa8810f0b043ea80b106921bec00d8d8504f209ec81f80870a260bbc054823b096902a65b880a914560ee479f844116ee16b42088d7116fa2da420f904716f6279c40a8af08773215c42c8e0310b50bbe18283491dde0dec7f18ebd05be1384450408786920ee47779087010d08ee058834905821bec3ea84f5090608ea043c4fd05de0b2c0588349060a0b0437d87d51b0a09e4135903f06f60eec2ff8601090615ec2c185ad155202a428980870ff210b42de40878036163c5af86ad010e1f0c2678d650fb11ab642d85011ebe211a2c7c7d105162122241c5e509d612d21bacb5716fa2bc456981ad056a0dd435686430d1e38ac58c825313ce00dc7d240b18162120a1bcc287085902c67778d85060a0de42bc8f910bfe0dec1a48fbf0161120e182834906f6) (q (ReplayFast.packedGroup 6 0x6040998a4a8047008c4e9808114d6052c525841b0842011c2118b1316222c5c1e184690036038c58d80bf1542040c0688a1702fe11141e08ccb011a0e5c07985190caa349c58686db048103460408a6b0296292c01189d3008e10845888423162e106c58983c30036038c05f8aa1020601fc23481ab00be039c07980d101e218f2079c02313a610845888423162e106c58983c3163609645718e57027e1ad2073cb1b000210f4053827f01e209646de80e715c62c2c1f083e303f618aa078cb1b161a09842db8755052a290a073c2591b7a2b8c58580430a7607ec1f440d180fe2c6c58682610b6e1d5424d82a705461b545878b0b0ce6080414a8ceb17b102fe0838134811b11141f240819636020401189d3011a02ce2118b16811b038c0e284cd0842132c5898b1116321aec5028519185e1b5c3ed8c0d09322c342d8843f163a0fd458a40818046274c040842116222a8452584cb1632108c20d8b1716362c4c35d80630a32038c0be81a900fe281435f86c3185e19cc34086d7186633140f187db06d90206082802313a601de00d90508047074c036887f099a008a01ec01b0265008e03681d307b21aec5898151149621fc08280db00363f9c58880391aa2341a001c3c31c2a0ffa000c00300462aec0008a1701ce274c01e817b00ee054452582fd009a102a03bc001142e039c4e9805d01d62c340f48b1900462aec0d783ed162e1464059846b0006034405e8081161601dc13f8c6b05aa18fc3228649161e1a0436d875103ca303455082cf15d1020602e81af08d602043218c6a80ef000450b80e713a601740758b0d03d22c640118abb035e0fb458b851908d6000c2f385e901a202fc49c820d04fa1d6c1ac8aa1161e01fc1ce8c10807b000450b80eb161a07a458c802315760fb458b851908d600f42478682807b000450b842901d62c340f48b1900462aec1f68b170006078c1ce8337161d00060f48b1900462aec1f68b170a3211ac068807d00ee126436a86d30db21934340808d03c6022c000803d006603cc57189d304b22c34166808e811b02345258023157602cc05e817b02fe05ca03bc3ed162e111403b8b10811b0fb458b81e91632008c55d851908d6034401d818307822c4403b8f8b011501de05983ed162e030421e84410ca22c52011c1e91632000c06080bd017e1c1c07a8a17161a03c452580230cea01dc13f8283040e2c2c55081b5041a09f40c0810119d501de011864f017a02fc0608707142e03bc4e9803301660fb458b80d11a722c240468b11162a10f4328402381e2292c05e80bf01821c1c50b80ef13a607a458c8c2f0c8628040a68a6b099a2c4c03b9023004503c605981e9163219b455081b5000603c410180bd017e03043838a1700fa03bc4e9803301ea2c341f68b1703d22c6423589ff13a2190415382a9054619345878b1d16160d6413e857704fe2c2458a40f1817a02fc0608707142e01f407789d3006603d458683ed162e07a458c846b15c627fc4e882870c820aa4151864d163a2c2c5848577162902ce26a80b301e22a840898a1702fe060455d8a4b01de03d4084805304bd042600184d5016603c45508113142e06045258109026d044e0f480030bd2135407884f3154202cc0bd80e9157605f45258109009a43b421c830081e302cc0bd8003017a044c1828170816703c4059432b829a292a078c1e900ed02ce0788abb01de120c50b81e916320cac059841f08fa2c4c011c02316290cae1f68b1703d22c642358483142e03c455d80ef13a6141419586de81e3120c50b83ed162e07a458c846b0006034428c81af01e22c3c19b8a6b07822c4428286df183a1bc425a43c1888a3e2c66540f183d22c640d783ed162e14640e98483142e034427081e103c60e7458680f113a621fc26683c1162513860f48b19035e0fb458b851900fa11ac068867b0d061b7436d8507093218242208b1d162a15dc156841f0dd2018c589448387da2c5c0f48b1908d6000c07580e9161a2aec28c81af08520cdc587839d03c619ec36e850488530fb458b81e9163203a455d851901ce0344535887f0eea19fc3218428840f000c2f385e9017e24e413f8283090507a6270835b03d22c440738a17007e0fb458b8445140a1afc365864d040d13860f48b1107da2c5c4e984c90e622c4a241c75b161510a663589d283d30fb458b81e908d20d6e2648b1283d3000c1f68b17017a10a426484cb162629ac24184e113a607dc6fb8abb179230645508ae506b61d440f4850f16c513862418b1300060fb406880c1017a02fc07880ef161a2aec0d5801105520a8c58e8b0b0c3208341ac827d0e7e142c67d44838006120c07784e11575120e00189d3029a12d209bc17b003604da214cb0f018202fc2418abb0e1e2c341538429142e03bc4e9803300fa0344265873514d5120e587800301a206b424189d301e22c3415384c909962c4c535801109c3052c25aca4b003604247f3448387da07dc58b442987da2c5c07380e913a62aec0fbc4c903ee2c4a20ac4671629081e0738a1701de2aec71a8a4b01a202f4045820702f605fc26a817382e62a82206cc2f14090f4e24c8bb51409000e360800284df2a848358b14840f034405e8e350116281c20641f789961df4535413f8d7a2812054c46d0151000e001807787da2c5c58c85191576) (ReplayFast.packedGroup 6 0x2c7464d8b0c80ef02cc09c8b130016292c09f863f0c8a1af4340807702f6060c50b901d13f6139c0408b1080ef11ec0018001083a2c442568b1b21ea2c742e283bb02622c344d2811300ed04fe0058ac5149504e60058a4b0006108c4e9803501b604e4669867e82732c4c21189d301b6002c5258035154205f4001841d00e22c4431f86430d7a199409c8c191a0e29ac0e686ba827300044d2847b0016292c33a8cc502722c3438982bb10d504e60d48001134a04c458e8139082e2c4a09cc1a900fe018c23b81788263000c15e82c9161a2c3c089c0e103bd03568128a6a817f429463a875880ef071c5874047887a115420a8498807b034c0018a0100ee191458c86810e5d002e0238003007a05ec005843d01aa114c50b80bf162200fc079c0b31402034c68f400b9636011c06a847b000212b40058a17007a05ec05f8b110006105c58983c30846274c50086f50c7e09fc35e8d8f163a1714586828705062b8c0248b0a801716bc01e804701aa02fc5888939033641e40ca819304fe2aec30285c7154206a458d85c1161a01fc58e80e105522b4430b800a81ab2c5405f8b11008e000c211841713a62c4c237876a817f1074023407781c6000c0198a010c8219143268681011636a406a843d04dd01ae082807680ab274c0018cd4808f2c5c001805500d62c4407989d30836011c589801b20a202fc0828aa114d6040e5638a0481e700f4001806b1622429432286811576038c0bd8d21142e064c55081a903c214640fb8b1880d72aec03580f314d501ae2098b1308421df44e94055962e000c000810316220154210841313a62c4c0898cbf026207d458c80fd14d601ac71e4113962e274c06f8b13000605ec0ca818d142e2a840198a010c7e1904338864d011636a421e8b15079637c41138fe701a203f453581b10e96057c8338b188207040c4e9841b16262c6c00d83c308d204cc0bd8195142e00fc2228ccb011a012c32783690d72050a081c0030002429431f86bd0cca281458984cd14d63064550818d057d020635d8d0680970f0c35f8c2f0d0e1b5c72b8ae304b22c3407285b70f5d008e011909b0f59008e2b3839280172c4c20c89d28007002c50b808113a6012c58b8023157600040818cbf082e107458986bb00062c42081c17b00462aec0258b170016285c04089d30066034c49c8103032e10745888e17082e27fc58d8267162618fc32083c30d7a19346c7808b163a10f4513410380962c5c20e8023157602044e98a4b029a29ac0df804b162e15740058a171622105c4ff8b1b04ce2c4c31f816105be0f0c35e89b708ca101a005c04b162e002c059c42313a5002e0258b170206114c58a843d00462aec059818f154206545258101033205ec49c814d14d6157409b84cb204234ac58c8b0f161a11c426b82a701ba002a081c081020604e4132410380962c5c0118abb01660654525808113a6105c589841d16220f0c58d814d14d6132c35d818f154204dc0df803500fe040458680dd10ca31e46a982a10e7a26da059c023157600040f6808113a601740258b1713f62c440118abb034e06f40e181c1037e2a8458c8b0f14d601fc0a68a4b1a1619ac586843d08a603741538b15078a11c432c86ce810302cc025c04b00462aec00081ed00462aec0e081bf0681012e0408b1308d2012c0118abb000206540c7819914962a8408189d3029a00d453581bf03e6044c09bc1b509962c62089c9d300fe24e48108d2b161e2c3415389d682070204589804b00462aec0ca8a4b0226040c53584211622063c550810103323d0458c8a0514261b0a089c04b00462aec0cc8081127234ac084cb1b15762c4c2348063161a063c550807f033216dc08483af161e06cc1538754821324e430241038046414c55d40a99626408c2028b150c6e26da040c41b0096008c55d8081149601340ca81f50096008c55d808114962fdc13f819513a6104c588803901be01740008a6b197e2c6458d846b037207b40de81c115422c3c03f80a9161a0a9c7cf40a985260ab450e408193a605342668a6a8097012c0408b1114d624e4805801b13f210847f3832b13a5012e0548023157634d450b8081162202a4081810902f6292c01d865b00462aec19d8307099a2c6c0008b131aae2c54358804b13a636ac4db82bd090e32ba084c023157606fc646410381022c44079c01b01a304147f340a981022c442108266811b0364627808a8103285c04680810596274c02e844501b2008c55d80d10a06190432486430c9a1b6c66586eb093605ec13f85af191a21b40d38b0f1352404c144408d942e111406c8b1b011a2c7405486d7185e43d4078c41b162502360118b1b0102285c12c8ae3011a2a8429d806d088a00fc07886890d72395c4d98017162a086c2bb88a281e3193c665818102a50346236846b163a1cdc58c408d80462aec0de8b1b0a76111401f808d1996193c64686890d72063472b83eb1496005c092821c811b008c55d81bd00020342040cb1b0036285c22283dd01b2008c55d8001161a16dc0408aa1037a023424d86d50c9a332c068c17b03d90236248802315760004234846708d62c4c58a8b1907a2035c3798462810316dc22280d900462aec00080810482282424d8b15163a119423581cb16322c3c1228895058605ec1368b0a81031b543268ccb02f6))) (q (ReplayFast.packedGroup 6 0xd7c095407189ea10d402c859f08be09e450c40098012016627a84350f0618b431985810afe06940b685e50b32142450c84eb01260d5a004c43509ea181427a85e1064e13ac02c80091c7101662f084f509d60c9c02c8009894212a438980090b9501662f08fa9060613d463e8aa880ab13a45d1404b845a0a5a023c52904e2089411a830d087200ba022c04d020e064c097403d8962169200ac4f901420e5414e4011a16e01d2005c0dd04110016289886080070e1c76040018016274c0008005162a000c20b8413162e2c44852863f0d92272a005c41b0003000421189d30016292c01a8005162a2c4c00190b08003011400a8abb02f6020450b8199162e00f449c800101be03944e98b0d1a56414a000c005162a2c4c81186c70c92011400a8abb02f6020450b8199031e2c5c01e800b1496000c0008fc913a618e48298011087a029c17281088023005455d803d000a2c545899023008a05ec0408a17185e1b5c35f86cb031e2a8458b81bf08de3fdc24d8b1900222c6a022c015157600f40df800103d900f601e8005162a2c4c1e3846f008a38b43334045800a2c545898a6b008a0f1c23784070016292c07f8003000238f48538b19161e1bfc08940458016292c00186c31792050201ec00b149629ac0028b15162611bc001803d162e0114588842313a6010468386c30d8e2f2432480ab1c7d0116535803d083a2c5a01ec43d000a2c5400a8abb0002110421f8a17162201444f6868b13d605ec550803d01be10844e9403d8362002c52580ff1626005455d8005162a00f43338c1d0ce608840af82a109ae2c640e18707091a2c7415482af161a0a4c585403d8362002c52580031c7d005600a803d162e14640028b150006011c5898045162202fc20d89d2808f011c0228b10808f001458a83c7002a00f458b851901c611c421f84990dae30bc37b4045807a012c50b8015162e146407181af0006000421080550cfe1b5c02381e0807b10745888015000a2c540058a4b007a285c2218e350c9e193460e80ad00b22c4a01ec03d00e22c4a01ec03d000a2c5420e8b11078a002c5258041002a11c40d780830006133402c8a6b0cce2f2402f80ff0d96197431a8e4301b62c3402289d280e300f400a81af000a2c540388a99044102b601e8005162a005423881af0106018c62c807181b602ca01ec0ad0016292c20e8b110082001458a8003007a29ac21189d3099a01c4589403d883a2c440058a4b002a1bc405a803d13a501160228005162a096457181fb161636f421e842a807b002c52580ff000a2c542388003083200f458940b59792191409f404782f6011c645407798ae0c843504015802a2c62025c00b1496060c040401589922c4c0028b150016292c265902301b229aa008c0010b6e16c458684dd163900160258011142e001455d800b1496060c0408015162201040018077087a03ca025c0051576004450b800b1496060c20b80808023012c2298b17000a2aec0088b190a3211ac071843d016a1b4c24c401186b6001455d804b08a62c5c21e800b14960054588800300222a8403f8101035205f407380d50192000415080cf039e2c3c15a82ad0aee2c72073c4690786018c07180410dd230cc63f86310cc61ad4617812907ce08541b4401181aa03240258453162e11a40028abb01c6000c00081c9019e0a842658a6b0356004206ac04b08a62c5c00a8b1108d2001455d80e3087a2c6428c83d28193012c2298b1708d2001455d80e3087a002c5258003090a10bc58c80c9035e14640f0849902f605f43698aa10e963aec535404b80962c5c0028abb002a2c440058a4b01aa13242658b1314d611a468380d997961bc206ac0051576012c58b80e3002a2c440018b19035e146406481e102f635044e990a5016a18fa064c0b50cf5012e0028abb082e01da002c00b1496005458880410002001450b804b08f6114c20b84ad1626108c58d80d50192142458e90f513a6000c85640d5809611ec20b8b13002a2c440058a4b000600041228739195e2c6435d8aa114d6040401e404b962e00545888003016a18fc852804b13a502d600a8b110d7a19945028b130992016458c404b800a285c00a8b110016292c001804508362c4c58d806307862814234804b087a27ac550807f0202040c073813714d500160058a4b000a108c040817b030210245504005810a0054588800313a6034c00284c9163201645e4864518c500164e980151622002c52580031626001431f86bd0cca341c05a86bb1c7e0ee201ece3d0cde1b1c6834015807a005450b40a98e360d9a038d0af00e1020658b80d90016292c01d80030152274c0408b151b4636a2040c015010102a62108081962e2c440018d2113a603c4665840d0c9d01f62348445011901660058a4b0006133406a403d88262c4c02884550002322c34583cb0016292c0018421083a274c58b8b1b07f600d406f84691e4601c402a80590c7e1b5c07e86bd010202a453584cb075900561e58003000201f42098421083a2c4c4e98489162e2c6c06f8a0108d2015431f86d70d7a0ffc2028015136e02042438a6b09962c6401e8abb026232ba01ec00b1496060c28c803c8263072c150820b161d044e4db8b1a8103000c6fb8bc908d2002c52580010efa30648538e3d15762a845878b19048a035c37f82bb087a) (q (ReplayFast.packedGroup 6 0x15dc5944163801a11c423a846b02c613345b38181971226140bcc4c70ae60cb20b1ca7b151e2a241688a93120629ec13f8413150a13146a5864706221b842b885390a7629a42bb83b5009e27da006c39b08e211d423580af016e09fc09e800d14fe2a3c544841304a22a14536803902c6338c039416383fa03aa09ccc2b01d715dc53a400d84fe04f423a846b001a13345b3400d84ae133415e827f027a11d4235846517122c0400680cf01d628d414285771661003613f813d160201b405e857716620a1451a800d084904c66448a6f099a2c7a073ca95099a2e42062c4cd1671021e289800880b3105c53b40478622299a004c0090f5a006c0498047047604e2004c0590f720024160878480b301642d1807f0f6e006c04986070a720024382834b02be0b1474e85250bea16e42ab8e03137a0d542dd405980b2011c0bc40598422359410880090f0a006c3d687271fae02143cc80090f0a01643c6850b0922113202cc0091e021e12023c009001e1e12004c0090036024c1cd8059008e04e406287b7010e039c6b2821106260be434887710f2236245ce40e786961e343d6815f02c5021e0048059008e04e406287b701ce1eb4043852f10aa359467f8271042209ac5ce877081cf14bc00d80930012016406287b7008e04e41cd8539010e215413887710e4e1e441bc8b9c818b164c1a580470272006c049839b01ce1ed4108831305f2358c17380c481cf002402c80e70ee2006c049878d0f5a1da41f0879881cf1dc43c685291aca151410883dd068e039c0248764808f006c04980470cd21c9c0c181810f6e04c41748ab50f71060e00d8093008e002402c86690e4e0bbc1b882490f72166c2b141818b5e006c04980590f1a011c3d68c4b069605c40b1c8350f3101660b1876500b204e4004879d0036024c1cd8181137e1e620b1c0590272006c049839b09f2058c05081830422312c396811909c9060e02c81798272006c0c1416380b204e400d809303ea0164023813880b3006c02c84f902f21edc1f9816304ee1c9c591830500121e7400d809307361e941ed831902323e747a4416380b205e43db8fe5069600240d9857d030a0dac1b2836102c60dda0d9c79d0bce177c1b38f870f3205543d283db17bd06162c1859517e61ee20bcc05909f200243ce801b0f3205e40c287710142377c14e82cb1dfa3fa20c2cdaf06d60d941b081550bce19f46af417980b2006c13582770ee20b441448daf04221c9c1b5854b07f20fc41d8405980b21e62062c36b03c101663b2801b012601643d68eff0ee23a642608e9680b3006c18b80928013016409c80090f5a14a418280090f5a17b47af405980121eb4023c01b0476024a004c0090f72006c0498539008e1e343cc83e11d06299c27b8d6d036608440628726808f14e400d8093008e016409c81b502f2084439380a98232005202cc0091ada1ee2023c01b00121ee41cd87650302299c0c28f3702f1002600d8093008e1eb400487b700b21d9406c877103da04e418181fb0f1901661cd8607001218a40f6813902d613dc023801b01260bfc77a87271ce23d02023c0090c0e0e6c2f680470c5237fa023c5ed0012181c1cd804709ea3302023c1ed0272011c00487b70ee20e6c0c08e3a801307b409c801b073600240fb8201005a1d9402c818114ce062a016c16b005a14a403a83cf015108060f681390012011c0fbc1ed027200243c6801b01261eb40fb877105fe1d940fdcee10f3107de3d681ed0272006c049839b042e0c4c18c82f9023231cc00d8a6683eb1c9c33441ed86e2006c04981ed09ee08120f6c7990036024c17d8e990ec904c61b8801b026107ae297824283c31e140c083a083bf04cc0508fe882cb10c42b4857a80ff144c03f408384ee35cc6b184e306d637442bf407f82ca1cec03f87151ac21d4a03fc1e10e9a01fc04181de83c307843958d6f06d6059439d875317ba1c220f4c4531aed065e0cb879483cb030c13841e39482033a0f0ce7503c10596041807f02ca1d340efcd5f0e91059600d872502ca077c7c8871483bf077c0f0c01b0e49077e768874882cb39d439540c58a1e059445082dd0189072e47788e70b6a23ca0dac319036719a43bf8125104906c61c088048353144c1a541a58e1a1d020cdc6770ff9065e62e829e8327227c4448d7510f9060e334809283030efc17b417f8a5608da001c5310e8e000c2d5887a82fb23a430241798126312c09c4173803604aa0b8c15f0036004409280ac82db42343ec415f80461ec43d4814b8ad60d2a0a1c6690191050600d809c815702ac0c781ea81ab189c06a413f8cf20c5209cc5130efd04de37c82ea82630bbc049412d8a021842055c1bd015504ae289881a80fb00fc03e4129824a3c32089c1211e49042680d826b1739040e1b883f680f3084403c40f38bda1a4a02dc03700b60672078c79f0c35039e14684c30895038e289880c81b3085c79c40d58bda14a41e78dff06a5011e02382968193144c41340b38622004405680b3069502fe0698da115d902d63b887e5024a1fba059c125004502b618890948157063c3b340a786220d2a049c5130ef50206040847108f22e32040cb8b08e62e4a03acfdd0a8d01c656f839d170501663c6905b0ec9002600484b308b500261818009025a17fc02c827b00e2014450a904f02de) (ReplayFast.packedGroup 6 0xd0c47c870b029e244206fc2e90bc6178449f9043027a250c06f86951282121c4dc839906f9019e17881ed0a260d2c00481f70422099417485530aa2019c0a4833113721d3c09f8037099a262c4b98987027a0ac40dd812f130904fe460848b1195019e289834b0aa2154c0f682f105e60ba42d785e3068604fc03388cb115a04f437f848b118a231c4dc870b038e22c44578c0d139e319a09fc98b0dfe3912033c1ed0bc60bc4289834b001207dc1a182f305d216bc0338909027a1bfc2458903120a1c2c41f88f50c921b6c606406783da178c289800906860b842ff814f00ce172449081c10ddd019e0f685e305e2144c1a5800903ee0d0c179813f0c0617b42f0848b0f3e1c2c0338413032614ec48b41f785d2178c0fa81f704ae22cc49185530aa224bc49a848b1372052447b8343029e070448741f78c0617b42ff85ef04ca22ec000871d0aa6314c4b290f102f907d6499825712d907b612882e904a60bc445d824b125200dc4b682f306220d2c0f68149099a25942a7896f027a10044b4865312cd07b64b683110012178c2ff833d11fa053c48a81c1184e1a32096c3710a02136409681e9884e09d204dc37105dd025604a809b0c360c143cf8d7315ee059c06141c585d20a6414f82730389078634b8238834313e404b8f4d034107461858b34838b025441d41bd81c633dc06441658a5217b4799827b1e6a059c1828fa1003613e4192883302ca033c04b8f4d1fd106d641482170ff906ce1478318834b0f3c1a941438286038a0c2c529061a27120c1c513106103ae28a8ed72105035607580d506d6197c4398831000a0b447ac800881d703544188f8501aa20c41cf82cb1569035600d880701aa003c7e582171aca21a206ac01b001e08447e54049809203ac3e64049845a084400d804901aa20c440386690632209408c85f106a5035611680d481d708b43f780eb13aa3c0424888450e2e378a075c01b0ade00ac11682330fde084407583f3108903ae4188005100e0a3433482f504d60dd4412407f81d6392203bc07f00ed060603f875482ff01fc5eb417980fe185a0b1c07f047d058603f820a82b701fc632413980fe275a098c07f074d04be03f8a1c822301fc63c410f80fe40e2084c07f13e903e603f8c7e803301fc00c40eb80fe18ba073c07f0cc1031603f86e8816f01fc61940a380fe2ff2040c07f17fd01be4ce800880b312547958d650b060844084404f809e11e42358b90809f2e3c2368b92804300841428287129100864928283124d0036238847508ca003402c80e7010200840278b6501f209fc15e801b027a13344d289cd187a071456785c3155601bc526810520f228940d0812f00a62bbc2bb82851649013e13f834902790086238847504fe00842668577009e25344ab80a3050206d4497404f88ea11c401084cd02f2013a051c8d9129a0a0c4ab404f8aee2ce413f8b2513360a040da8aee80432d942668b470042007407e810f02220434556898304fe17ac2ba8b2f050628cc0768c35014630f45c2817b1702344c33a86431a9500862668b47004213345a38983098e02dc5978283050228cc57f804f086502de2668983016d00862668983098e008459780b78aea0aaa010c021130609fc141828114662bfc61a817f076902be0df87448103039c02c847509fa020405780b708f211d42668b6d04fe157456f8b49018a01b419980eb146e06d413140eb88f211d45b681b3050e29443b08b02816f11e4266847506922db2057c47908ea016407384fd01020034232827f016e2db405785af172a0bc42ae8adf01d6294483c8a370036095c0688b03170e0c4437340eb80de2abc0e289b8815f039c23c8475016e2db402c84fd010203ac232827f015e0ecc2288dc2815f11e423a8b6d01f202bc232815b0e2604c412b8b33160600dc67340eb899a262a073c47508f2039c05b8a8c81cf016427e81e100b211d413f80b7120229f40c18a77027a05842e283b308a208c205bc41700b101c63b0831f19e10166006847108ea11ac23c805914fe2a3c54a8a8900e228f41e88903098a15cc7da81d1138e0c6c5348f7114220a14075407188d611e454a8475151211c4547890300e215cc0e84071823211ac23c8a9508ea2a242388a8f152601b4057846500e202dc0d28311001102de01a80b70a9a15645368139182a18fc03940b7882615dc0de8a931a3605c42cc8509060a40bc07a89f680e3294c2bb8a7515260ca417e83111506299c0bd8c5a80b3133423a846b08f22d9c0c08b90801b11d42358479001a039c0068059073611d423c80af016e157420b841d16da2e1c01c80730c7e305419880711692094458f8e2b04ae2c0a062c47508f204140d98a50810313340404059801a11d423c84171519003623a84fd001a058c0628059030a078620b8a86830b105c0c1c1830aee29c20c1c27f05060a0450781b514c903160b1800d08e211d40c28b65018a15dc0c184cd1335060e1cd855d01da30f42668183159d06d602781e883670544043418582c600341cd847108ea15740c284cd036615cc56c41b3899a15cc5a38331030506160c284cd0736157423a89190555060e1ce818317010616266833108e211d40c28b47073a2e020c2c33108ea060c4ab82aa83070e7413f8183146207a4027857715ea0a0459441838506)))) (q (q (ReplayFast.packedGroup 6 0xccc059811102bd0426000895d12660a044a7400b81da028c0008023049217b42f7800b079a0ccc0848011025e280a088c00111ce23ec4cb8195029e244a084c001000e42cc02e895d126625e44838037054e06dc08489950aee263423381108017000412480a3053204e44ae894f0046002c49941398bda0c4456440ed8146000413440a3804609240038001049a2544126896d062207fc2db813904fe028c076829512c2235c15385a8827317b444d86030bde411c73e896308c61762076c5ed1136280c2f780110422180c334882d06ba09dc3fc81e11dfe05b2051c24d12da16dc18885ef0bda004412382110bbe004c79986691059008e011824d1175008e12488c9062217b400088b9000e23142db889b0eba17bc00880e504d222cc0118fa3042e0a7c85588c3079a0ccc23388bd115a0a9c0db80a281bf06dc05b40cd926209344b440678aca052a023c53b121d008e459853b117d0086000802111aa233c14088d2800f001c20b8047000209a401185e10666134a011c047000e00040118269065e177c2f185ff0c3a019c2be857b174a39541b140678002177c14f89fd0af5008e02382c70045011e00380be8047008c02384fd0bfe019c84185a30b59019e01184910bda17bc38f8311209200240088a03109a146c70283e11111011e2f786ff1382132c0768335008e144c09988df00ce0022011c023000e00041e640238046001c000824904c5008e2ff80230c3e001c06f80cd0b5a0004464895d126625e44c9899501ba00dc15381bb08f2044206fc5df0bfe008c30f849f133227f421e8007000223244ae893311ba0eac71840d3800225544ab8927024624da068c00101ba034c46a40bf8002098a011c47f000e00040118081130223244ae893301ba02fc07b84ad087a01cc320864d1c6223744fe898d082e208c4c440bf9192001c49989790046020448f84c9035a00044ae82a701ba262403981110c8e11dc23786a9132a26347318577129d020606f88bf008622ca011c411000e0004464895d126625e44c480dd006e008c38180cd00e610f422c864111ba19347184023919200dc000895d054e180c2f685ff123e06b4011846f131a42ac1e5844f11ba37c40a283b680472324000895d01ba03440ad4007800217b42ef85ff0bde02fc0038057082204e4126855f0a260d2c0a4848109a216044cc827f04e6008c4c4898d119225744a2806308de037415281af0c3e25e4381891f035a0e7404041af817e001c12685df00ae10442af8513069605242f785ed027213442c0802311920a5446e8945000225741528989131a11bc67c89c11326247c0d780d11375008e1ee8a030bde17b4008834b1c0a008a0a4d04321e504fe2ef8dda800f02fc2ef84171ec602fc0038417027e17bc1268311069605443b08133020a052209fc5ed027e05c20c9c55306950546476855311c9052618886030bda177c2f1824d0ec201c42af8343020e08bc1a59043090233cc16481ee811317b4207815e800f105c05f86030bfe23244c0898900720f0c04483b7000e241c126800112ba03744c489450eee26540a48ce7129d052605780ff8a26247c0a88008811300044ae80dd0bda17bc1268071026625143b0827f02f6352407e86411c6e19344a78089052a2372003c989027e001c1268944800f0534000895d01ba3f2431f874b1326199407f80071a76265467c8978827f177c7b141398bda0f2c22783fa817f02fc00085ed0bde22ec4b1814903fe25b4823841112ca04e42a7896f032642ac09f4193917600044a880dd0bbe259c2c0829511ae00cc34a413992c610444b2800112a2037430185ed0bfe17bc09c90ef0796259c3ab8ecb02f904e6000895101ba258c22781391b96259a0a4c00104cd04f615289a71a9102fe05f800112a222ec4b7896d1a9618fc35e90f5082e259205fc00104ce17b42ef85ef03fe02fc73e829513fa160205fc1ff0002180c2f685ff0bde04f40a482390aee12dc01889511176235c4a5817d050602fc0bd86cc8293000409fc577053504f61ee860308c217b4124896d11ae259c221884c8273258c22c88d681bf00e401b892c81a3180c2ff85ef1192247c0a8814f076e034448340a78d8e039a033c8ab029e2382000d049000204e4033834912d9019e00085df01be04f44b681f504ba232401b8fdf00ce2ec42d6848b090e263c4c486531319019e2ef8001027a07d44b6825d119209444a289950af60acc03380a713fa034c46e413d800204e650185ef0bda0044097c1711d09037e289834b000217b42ff80df025e17fc2b2813881bf144c2f685ff01be04be444812f1079037e00085130bfe037c09cc891108204be28e800881bf25b412e851306960b2c2ff8eb10b7e0f7424885bb084a160c29f406780ce263a053c1f919c634ca033c96d03ea097471588c9182a00dc31f88388003037c00082e113721d3c09f8e448003019c0f6825d099a25b44b280010aa6029a06fc06703da09742f18fd480cf07b42f182f10a260d2c00481f7042209940338945119200dc06f80cb0292241c1a1814f0e16247a06fc8c905c20ba42f089b908ca1d3c4c9813f1312134c2aa8331132a25e409e82b1037604e44c7406785e207b4289834b001207dc1708067116a00dc06f812f137204fe377848b160d04be2f180cb0292) (q (ReplayFast.packedGroup 6 0x8c45780011172001c00685e30bfe073c0e681c3117a22c419e824d0b9615dc01888b28067009400b80231182000445c800b001a11fc30188c3197a11bc1e381a7039e070c1ff88bd116230bc15380e1044100c634c88b6804b001c00584ab002e17fc2f080eb01f61f2a011c007001612ac006847f0002178c2ff82470b96008406781cd188e00340e181c9039a001c00084a5092213f4288841d0102008c188895d120e2434668891e8047146c2f6800511120194424402185921c0200bc4c9001b005c00580070b5e00042ff84ab082e10742e5800d12b625fc06e8d4b0c8e1aa4722800112b630f44bb82a718ae0b6448e839b0ab9003600085ff0b96107420b84a5095616bc722813b187a00344aa895712a600e41e1847503760ffc35f86c70ce6192403980db01a2244c5dc80af0cd605ec0c7894911ce242c1a7810102b900360068475004225c46838c951a95008623a80dd03760a9c0b1400d81ba01744bd89731a9606ec153864315a2003405b4017802e002c20b8e44802f231c00088b90016001c2ff84cd1182018c23a84ab094610742e588c9117e341c61e86c7117a0a9c0dd80e701c222c42ae81bf0e7a0b8c1638311032622d2005c007000242e2003c031000e00fc010800b002e008c01285b701fd00962f685df131e376c0b84023802e015c0188007007e008400585ed0bde008c012891b11de263c765813318a601c4082830912061f040a78088804b180c2ff85ef0b6e247c1db894518a604143768906802f015c01f80210016001c2f78017128600cc4778133004a05ec0ca893110be236a019c033000e005c2f68171131d00ce005813e804b000485985ed0bde04cc038817b032a09fc03b88da802f008401885b50b6e015c0008007007e42cc00586030bfe17bc4a28995002e18fc4ff807311ba00d401283b6802f0a9402e8017132611ac0b080c512f206e41988906802f1b2460a82a503861234600823d129e005c16185770e0e26344f888dc80630004005826706920084003800b007e018401882a500b600dc01980458a26210201bc6030bda17bc487891f062242244708ecb00e209fc0ef8ad121de245a019c513001207744484031800242cc488803100e618fc32386650d52315c49d8331141623e2018c5ed0bde00c401a8039006600dc472893d11a2248c09a8133008a01c42d38cb280c30004005826300ae002c2f68061128a01f413f807106224224472407d801601844a28007000200fc85985ef06224224472813302f606544688077806636844ff40618002001c01f90b300420a9403082d705721a92030c02100ae08442f7812b007e01841889089063101862f685ef04fe1c7409582110c0617fc03085f910ce1d843d58125076d01862f7812b0bda226c030813d006a3892030c5ed1afe226a02bc0010016099a01fc08f1156022c02b88bf0042002c45a82a500c2001c46280e50bde3b2c099817b007e231c03b88cb08da023421e843f088a230c454904501ae3dc40ca84d5115e03f408289a315cd01de0498007118a002c45a806100420a9402b88bf0116023c45585ef026600fc463817b1176177c460881908d201f467c88a9117a065403b88b08127001c462800b116a018401082a500ae22fc045808f115617bc099803f0992231a046c8bb011e22ac0458021001622d41528007118a03942f69029093609fc36b80710d1e0674459403f82f611ac09888b1032a22a4222803f0119023e04585132111022e01080070116231203fc1f900c217bc04788010126047403f408f810e049408d817e80af001c462802100ae022e2db88c880af00840118057011622a4051800b116a0a9400388c501ca17b416b86a30c9a023c10f80b3087a11046598795118502ce000808b000e231401080e5004622a402b80a3001622d415282d70d46193435586db011e0a6c8148a0908ce232c2bb88c2811f17bc09585ed18821fb43fc843d1dbe023a051c5ed04fe0a0c19188b6811723240458007118a42ac46184670046008400588b5054a03942f685b720520b5c21e86a521de30bc1e488c10aa6417a045c0230bda17bc13f871d000e231401085ef18a622ac46485b706224222012c1950265008e00580be8043001c0008959117242cc0058937004200042f685df12ba376c0af402180421904326863f00ba00044a8802311ce053447d833112a60ac40b084cb12b5008e00085ed0bde3b2c099817b004623540198ccb0116255421e8df0804717bc09980011ee206540828913029e23ea010c0010bda17bc28189551a6627fc039892711aa00d4473895100e23b2c09980a11be1002e1248007000217b42f7800b12b2263c008831100420334011821711360b441a4883c804700040038023216609242f6800b131e00840668d330c8e1aa412689590bde04e414f83cd016625d44778c210266065448d4021800e25a4005c0010046092430185e30bfe17bc05180ed001609fc0108ba506920f341998363022225744998979120e0a1c0db88dd008a02ac1db876f0049044600085ed0bde0c44059815f022223ec473814f0266063448941118bda17bc2db889b10823e8c49588e3073a04cc0c6890e804309fc0108109022217b42f7815f02e2238c5fb804d026a243c082814f11ed044618885ef0bda004410b889b0b6e) (ReplayFast.packedGroup 6 0x43c095804301ca03a4054412d821e04ac05485f50b2606a2087c5a3021d047e2d181a881d303a4306410f81523e34035827f01fe06a403385f50a4a16142dc85571d3a380c2dd82b1037603a4087405b825a00a62fa81a880333a4c070401189fa140401a4003805201c40d4800307e60042001c00307e601aa001c0df0256038c73f8de50432084c1ee83df01be12c407084d5087a03fc6268003012604c426d811f1abe13fc36880188007037c07f869d094e13fc00180e5173e2774248849707aa05647b4402984fe150a00fc0e1003e002428085fb0d3a024a00fc27f003e06a43d18e02803f10d429781eb08ae007c014820d00b5049624a80ee81d30dac1b8861b01c1020e00d809280d3026c051401784ee3bac1c7801704ee0dac0c28fe5035201ac292821100d204942a0406980d63f940d485f50a4a08442a0860f0c1a01a427e8583154e1c4400485e70a6a020c77286a681030c4c054407b86d60c141b3839f02aa029c0808188802f005c25282e900f60202063c3a101c9005e17481c10086031c00b85d10c2a173200bc1c10086005c0f880e915d5032e07c8f7b01dd031e0e08c2700870ce409d804304e6031c06581b0808704ec176862705363364390804302ed04ee1768627211504e60b48008826b144c84f406b8a2601aa024c513009104ce28981b481ab144c06a406f8a2601ba098c513033504be2899092824b144c2e741238a263e8a08ec5130719046e2898e9e8223144c85a40698a2601a2084c51314cd0416289842c8203144c34f40ff8a261c8a07ec513103d03ee289883681f3144c42240f18a261faa077c513100503b6289882e81d7144c3ef40e78a261efa072c5130ffd038628987fc81bf144c40340dd8a261fba06dc5130ff1035e28987f081a7144c3f440d18a261fea066c513112103162898842817f144c45340b78a2621d205ac513104102ce28987e68163144c41640af8a262092054c5131039029e28987c68147144c3e2409d8a261f8204ac5130fc9024e28987c2811f144c3e6408d82aa068c0cf808503a6112426b90168117143c0044089875a0022018c3050061009e1738026808f00c457b827107ae09c413b8046806b1ef40044001806a0002040c30504ee03c476c8f1f0b2e204203fc4eb001100b6167836c801b00b4006407d8c020c7417740778c760022039c371040901ae03587ac80e31f24004406d8d0a0022035c86900363dec409406586f63e02031c51310e501863348c4b042202a2000c0010805017e000872880bb00047be405b800214ca02bc0011799013e00089e2808f00047824043800240c2020c0011f7500fe0008f6a807300047da403780022e9a01ac0011b2500ce0008604806300042f540258c3609dc07886ff0f25008e27a8008804331441408350802f025457540098a260022006c5290349002e24f86228013006c40480091ef62172003c537005209ec18581d104863b4a000c00b000217fc2e5800d000e008412d80168043002c003841b1e22180c2f685ff12da05c4035817c802f001c20d84210016008400b89948043002c003841b1e22108421180010bda05c412a806b0292072c4718cad11d5005e0038989130224cc12a812312890036010800b1e22001c00680010bfe172c21184210046074c07781c303e6005c4ca890712ba263c4c4898112da017c15480e508d228141d48c2f01be25e200bc00700da17b400b402380163c4400085ff0b96001c30185ed0bde008c0b88031004a25f4475895511fe245c4bd85b508d204cc154805f0356060404e40318016001c000895f132224244b789211316039423481ab04aa41cc4a34025800e0004012895104aa096c06940258bda057c0b882a90b6600c407080251202153c0bc81d5111900c6003891b1232245423483c30a9e096c023856c804b017c2d982a9000e180c2f780e1035605e44c288ed08da06040a081328047002c0008995120e25744c789891302247c154846d00be039450281ab014d0086264800d801a108c003400d801a002c00080070842106c4bd898912ae262c4808987130a013c2d982a900be06e407280f9088a060446c400d87fa3912005c0070016096c00380010bfe108c2e884210836002c00685130c0617b42ef85ef103205c44ae8933004202d40848577050e11747f988dc8043001c00085ff0846174400685ed0016177c210841b103205c44ae8255128a0a944c4898107860104289898f126617bc53382991c1e15dc03f843f1319003600580230bde001c828810700d60954000842308361084006898112ba24cc4c78945120e24344c4804301ca0a940fc83c308d227ca006c00b000e106c01185ef026601ac72280210019008e003800b04aa144c30185df0bfe0edc211841b084220640a8834a8043001c210800703a601b400085ed0bbe17fc211841b0ba2206400bc17102a6057a006c00b000e178c0588cb68017001c00085ed12a225b4211841b084242e44b4896512c603942db8469140a1b1461786a90dae1ebc24e843d088a1e2c46b8ff304fe0b5c16d82a717b9001e005800d000e00042ff90b9211e11fc01085ca8017178c0058c990019002e00b800d001611fc01188c1004a00c40e48e550a2e230c26a8a91204500c6003800b095600042ff8033006210042e540318066))) (q (ReplayFast.packedGroup 6 0x4ac071801f01bd016e04a834d0005013e06f8f1d097a1c5c0354043802217cc09580df073600a407184b1008604640468d5f084e26bc0d4852d007d010e25f80de8083016c072403f844601aa01cc0a3024e02ba014c0410036180401485f3007200fc06f8183000a018c021831d00fa01da01fc10f001200fc00d8041005217cc6938427135e06a40278143019a084429680bc809f043c01f89e1008100e60878009007e010406489e1015d00a6020810f007e0024027802913c20322014c10f0036013c01c810f007e013c020802906e2278407d404f807e002408780af030602dc1b880288097036c0714043800a12540314041803613e4018c0cb010d00a630780290c1e1754018403f8036043c020803f0a02002406480fb06e2038c0de839f05de19a414080d68083180427e861f06d6006c2f9810f09f20104043804317ba060a021c0870be6006c6e780e501b602ea020c00901f6032407180cd1b5e0bbc06b403f821e02dc00d80398152373c043403189b207a4308400980120036013800d00150026021830500120d8c1b5800b1dde00c41d081d30a520c14004800b008200fc40585491ff6013a018c0c5008a3a740d4852700ba0104407400980620c1401f8008806314a4005400980160fcc0b38009001601d4068400b80360024021803100d600e404b800b00ca150410b804a80cb176c0328080801700e400d800b00d602b408840818152085c040409780d600c404b80e281d30b44033882a81b7049409540d1805e09ec4d58581090e10ea027c1d1009d033e00d80e4818f3a1406e40bd9aca01aa01bc43b1a1100c60078027008600c4314800d00d6006c04a8039001602b2018c027008600dc0048039096203c40688305018e041401880bd0a52109c2c0827b01e5031e01380370072003403580ad009502f66f080d68063009c068806b01b603741f082b7035214bc7258030815b009c00484b1012e3c7407840658a46174c0c84039807201940d440779b5e037201cc07700c6010c05b85f5007101de01380dd0036037c02180b700120034002806b0a0202b47cd8f7480cb14bc02180b7001200142808077084e15ec2c180650c2101de0218009016e001428084d9095e00c201cc0050012010c05b850114ad002e03b8eef004e01dc01c803709f2012c0218629001a01ac05e80d7042e35e418c830507ba04641b181a10016078a05ec027008600dc314800d00d601dc0258009015a02f406885010d3902f602180370c52009c006809700d502b601380090086037405b8f7505f2175c1f7836280ef00dc02580270012010c0aa800f0c5200340358077015a037405b8f750a022fb2056c027008600dc314800d00d6002404b8f5501a1025e1c5808680ef035c0028217096235e426f83dd084e12941ea404b8012010c0258077006e003c3144009826e002203bc01b01de012c09580e301be009c04a84b1001e039403b805980b201aa025c01b01c6037c02180a9009605547aa81368097009c006806b0036037c00484b1009603bc03bc01b1e3a037a025c01b01c6010c05485010d3a037a004c10f0066010c01c8009028a012c0a4848d021500e613c836706ca179c85f4009821e01dc0e88009033e1abc38d802f06ce04b40a485790071002608780970c52002402581c31979002604b810f001203d407b80bd015a163468840ad8b1a0d92004c0cf048a070476e8008812f079c3594077826205040a440439e6609ec18280c71d6e15d4079838f018e3adc00d8097148a010c03580270036021c06580ad07c201da056c1a900d614942f9853d1c0a02b204bc3051f42051c799857704f2025c38f8dd2818f006c2f98027001e031c0198f35026e3ccc13c826b02aa13f430980e902ca01ac5ef80dd0306018c06f82d1099d03a600d838f0be603a45ef803101ba018c06f85290a5e01ac0338384818f009c79a813702aa180475a84fd17be01de06a80dc80db040c004813d027e033a025c137021e052a01dc0a9024e027201ac09301c6076c01d804b00da05cc2f980a91aea00d2036c0e3012600b479680948097024c071802d012a3c84077403b82aa038c01d80e10706024a01dc09301c6076c016809500763a44054403b869a038c0ed85f3000604ac07783a305a20a2c1a78f20805b024c00885f30256008c077802d01ca3ca4071402d805a01dc008402d80221894011814f0065008e02580e10022024c01680570046037c0ab8344805b0044016806d01ca038c02580e1012604245f4402d887a0044025803b005a038a01dc62500ae008c872814d0712187a016c04b01c200442f9812b0126055413f80ff01ca3a240ed81870076031c773802d06de0b4c32584930a41053e26a84fa829b13540ba400989da00220a5c4ef001105262788008828b10dc00441418872002209fc50d001104f62888008827705bc004413782d60022098c4b9001104b625d8008821f13dc004410389660022074c5e5067d02ee1bf808680b73ca4049404b8022016c05d804b008706a42f9812b008601aa02dc0110be604ac05d81a9026e0e44443806a808704447584011821e04ac07485830022005c801401181523e34087812b0086039407080e300b60024096837100d6183c00881030222150410881c505ea024a02dc3711e4e175402d40e9825a) (q (ReplayFast.packedGroup 6 0x7c0888075023d000600180810006000400d801300ae13e401140038012001400680b30002032400180a3007200441088ea5010a002c0c5400d801e0002004c27f00fa004400280c9015e000c0518009016a435c005c1d9010d0026002830f026608443b6400580060c3c0848c4a8007000c0048f8d010e01ac0048027000a02bc00581290169002e0048027000a02bc00082e50e5a08447bc8086800b00240308a1f0012000417280071d4a0a641398ea704d633dc624836b02aa002c0e98199010e298c05b800501f22764036400b877a18047ae8c4a8013002c14880090021002e005800d0023021c7bc8669015d0036005806b042e02cc01880dc800f00041a4800700020bc42ce805e800f00843038007003a01f2003c0630162006c018812a800300340038173002a0044006800701d6011408d8c4b016200040668f371d1100560068011000e05cc08d8c4b00fa02c2003c007002a0094008803e802b00941878011000e04040068c4b01fa1be40004007802200940148019002a001c00b4015802200640128669002a3a5c03b80a2803300a400a8011004a006403e8211061e00ac75c8e8b01660f742a5813280570274051877901cd006601480250022001c00c8069013900a600180248033009477c8015802a0064108802900260e4403e40298032084400a80250022023c006800101ba036405e4019803200540128011011e003401480b70002037418c839f1e5a26d4090837303660e92014c6f91e12037200cc01505a2037437c8006802b00941878011011e02bc00c8669016e084401482cb05a2037400a90071d7d00a67738004804b004404180cf0036004401680951c76075c043401983060044047888501bd00460068011002600a4314803280230064012802b0036004401780e501521de404a402f805600bc018ca63010d00be008802b004a006405b81830ef20372008c025003600ac03080108057006c00480e1005e02ba012c0090036009400180e0804b006c006800301ca037c01280a101c6021c05d8f591ece00f424882cb09fa02247db8e0f032e1cb2012c01b00b5006600680190043006c0958003017d00660068173001a0114014800900e602c2006c5f3003600c4006803b01c60044054809300fa0062006c031001a00d401282fb0be619a401580b700420372006c035004a00dc00680af01663a0c08c8e0b097a01942ee8f750ade01aa01bc03500fa00940578e8b014500d6012802b0be6001c0188043015d00c600d80e503060094015ce05010d009600d802501ca17cc01880d3000e03f401580250062034c0c18035006e03b2018c025003603941ee8041001a03f401886688083006c01280e504fe00fe0c180a71d7201f407e402587ba006c012800d007e02bc06f804300820372021c5f3013602da020c0af00ba01242a5403f804a00bc00d803b801a17cc05480e1010e437c071403787ba0f84747806a806b0f7478b40318422085c2a5806a804b0094018801b006e00bc049803503b63e5a01bc01b01c604d4625807d019100c6012801b0be602dc04780df110a01f405740258be6001c00d802d0062009401c80a300f20c62012c01b005a312c2f9801b004a00b2018c5f3000e006c01680c91896009604d803a803b003c00040178cd200e418c401580e2004a001c0871ef6021c00d800501aa03740018109011e312c0578f370225000e7c6806b0026006c00480af189619a408c82110006005406e40138582004c00d80308027005c06a80dd007e004c00e8025006e17cc11d806b05de0dac2d1812f010e20ac2c881dd0f7500fe0c180178026007401280370476005c035402b8202312a012c01b004a044401f40258026007400d802501ca03bc01b8447084e0104021809500560162020c01d0036009401480ef0116013c257807e806f006c2f9812b00c600be7bd8086805717cc00d804b01c9007600d80e30026021c53180048027004c03e801c804b17cc00d812b008203ba00ec2c1002617cc05880b3019203f41688f59010d005e1f0852d088e2a7c0d440139f1a01ac37c80b50026005c2ad81a8802f20d405740138be602c42ad8066800f005c000c027060a35cc00085a1000e041c0298024800f000457585a104ae000457582771e3e168412c8305000e01bc07a820f0496402a003c0010b420c146b98027021a08ac012400184ee186c0138085003a001c5f18001013e024439082cb00f500060138007003a0c146b982771e3e009408a810d0002004c805802b015601ba015c253049e3942012c3051ae609dc78f8edb0186079400980550001001e1828d73020e02e4026802f0186001c023401d860a35cc13b8f1f004e014400e802b0276009405280c1006d009602883051ae6045430d833104ee02643cf802508622f3c2bf405184ee009c028800704521e5a028c027060a35cc13b8edb20ca186c0238d4101860144048879f028a15fc240848b0849020600d8010802f005c30d407d801201de03b830f021201dc18c807d00ee084410b80bc807700ec05b407d80ee047406340778036003c072803509fa021c7b380e2800717cc10b800280eb14942a08eb10245019609c811680bb2b34035404b803e03bc0958095009603a4071404b803e04ac04a82d1009616f42c18ec4803f016c04a834d0152) (ReplayFast.packedGroup 0 0x36000c00385af000201f4070822300d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24122 : (runProg 6 (evenMask 217) (s24122,get4 s24122 0) p24122).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h84 h91 h94 h100 h107 h108 h116 h117 h118
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u100 Z2270 100) 107) 108)
  have u112 := (R u108 (R u107 (R u100 Z2273 100) 107) 108)
  have u124 := (R u108 (R u107 (R u100 Z2276 100) 107) 108)
  have u76 := (R u108 (R u107 (R u100 Z2277 100) 107) 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s24122 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5363 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z843 65),Z6894,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1788 u36 36),(R u126 Z3202 126)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5830 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R (R Z7255 u28 28) u116 116),Z1077,Z1077⟩,(R u71 Z2013 71),Z3472⟩,⟨⟨(R u1 Z392 1),Z6206,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),Z7547,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2404,(R (R Z4022 u76 76) u112 112)⟩,⟨⟨Z657,(R Z6622 u116 116),Z657,Z657⟩,⟨(R u91 Z1584 91),Z7776,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z4827 u76 76)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z5540 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z892 84),(R Z6992 u28 28),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u108 (R u100 Z1859 100) 108),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z293,(R Z5866 u124 124),Z293,Z293⟩,⟨Z1129,(R Z7322 u28 28),Z1129,Z1129⟩,Z2059,Z3545⟩,⟨⟨Z452,Z6346,Z452,Z452⟩,⟨(R Z1336 u94 94),Z7635,(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),Z4295⟩,⟨⟨(R Z702 u94 94),(R Z6746 u116 116),(R Z702 u94 94),(R Z702 u94 94)⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2860,(R (R Z4884 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5650 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z941 u20 20) u27 27),Z7069,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,Z1928,Z3352⟩,⟨⟨(R u71 Z322 71),Z6002,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),Z7418,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3645⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z6426,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R (R u91 Z1392 91) u123 123),Z7700,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z4562 u106 106) u112 112)⟩,⟨⟨(R u71 Z739 71),Z6786,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1659,Z2912,Z4946⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5772 u106 106) u112 112) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z7204,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R Z1975 u118 118),Z3390⟩,⟨⟨(R u7 Z342 7),Z6110,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1215 84),Z7474,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2325,Z3754⟩,⟨⟨Z625,(R Z6534 u28 28),Z625,Z625⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z7746 u28 28) u116 116),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R Z2664 u116 116) u123 123),(R Z4738 u76 76)⟩,⟨⟨Z780,Z6833,Z780,Z780⟩,Z1729,(R u121 Z2952 121),(R Z5056 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5395 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R Z6899 u116 116),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u107 (R u100 Z1793 100) 107),Z3231⟩,⟨⟨Z268,(R (R Z5841 u112 112) u124 124),Z268,Z268⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z7273,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u71 Z2021 71),Z3491⟩,⟨⟨(R u65 Z421 65),Z6230,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z7558,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R Z2426 u43 43),(R (R Z4043 u76 76) u124 124)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z6646 u116 116),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1589,Z7818,Z1589,Z1589⟩,Z2834,(R (R Z4852 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5575 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z901 84),(R Z6996 u28 28),(R u84 Z901 84),(R u84 Z901 84)⟩,Z1893,(R (R Z3315 u112 112) u124 124)⟩,⟨⟨(R Z297 u69 69),Z5954,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u7 Z1139 7),Z7348,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2072,Z3550⟩,⟨⟨Z461,(R Z6362 u28 28),Z461,Z461⟩,⟨(R u91 Z1368 91),Z7653,(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R u121 (R u117 Z2538 117) 121),Z4403⟩,⟨⟨(R u7 Z707 7),Z6753,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1638,(R u117 Z2865 117),(R Z4889 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5736 u112 112) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 (R u84 Z952 84) 91),(R Z7080 u116 116),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),Z3359⟩,⟨⟨(R u71 Z330 71),(R Z6022 u116 116),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),Z7438,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u108 (R u107 Z2220 107) 108),Z3661⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z6450,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z7717,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,(R Z2611 u118 118),(R (R Z4583 u106 106) u124 124)⟩,⟨⟨(R u71 Z746 71),Z6795,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u65 Z1689 65),(R (R Z2925 u116 116) u118 118),Z4990⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5777 u106 106) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z7210,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u7 Z1984 7),Z3425⟩,⟨⟨(R u71 Z362 71),(R Z6130 u28 28),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1221 84),Z7506,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2339,Z3800⟩,⟨⟨Z632,(R Z6550 u28 28),Z632,Z632⟩,⟨(R Z1499 u125 125),(R Z7751 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2671,(R Z4768 u76 76)⟩,⟨⟨Z798,(R (R Z6846 u28 28) u116 116),Z798,Z798⟩,(R Z1736 u36 36),(R u121 Z2963 121),(R Z5245 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5405,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,Z6912,Z864,Z864⟩,(R u100 Z1845 100),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨Z285,(R (R Z5850 u112 112) u124 124),Z285,Z285⟩,⟨Z1103,Z7280,Z1103,Z1103⟩,Z2030,Z3503⟩,⟨⟨(R u65 Z428 65),Z6298,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1296,(R Z7589 u28 28),Z1296,Z1296⟩,(R u107 Z2440 107),Z4103⟩,⟨⟨Z682,Z6686,Z682,Z682⟩,⟨Z1594,Z7826,Z1594,Z1594⟩,Z2850,(R (R Z4860 u76 76) u106 106)⟩⟩,⟨⟨⟨Z35,(R (R Z5615 u106 106) u124 124),Z35,Z35⟩,⟨(R u84 Z905 84),Z7002,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u117 Z1900 117),Z3320⟩,⟨⟨(R u7 Z308 7),Z5970,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1146 7),Z7398,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u57 Z2089 57),Z3612⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z6382,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u91 Z1373 91),Z7668,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u121 Z2547 121),Z4446⟩,⟨⟨(R u7 Z716 7),(R Z6762 u116 116),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1649,Z2884,(R Z4895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5741 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1001 84),Z7157,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1952,Z3376⟩,⟨⟨Z334,Z6050,Z334,Z334⟩,⟨Z1197,(R Z7448 u28 28),Z1197,Z1197⟩,(R u107 Z2233 107),Z3670⟩,⟨⟨Z557,(R Z6494 u28 28),Z557,Z557⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z7730 u116 116),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,Z2620,(R (R Z4666 u112 112) u124 124)⟩,⟨⟨Z754,Z6803,Z754,Z754⟩,(R u65 Z1698 65),(R (R Z2930 u116 116) u118 118),(R (R Z5040 u112 112) u124 124)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5782 u106 106),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1049 u53 53),Z7231,(R Z1049 u53 53),(R Z1049 u53 53)⟩,(R u7 Z1992 7),Z3441⟩,⟨⟨(R u71 Z366 71),(R Z6162 u116 116),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1226 84),(R Z7528 u28 28),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R Z2346 u125 125),Z3854⟩,⟨⟨(R Z646 u69 69),Z6570,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1557,(R Z7756 u28 28),Z1557,Z1557⟩,(R (R Z2692 u20 20) u36 36),(R (R Z4782 u76 76) u124 124)⟩,⟨⟨(R Z808 u112 112),Z6886,(R Z808 u112 112),(R Z808 u112 112)⟩,Z1744,(R u57 Z3019 57),(R (R Z5296 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5411,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z883,Z6971,Z883,Z883⟩,(R u100 Z1851 100),Z3257⟩,⟨⟨Z289,Z5856,Z289,Z289⟩,⟨(R (R Z1124 u94 94) u118 118),Z7295,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R Z2052 u36 36),Z3519⟩,⟨⟨Z440,Z6322,Z440,Z440⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z7594 u28 28),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,Z2463,(R Z4274 u106 106)⟩,⟨⟨Z693,Z6717,Z693,Z693⟩,⟨Z1603,(R Z7846 u116 116),Z1603,Z1603⟩,(R u117 Z2855 117),(R (R (R Z4866 u76 76) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5637 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z915,Z7038,Z915,Z915⟩,(R u117 Z1914 117),Z3326⟩,⟨⟨(R u7 Z317 7),Z5986,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),(R Z7409 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 Z2126 121),Z3635⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R Z6410 u28 28),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R u91 Z1384 91),(R Z7690 u28 28),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2560,(R Z4462 u124 124)⟩,⟨⟨(R u7 Z723 7),Z6780,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1654 u94 94),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R Z4903 u76 76) u124 124)⟩⟩,⟨⟨⟨Z87,(R Z5750 u124 124),Z87,Z87⟩,⟨(R u84 Z1008 84),Z7195,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z1963,Z3384⟩,⟨⟨(R u7 Z338 7),Z6074,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1207 u20 20),Z7468,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3692⟩,⟨⟨Z615,Z6514,Z615,Z615⟩,⟨Z1484,(R (R Z7739 u28 28) u116 116),Z1484,Z1484⟩,Z2658,(R Z4703 u124 124)⟩,⟨⟨Z771,Z6824,Z771,Z771⟩,(R u65 Z1704 65),(R u57 Z2945 57),(R Z5045 u124 124)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z5823,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u117 Z1064 117),Z7242,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u7 Z1997 7),Z3447⟩,⟨⟨(R u71 Z370 71),Z6182,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1235,Z7534,Z1235,Z1235⟩,(R u126 Z2394 126),(R Z3974 u76 76)⟩,⟨⟨(R Z651 u69 69),(R Z6594 u116 116),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1579 u27 27),(R (R Z7761 u28 28) u116 116),(R Z1579 u27 27),(R Z1579 u27 27)⟩,(R u117 Z2764 117),(R Z4793 u76 76)⟩,⟨⟨(R u1 Z814 1),Z6890,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1757,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z5310 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5371 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),Z6895,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z1789 u36 36) u43 43),(R u126 Z3205 126)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5835 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,Z7260,Z1079,Z1079⟩,(R u71 Z2016 71),Z3475⟩,⟨⟨(R u1 Z398 1),Z6214,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),Z7551,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2411,(R Z4030 u76 76)⟩,⟨⟨Z663,Z6630,Z663,Z663⟩,⟨(R u91 Z1585 91),Z7781,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2825,(R (R Z4828 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5545 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z894 84),(R Z6993 u28 28),(R u84 Z894 84),(R u84 Z894 84)⟩,(R u108 (R u100 Z1862 100) 108),(R u126 Z3292 126)⟩,⟨⟨(R Z294 u69 69),Z5867,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1132 7),Z7337,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u100 Z2062 100),Z3546⟩,⟨⟨Z453,Z6350,Z453,Z453⟩,⟨(R Z1337 u94 94),Z7638,(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2507,(R Z4305 u124 124)⟩,⟨⟨(R Z703 u94 94),Z6749,(R Z703 u94 94),(R Z703 u94 94)⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u117 Z2862 117),(R (R Z4886 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5652 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z7072 u28 28),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,Z1931,Z3353⟩,⟨⟨(R u71 Z327 71),Z6006,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R Z7421 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z3647⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z6430,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R (R u91 Z1393 91) u123 123),Z7706,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,Z2596,(R Z4570 u106 106)⟩,⟨⟨(R u71 Z740 71),Z6788,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u1 Z1663 1),Z2913,(R Z4950 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5773 u106 106) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z7206,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R Z1976 u118 118),Z3412⟩,⟨⟨(R u7 Z343 7),Z6114,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1217,(R Z7491 u28 28),Z1217,Z1217⟩,Z2330,Z3756⟩,⟨⟨Z628,(R Z6538 u28 28),Z628,Z628⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7747 u28 28),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R Z2665 u123 123),(R Z4745 u76 76)⟩,⟨⟨Z782,Z6834,Z782,Z782⟩,Z1730,(R u121 Z2953 121),(R Z5198 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5397 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z853 65),Z6900,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u100 Z1794 100),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨Z269,(R Z5842 u112 112),Z269,Z269⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z7275,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R u71 Z2022 71),Z3498⟩,⟨⟨(R u65 Z422 65),Z6250,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R Z7568 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2427 u43 43),(R Z4046 u76 76)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z6650,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1590 91),Z7820,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2843,(R Z4856 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5580,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z902 84),(R Z6998 u28 28),(R u84 Z902 84),(R u84 Z902 84)⟩,(R Z1894 u53 53),Z3317⟩,⟨⟨(R u7 Z304 7),Z5958,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R Z7355 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u100 Z2075 100),Z3551⟩,⟨⟨Z472,Z6366,Z472,Z472⟩,⟨(R u91 Z1369 91),Z7655,(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R u121 Z2541 121),(R Z4415 u124 124)⟩,⟨⟨(R u7 Z710 7),(R Z6754 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1640,(R u117 Z2866 117),(R Z4891 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5737 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z997 84),(R Z7097 u28 28),(R u84 Z997 84),(R u84 Z997 84)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),Z3372⟩,⟨⟨(R u71 Z331 71),Z6026,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,Z7439,Z1182,Z1182⟩,(R u108 (R u107 Z2222 107) 108),Z3663⟩,⟨⟨Z547,(R Z6454 u28 28),Z547,Z547⟩,⟨(R u84 Z1431 84),Z7718,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R Z2612 u116 116) u118 118),Z4631⟩,⟨⟨(R u71 Z748 71),Z6798,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u65 Z1692 65),(R (R Z2926 u116 116) u118 118),(R Z5015 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5778 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,(R Z7217 u28 28),Z1023,Z1023⟩,(R u7 Z1986 7),Z3427⟩,⟨⟨(R u71 Z363 71),Z6138,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,Z7513,Z1222,Z1222⟩,(R Z2342 u125 125),Z3823⟩,⟨⟨Z635,(R Z6558 u28 28),Z635,Z635⟩,⟨Z1553,(R (R Z7752 u28 28) u116 116),Z1553,Z1553⟩,Z2677,(R Z4771 u76 76)⟩,⟨⟨(R Z805 u76 76),Z6850,(R Z805 u76 76),(R Z805 u76 76)⟩,(R Z1738 u36 36),(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z5266 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5406 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z871,(R Z6936 u28 28),Z871,Z871⟩,(R u108 (R u100 Z1846 100) 108),Z3245⟩,⟨⟨Z286,(R (R Z5852 u112 112) u124 124),Z286,Z286⟩,⟨Z1105,(R Z7285 u116 116),Z1105,Z1105⟩,Z2038,Z3505⟩,⟨⟨(R u65 Z430 65),Z6306,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z7590 u28 28),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R u107 Z2444 107),(R Z4114 u124 124)⟩,⟨⟨Z683,(R Z6702 u116 116),Z683,Z683⟩,⟨Z1595,Z7831,Z1595,Z1595⟩,(R u117 Z2852 117),(R (R (R Z4861 u76 76) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5616 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z906 84),Z7016,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u117 Z1903 117),Z3322⟩,⟨⟨(R u7 Z314 7),Z5974,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),Z7404,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 (R u107 Z2121 107) 121),Z3613⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R Z6394 u116 116),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R u91 Z1375 91),Z7672,(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u121 Z2548 121),Z4450⟩,⟨⟨(R u7 Z719 7),Z6768,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1650,Z2885,(R (R Z4896 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5742,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1002 84),Z7183,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1954,Z3378⟩,⟨⟨(R u7 Z335 7),Z6054,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1202,(R Z7450 u28 28),Z1202,Z1202⟩,(R (R u107 Z2241 107) u123 123),Z3689⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z6498,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z7733 u28 28),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2623,(R (R Z4667 u112 112) u124 124)⟩,⟨⟨Z758,(R Z6808 u28 28),Z758,Z758⟩,(R u65 Z1700 65),(R u57 Z2939 57),(R Z5041 u112 112)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z5786 u106 106) u124 124),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u117 Z1053 117),Z7232,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u7 Z1993 7),Z3443⟩,⟨⟨(R u71 Z367 71),Z6166,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1227 84),(R (R Z7529 u28 28) u116 116),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R Z2347 u125 125),Z3866⟩,⟨⟨(R Z647 u69 69),Z6574,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1563,(R (R Z7757 u28 28) u116 116),Z1563,Z1563⟩,(R u117 Z2757 117),(R Z4783 u76 76)⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z6887,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,(R u100 Z1750 100),(R u57 Z3020 57),Z5298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5415 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z887 u20 20),Z6973,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u108 (R u100 Z1853 100) 108),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z290,(R Z5860 u124 124),Z290,Z290⟩,⟨(R (R Z1126 u94 94) u118 118),Z7302,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R Z2053 u36 36),Z3521⟩,⟨⟨Z443,Z6330,Z443,Z443⟩,⟨Z1317,(R (R Z7595 u28 28) u116 116),Z1317,Z1317⟩,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),Z4282⟩,⟨⟨Z696,Z6720,Z696,Z696⟩,⟨Z1606,(R Z7852 u116 116),Z1606,Z1606⟩,Z2856,(R (R Z4867 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5638,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,(R Z7043 u28 28),Z917,Z917⟩,(R Z1919 u69 69),Z3327⟩,⟨⟨(R u71 Z319 71),(R Z5990 u28 28),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),(R Z7413 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 Z2128 121),Z3641⟩,⟨⟨Z493,Z6414,Z493,Z493⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z7695 u28 28) u116 116),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,Z2576,(R Z4463 u124 124)⟩,⟨⟨(R u7 Z725 7),Z6782,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1655 u94 94),(R (R (R Z2900 u54 54) u64 64) u184 184),Z4921⟩⟩,⟨⟨⟨Z88,(R Z5752 u124 124),Z88,Z88⟩,⟨(R u84 Z1010 84),Z7197,(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z1965,Z3385⟩,⟨⟨(R u7 Z339 7),Z6082,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1208 u20 20),Z7469,(R Z1208 u20 20),(R Z1208 u20 20)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3696⟩,⟨⟨Z618,Z6522,Z618,Z618⟩,⟨Z1485,(R Z7742 u28 28),Z1485,Z1485⟩,(R (R Z2660 u116 116) u123 123),Z4707⟩,⟨⟨Z774,(R Z6827 u116 116),Z774,Z774⟩,Z1706,(R u57 Z2946 57),Z5046⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z5825,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u117 Z1067 117),Z7243,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u71 Z2007 71),Z3469⟩,⟨⟨Z386,Z6190,Z386,Z386⟩,⟨(R u57 Z1242 57),Z7540,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2396 u106 106) u112 112),(R Z3986 u76 76)⟩,⟨⟨Z652,Z6602,Z652,Z652⟩,⟨(R u91 Z1580 91),(R (R Z7766 u28 28) u116 116),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z4797 u76 76) u124 124)⟩,⟨⟨(R u1 Z817 1),(R Z6891 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1763 u106 106),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R Z5312 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5376 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),Z6896,(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z1790 u36 36) u43 43),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩,⟨⟨Z247,(R Z5838 u112 112),Z247,Z247⟩,⟨Z1082,Z7267,Z1082,Z1082⟩,(R u71 Z2018 71),Z3488⟩,⟨⟨(R u65 Z415 65),Z6222,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z7552,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R Z2423 u43 43),(R (R Z4041 u76 76) u124 124)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z6634,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1586 91),Z7797,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2830,(R (R Z4836 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5549 u106 106) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,(R Z6994 u28 28),Z897,Z897⟩,(R (R u100 Z1867 100) u116 116),(R u126 Z3294 126)⟩,⟨⟨(R Z295 u69 69),(R Z5868 u124 124),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u7 Z1135 7),(R Z7341 u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u100 Z2068 100),Z3547⟩,⟨⟨Z456,Z6354,Z456,Z456⟩,⟨Z1338,(R Z7645 u28 28),Z1338,Z1338⟩,(R u57 Z2509 57),(R Z4307 u124 124)⟩,⟨⟨(R Z704 u94 94),Z6750,(R Z704 u94 94),(R Z704 u94 94)⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u117 Z2863 117),(R (R (R Z4887 u76 76) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5715 u106 106) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 (R u84 Z945 84) 91),Z7075,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,Z1937,Z3355⟩,⟨⟨(R u71 Z328 71),Z6010,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R Z7424 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u108 (R u107 Z2217 107) 108),Z3649⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z6442 u116 116),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u91 Z1421 91),Z7707,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R (R Z2607 u116 116) u118 118),(R Z4571 u106 106)⟩,⟨⟨(R u71 Z742 71),(R Z6791 u116 116),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u1 Z1666 1),Z2914,(R Z4977 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5774 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z7208,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,Z1977,Z3422⟩,⟨⟨(R u7 Z344 7),Z6118,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1219 84),Z7501,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2332,Z3757⟩,⟨⟨Z629,(R Z6542 u28 28),Z629,Z629⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7748 u28 28),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2667,(R (R Z4749 u76 76) u124 124)⟩,⟨⟨Z783,(R Z6841 u28 28),Z783,Z783⟩,(R Z1734 u36 36),(R u121 Z2961 121),(R Z5206 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5401 u112 112) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),Z6903,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u107 (R u100 Z1796 100) 107),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨Z270,(R Z5844 u112 112),Z270,Z270⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z7277,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u71 Z2023 71),Z3500⟩,⟨⟨(R u65 Z424 65),(R Z6286 u116 116),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R Z7578 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u107 Z2438 107),Z4058⟩,⟨⟨Z679,(R Z6666 u116 116),Z679,Z679⟩,⟨(R u91 Z1591 91),Z7822,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2848 u53 53),(R (R Z4857 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5584 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z903 84),(R (R Z6999 u28 28) u116 116),(R u84 Z903 84),(R u84 Z903 84)⟩,(R Z1897 u53 53),Z3318⟩,⟨⟨(R u7 Z305 7),Z5962,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),Z7377,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2080 u112 112),Z3609⟩,⟨⟨Z483,Z6370,Z483,Z483⟩,⟨(R u91 Z1370 91),Z7661,(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u121 Z2542 121),(R Z4430 u106 106)⟩,⟨⟨(R u7 Z713 7),Z6758,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1641,Z2876,(R (R Z4892 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5738,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z998 84),(R Z7130 u28 28),(R u84 Z998 84),(R u84 Z998 84)⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),Z3373⟩,⟨⟨(R u71 Z332 71),Z6030,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1184,(R Z7444 u28 28),Z1184,Z1184⟩,(R u108 (R u107 Z2224 107) 108),Z3665⟩,⟨⟨Z548,Z6466,Z548,Z548⟩,⟨Z1447,Z7720,Z1447,Z1447⟩,Z2613,(R Z4643 u124 124)⟩,⟨⟨(R u71 Z749 71),Z6800,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u65 Z1694 65),(R (R Z2927 u116 116) u118 118),(R (R Z5019 u106 106) u124 124)⟩⟩,⟨⟨⟨Z141,(R Z5780 u106 106),Z141,Z141⟩,⟨Z1044,Z7222,Z1044,Z1044⟩,(R u7 Z1987 7),Z3428⟩,⟨⟨(R u71 Z364 71),Z6142,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1223,Z7517,Z1223,Z1223⟩,(R Z2344 u125 125),Z3824⟩,⟨⟨Z641,(R (R Z6562 u28 28) u116 116),Z641,Z641⟩,⟨Z1555,(R Z7753 u28 28),Z1555,Z1555⟩,(R (R Z2689 u20 20) u36 36),(R (R Z4774 u76 76) u106 106)⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z6884,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,(R u100 Z1739 100),(R u126 (R u121 Z2996 121) 126),(R Z5274 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5409,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z873,Z6941,Z873,Z873⟩,(R u100 Z1848 100),Z3246⟩,⟨⟨Z287,Z5854,Z287,Z287⟩,⟨Z1108,Z7286,Z1108,Z1108⟩,Z2044,Z3506⟩,⟨⟨(R u65 Z431 65),(R Z6310 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z7591 u28 28),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u107 Z2446 107),(R Z4115 u124 124)⟩,⟨⟨Z689,(R Z6710 u116 116),Z689,Z689⟩,⟨(R u91 Z1597 91),(R Z7832 u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u117 Z2853 117),(R (R Z4862 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5631,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z909,Z7017,Z909,Z909⟩,(R u117 Z1905 117),Z3323⟩,⟨⟨(R u7 Z315 7),Z5978,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),Z7405,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 (R u107 Z2123 107) 121),Z3632⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z6398,(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R u91 Z1378 91),Z7675,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u121 (R u117 Z2550 117) 121),Z4451⟩,⟨⟨(R u7 Z720 7),Z6773,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1652,Z2888,(R Z4897 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5744,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1004 84),Z7189,(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z1957,Z3380⟩,⟨⟨(R u7 Z336 7),Z6058,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1203 u20 20),(R (R Z7451 u28 28) u116 116),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2295,Z3690⟩,⟨⟨Z599,Z6502,Z599,Z599⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z7735 u28 28),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2632,Z4699⟩,⟨⟨Z765,Z6821,Z765,Z765⟩,(R u65 Z1701 65),(R u57 Z2940 57),Z5042⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z5788 u106 106) u124 124),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u117 Z1056 117),Z7233,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u7 Z1995 7),Z3445⟩,⟨⟨(R u71 Z368 71),Z6174,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1228,Z7532,Z1228,Z1228⟩,(R u126 Z2382 126),Z3868⟩,⟨⟨(R Z649 u69 69),Z6582,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1574 u27 27),(R Z7758 u28 28),(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R u117 Z2758 117),(R Z4786 u76 76)⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z6888,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,(R u100 Z1751 100),(R u57 Z3029 57),(R Z5301 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5417 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z888 u20 20),Z6983,(R Z888 u20 20),(R Z888 u20 20)⟩,(R u108 (R u100 Z1855 100) 108),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z291,Z5861,Z291,Z291⟩,⟨(R (R Z1127 u94 94) u118 118),Z7304,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R Z2055 u36 36),Z3522⟩,⟨⟨Z444,Z6338,Z444,Z444⟩,⟨Z1322,(R Z7596 u28 28),Z1322,Z1322⟩,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R Z4286 u112 112)⟩,⟨⟨(R Z699 u94 94),(R Z6738 u28 28),(R Z699 u94 94),(R Z699 u94 94)⟩,Z1614,Z2858,(R (R Z4881 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5641 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z938 u20 20) u27 27),Z7048,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,Z1924,Z3328⟩,⟨⟨(R u71 Z320 71),Z5994,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),Z7415,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z3642⟩,⟨⟨(R Z514 u27 27),Z6418,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R u91 Z1390 91) u123 123),Z7697,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z4466⟩,⟨⟨(R u71 Z733 71),(R Z6783 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1656 u94 94),(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z4927 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5766 u106 106) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1013 84),Z7199,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R Z1971 u118 118),Z3386⟩,⟨⟨(R u7 Z340 7),(R Z6094 u116 116),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1209 84),(R Z7472 u116 116),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3750⟩,⟨⟨Z620,(R Z6526 u116 116),Z620,Z620⟩,⟨Z1487,(R Z7743 u28 28),Z1487,Z1487⟩,(R (R Z2661 u116 116) u123 123),(R Z4721 u124 124)⟩,⟨⟨Z777,Z6830,Z777,Z777⟩,Z1712,(R u57 Z2947 57),(R Z5049 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5826 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1070 u69 69),(R Z7250 u28 28),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u71 Z2010 71),Z3470⟩,⟨⟨Z387,(R Z6194 u28 28),Z387,Z387⟩,⟨(R u121 (R u91 Z1265 91) 121),Z7541,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,Z2401,(R Z3998 u76 76)⟩,⟨⟨Z653,Z6610,Z653,Z653⟩,⟨Z1581,(R Z7767 u28 28),Z1581,Z1581⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z4798 u76 76)⟩,⟨⟨(R u1 Z823 1),Z6892,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1765,(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R Z5338 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5380 u106 106) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),Z6898,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1791 u43 43),Z3211⟩,⟨⟨Z267,(R Z5840 u112 112),Z267,Z267⟩,⟨Z1088,Z7272,Z1088,Z1088⟩,(R u71 Z2019 71),Z3489⟩,⟨⟨(R u65 Z418 65),(R Z6226 u116 116),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z7554,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2425,(R (R Z4042 u76 76) u124 124)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z6642,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1588,Z7802,Z1588,Z1588⟩,Z2832,(R Z4837 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5570 u112 112) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z899,(R Z6995 u28 28),Z899,Z899⟩,Z1871,(R u126 Z3305 126)⟩,⟨⟨(R Z296 u69 69),(R Z5872 u124 124),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1137 7),Z7347,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u100 Z2069 100),Z3548⟩,⟨⟨Z459,Z6358,Z459,Z459⟩,⟨(R Z1340 u94 94),Z7652,(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u121 Z2535 121),Z4310⟩,⟨⟨Z705,Z6752,Z705,Z705⟩,Z1637,(R u117 Z2864 117),(R (R Z4888 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5730 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 (R u84 Z948 84) 91),Z7077,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),Z3357⟩,⟨⟨(R u71 Z329 71),Z6018,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),Z7428,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u108 (R u107 Z2219 107) 108),Z3651⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z6446,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R u91 (R u84 Z1422 84) 91),Z7712,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,(R (R Z2608 u116 116) u118 118),(R (R Z4582 u106 106) u124 124)⟩,⟨⟨(R u71 Z745 71),Z6794,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u1 Z1672 1),Z2924,(R Z4989 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5776 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z7209,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u7 Z1981 7),Z3424⟩,⟨⟨(R u71 Z361 71),Z6126,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1220 84),Z7503,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2336,Z3799⟩,⟨⟨Z631,(R Z6546 u28 28),Z631,Z631⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7749 u28 28),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2668,(R Z4750 u76 76)⟩,⟨⟨Z787,(R Z6845 u28 28),Z787,Z787⟩,(R Z1735 u36 36),(R u121 Z2962 121),(R Z5233 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5403,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),Z6910,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u107 (R u100 Z1799 100) 107),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨Z271,(R (R Z5845 u112 112) u124 124),Z271,Z271⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z7278,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,Z2024,Z3501⟩,⟨⟨(R u65 Z427 65),Z6294,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,(R Z7588 u28 28),Z1288,Z1288⟩,(R u107 Z2439 107),(R Z4082 u106 106)⟩,⟨⟨Z680,(R Z6682 u116 116),Z680,Z680⟩,⟨(R u91 Z1592 91),Z7824,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2849 u53 53),(R Z4858 u76 76)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5606 u124 124),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z904 84),(R Z7000 u28 28),(R u84 Z904 84),(R u84 Z904 84)⟩,Z1899,Z3319⟩,⟨⟨(R u7 Z306 7),Z5966,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),Z7382,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2083,Z3611⟩,⟨⟨(R Z487 u76 76),Z6374,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u91 Z1372 91),Z7667,(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u121 (R u117 Z2544 117) 121),Z4438⟩,⟨⟨(R u7 Z714 7),Z6759,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1642,Z2878,(R Z4893 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5740,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z999 84),(R (R Z7135 u28 28) u116 116),(R u84 Z999 84),(R u84 Z999 84)⟩,Z1951,Z3375⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z6046,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1191,(R Z7446 u28 28),Z1191,Z1191⟩,(R u107 Z2226 107),Z3666⟩,⟨⟨Z551,(R Z6486 u116 116),Z551,Z551⟩,⟨Z1461,Z7724,Z1461,Z1461⟩,Z2619,(R Z4655 u112 112)⟩,⟨⟨(R u71 Z751 71),Z6801,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u65 Z1695 65),(R Z2928 u118 118),(R Z5036 u112 112)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5781 u106 106) u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1046 u53 53),Z7226,(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R u7 Z1990 7),Z3430⟩,⟨⟨(R u71 Z365 71),Z6150,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1225 84),(R Z7524 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R Z2345 u125 125),Z3825⟩,⟨⟨Z644,(R Z6566 u28 28),Z644,Z644⟩,⟨Z1556,(R Z7754 u28 28),Z1556,Z1556⟩,(R (R Z2691 u20 20) u36 36),(R (R Z4777 u76 76) u112 112)⟩,⟨⟨(R (R Z807 u76 76) u112 112),Z6885,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,(R u100 Z1741 100),(R u126 (R u121 Z2998 121) 126),(R (R Z5275 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5410 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,(R Z6961 u28 28),Z882,Z882⟩,(R u108 (R u100 Z1849 100) 108),Z3247⟩,⟨⟨Z288,(R Z5855 u124 124),Z288,Z288⟩,⟨Z1114,(R Z7290 u116 116),Z1114,Z1114⟩,Z2050,Z3517⟩,⟨⟨Z436,Z6318,Z436,Z436⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z7592 u28 28),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R Z2451 u112 112),Z4262⟩,⟨⟨Z691,Z6713,Z691,Z691⟩,⟨(R u91 Z1598 91),Z7834,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u117 Z2854 117),(R (R Z4865 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5636 u112 112) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z910,Z7021,Z910,Z910⟩,(R u117 Z1911 117),Z3324⟩,⟨⟨(R u7 Z316 7),Z5982,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),Z7406,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u121 (R u107 Z2125 107) 121),Z3633⟩,⟨⟨(R Z491 u106 106),Z6406,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u91 Z1379 91),Z7679,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u121 (R u117 Z2551 117) 121),Z4458⟩,⟨⟨(R u7 Z722 7),Z6774,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1653 u94 94),Z2897,(R (R Z4901 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5745 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1007 84),(R Z7192 u28 28),(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z1959,Z3382⟩,⟨⟨(R u7 Z337 7),(R Z6062 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1205 u20 20),Z7463,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2310,Z3691⟩,⟨⟨Z609,Z6506,Z609,Z609⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z7738 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R Z2635 u179 179),(R Z4702 u124 124)⟩,⟨⟨Z770,Z6823,Z770,Z770⟩,(R u65 Z1703 65),(R u57 Z2941 57),Z5044⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z5821 u112 112) u124 124),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u117 Z1058 117),Z7241,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u7 Z1996 7),Z3446⟩,⟨⟨(R u71 Z369 71),Z6178,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1232,Z7533,Z1232,Z1232⟩,(R u126 Z2384 126),(R Z3935 u106 106)⟩,⟨⟨(R Z650 u69 69),Z6590,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1578 u27 27),(R Z7760 u28 28),(R Z1578 u27 27),(R Z1578 u27 27)⟩,(R u117 Z2761 117),(R (R Z4792 u76 76) u112 112)⟩,⟨⟨Z811,Z6889,Z811,Z811⟩,(R u100 Z1754 100),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R Z5305 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5519 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z891 84),Z6987,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u100 Z1857 100),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z292,(R Z5862 u124 124),Z292,Z292⟩,⟨(R (R Z1128 u94 94) u118 118),Z7314,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R u100 Z2057 100),Z3524⟩,⟨⟨Z447,(R Z6342 u116 116),Z447,Z447⟩,⟨Z1328,Z7617,Z1328,Z1328⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),Z4294⟩,⟨⟨(R Z701 u94 94),Z6743,(R Z701 u94 94),(R Z701 u94 94)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2859,(R (R Z4883 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5646,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z940 u20 20),(R Z7051 u116 116),(R Z940 u20 20),(R Z940 u20 20)⟩,Z1925,Z3351⟩,⟨⟨(R u71 Z321 71),Z5998,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),Z7416,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z3644⟩,⟨⟨(R Z515 u43 43),Z6422,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R u91 Z1391 91) u123 123),Z7699,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4535⟩,⟨⟨(R u71 Z736 71),Z6785,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1658 u94 94),(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z4935 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5768 u106 106) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1017 84),(R Z7200 u116 116),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R Z1974 u118 118),Z3388⟩,⟨⟨(R u7 Z341 7),Z6102,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1213 84),Z7473,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3753⟩,⟨⟨Z621,Z6530,Z621,Z621⟩,⟨Z1490,(R Z7745 u28 28),Z1490,Z1490⟩,(R (R Z2663 u116 116) u123 123),(R Z4734 u76 76)⟩,⟨⟨Z779,Z6831,Z779,Z779⟩,Z1720,(R u121 Z2951 121),(R Z5054 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5827,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R Z7252 u28 28),Z1076,Z1076⟩,(R u71 Z2012 71),Z3471⟩,⟨⟨(R u1 Z389 1),Z6202,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),Z7546,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2403,(R (R Z4010 u76 76) u106 106)⟩,⟨⟨Z654,Z6618,Z654,Z654⟩,⟨Z1583,(R (R Z7768 u28 28) u116 116),Z1583,Z1583⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z4824 u76 76) u124 124)⟩,⟨⟨(R u65 Z840 65),Z6893,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1787 u36 36) u43 43),(R u126 Z3200 126),(R Z5350 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24122 ok24122)
