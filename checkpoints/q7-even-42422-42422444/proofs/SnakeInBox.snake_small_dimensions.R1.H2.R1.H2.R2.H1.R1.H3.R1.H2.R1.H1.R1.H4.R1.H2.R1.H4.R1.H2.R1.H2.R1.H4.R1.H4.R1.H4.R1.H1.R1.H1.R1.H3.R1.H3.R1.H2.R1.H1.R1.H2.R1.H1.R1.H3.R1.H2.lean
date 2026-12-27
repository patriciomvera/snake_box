import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s26915 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98961147199495) (lf 90117) (lf 90117)) (node (lf 11476967587) (lf 9150485875051465343020) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 1117015860944044118) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15973613744) (lf 6272613645666841002010) (lf 15973613744) (lf 15973613744))) (node (node (lf 1155211) (lf 105562176667712) (lf 1155211) (lf 1155211)) (node (lf 10994520702000933650442) (lf 1008905279020646452) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6375989319) (lf 855775197792616456) (lf 6375989319) (lf 6375989319)) (node (lf 3211529) (lf 828753601907441700) (lf 3211529) (lf 3211529))) (node (node (lf 5570256915) (lf 1026943869403299936) (lf 5570256915) (lf 5570256915)) (node (lf 3959840787) (lf 1026920779055136822) (lf 3959840787) (lf 3959840787)) (node (lf 6376087635) (lf 855766401967898636) (lf 6376087635) (lf 6376087635)) (node (lf 3547567) (lf 104465416519728) (lf 3547567) (lf 3547567))) (node (node (lf 1946378261) (lf 8265042150715703230492) (lf 1946378261) (lf 1946378261)) (node (lf 864795044384964764) (lf 8412697187890150195264) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1876069) (lf 6051252713483388846100) (lf 1876069) (lf 1876069)) (node (lf 3416479) (lf 1071978764487688286) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335431) (lf 1116991672963498036) (lf 1335431) (lf 1335431)) (node (lf 55528894275589) (lf 8486484153190006341676) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729796874311) (lf 1035947769519194202) (lf 57729796874311) (lf 57729796874311)) (node (lf 8523817079) (lf 8191120065332397817882) (lf 8523817079) (lf 8523817079))) (node (node (lf 139275) (lf 109956934729735) (lf 139275) (lf 139275)) (node (lf 97318390243469) (lf 1026919679543509044) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644407632502259728) (lf 101164197281800) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3490073) (lf 828755801064947750) (lf 3490073) (lf 3490073))) (node (node (lf 10537312403) (lf 126453166358630) (lf 10537312403) (lf 10537312403)) (node (lf 101716973625493) (lf 1117002666804314170) (lf 101716973625493) (lf 101716973625493)) (node (lf 745501) (lf 828752500785184780) (lf 745501) (lf 745501)) (node (lf 3178833) (lf 999907981276201030) (lf 3178833) (lf 3178833))) (node (node (lf 846764701413228684) (lf 1116978477548617756) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115691323553) (lf 1117002666804346952) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731273252903) (lf 101165002588180) (lf 57731273252903) (lf 57731273252903)) (lf 864776894657298443))) (node (node (node (lf 4630814725) (lf 1026920777309929483) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 900818886352912436) (lf 1368103) (lf 1368103)) (node (lf 99135754527523827993837576) (lf 5903624711100845686792) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 206716307161192) (lf 7453232291282698944544) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1695883) (lf 123154631229516) (lf 1695883) (lf 1695883)) (node (lf 12819243183) (lf 8412580088802280210486) (lf 12819243183) (lf 12819243183)) (node (lf 1794259) (lf 8191246156226359771144) (lf 1794259) (lf 1794259)) (node (lf 3244331) (lf 104464745431078) (lf 3244331) (lf 3244331))) (node (node (lf 819742003734659206) (lf 810733703289798684) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107859607) (lf 119855223881786) (lf 101717107859607) (lf 101717107859607)) (node (lf 123160269373598) (lf 765688909446594572) (lf 123160269373598) (lf 123160269373598)) (node (lf 3514795) (lf 999907981678854214) (lf 3514795) (lf 3514795))) (node (node (lf 14966579355) (lf 7379508371979579588652) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 1008916276150272072) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720617126) (lf 7453223278585886048278) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 810742494416699403))) (node (node (node (lf 581639) (lf 9328836666) (lf 581639) (lf 581639)) (node (lf 12416589991) (lf 900818886621462580) (lf 12416589991) (lf 12416589991)) (node (lf 14698504387) (lf 675614717875765256) (lf 14698504387) (lf 14698504387)) (node (lf 17249018049) (lf 936853186835775520) (lf 17249018049) (lf 17249018049))) (node (node (lf 3288604689) (lf 136348502523990) (lf 3288604689) (lf 3288604689)) (node (lf 12953460911) (lf 981884780365398070) (lf 12953460911) (lf 12953460911)) (node (lf 47834326425623) (lf 6051198665889813790732) (lf 47834326425623) (lf 47834326425623)) (node (lf 3522869) (lf 999900283755282474) (lf 3522869) (lf 3522869))) (node (node (lf 50031738740763) (lf 1026906483658801180) (lf 50031738740763) (lf 50031738740763)) (node (lf 136902151184567) (lf 8486403099391829803072) (lf 136902151184567) (lf 136902151184567)) (node (lf 140752589668560) (lf 7674755338759085572108) (lf 140752589668560) (lf 140752589668560)) (node (lf 3309935) (lf 107759119564868) (lf 3309935) (lf 3309935))) (node (node (lf 106113677893777) (lf 1035922479140782124) (lf 106113677893777) (lf 106113677893777)) (node (lf 11953940559313576148996) (lf 1026943867054456908) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15168258218) (lf 104463671689238) (lf 15168258218) (lf 15168258218)) (lf 1008900883859898412)))) (node (node (node (node (lf 548871) (lf 98961818288139) (lf 548871) (lf 548871)) (node (lf 12013854883) (lf 1008900880974053420) (lf 12013854883) (lf 12013854883)) (node (lf 127007083520195) (lf 125352782102614) (lf 127007083520195) (lf 127007083520195)) (node (lf 974899) (lf 6272631660065350516762) (lf 974899) (lf 974899))) (node (node (lf 42334217805837) (lf 1008911876090232843) (lf 42334217805837) (lf 42334217805837)) (node (lf 783720904639398026) (lf 98964502921268) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027448519) (lf 747672311913824264) (lf 14027448519) (lf 14027448519)) (node (lf 3195149) (lf 7453250307880231714852) (lf 3195149) (lf 3195149))) (node (node (lf 14161191059) (lf 1035951068926492768) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 105558217064506) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 6125012663782550487052) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162439) (lf 8191264192615101841456) (lf 3162439) (lf 3162439))) (node (node (lf 10477894764999764770828) (lf 900805695837372444) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 105565935550638) (lf 8486511185782886891584) (lf 105565935550638) (lf 105565935550638)) (node (lf 1603338648727339044) (lf 7453205263087864905748) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3441023))) (node (node (node (lf 1597579) (lf 100064618299446) (lf 1597579) (lf 1597579)) (node (lf 12148056227) (lf 9150593961442522431532) (lf 12148056227) (lf 12148056227)) (node (lf 57729259986953) (lf 1026943868799320160) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523800679) (lf 891817190159335450) (lf 8523800679) (lf 8523800679))) (node (node (lf 647179) (lf 981894678989979720) (lf 647179) (lf 647179)) (node (lf 846773498580123788) (lf 900819985864540214) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 15101206735) (lf 891817188951375880) (lf 15101206735) (lf 15101206735)) (node (lf 3326235) (lf 7453277330577507614758) (lf 3326235) (lf 3326235))) (node (node (lf 12147925125) (lf 774704902915325980) (lf 12147925125) (lf 12147925125)) (node (lf 828761849185206420) (lf 123151745384506) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1567305452923486236) (lf 6272640659568023879692) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3342673) (lf 111063023288394) (lf 3342673) (lf 3342673))) (node (node (lf 2214846491) (lf 9150566931048665137180) (lf 2214846491) (lf 2214846491)) (node (lf 106115288670369) (lf 1026930672914841672) (lf 106115288670369) (lf 106115288670369)) (node (lf 108203214755541699262988326) (lf 891794095985967124) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 85771235721244))) (node (node (node (lf 13221568645) (lf 1116992772475125814) (lf 13221568645) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 1026919677798334516) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455598217) (lf 7453151213295266594824) (lf 114912455598217) (lf 114912455598217)) (node (lf 140754200477880) (lf 855777398426517536) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1433759) (lf 126450682920971) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 8265042165009354391606) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 909801897425715208) (lf 14698569875) (lf 14698569875)) (node (lf 3391789) (lf 891803991590617126) (lf 3391789) (lf 3391789))) (node (node (lf 2214780937) (lf 819740899189112860) (lf 2214780937) (lf 2214780937)) (node (lf 135802505322647) (lf 123153758814266) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843297) (lf 909828289194442764) (lf 1843297) (lf 1843297)) (node (lf 3457381) (lf 999910180702109770) (lf 3457381) (lf 3457381))) (node (node (lf 8191210140627843104918) (lf 9150395803058917769260) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624729795) (lf 1117002667207360584) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755017) (lf 7453232285785140805654) (lf 66527500755017) (lf 66527500755017)) (lf 94561892663307))) (node (node (node (lf 1630343) (lf 123154631229498) (lf 1630343) (lf 1630343)) (node (lf 11879620745) (lf 8412616116499787612212) (lf 11879620745) (lf 11879620745)) (node (lf 5167996941) (lf 693629116385280008) (lf 5167996941) (lf 5167996941)) (node (lf 3162371) (lf 7453367399271520305184) (lf 3162371) (lf 3162371))) (node (node (lf 10805715085) (lf 9329164374) (lf 10805715085) (lf 10805715085)) (node (lf 1450157) (lf 1116992771199778870) (lf 1450157) (lf 1450157)) (node (lf 103367511405016791359471638) (lf 828743704692031500) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3473719) (lf 104465013866538) (lf 3473719) (lf 3473719))) (node (node (lf 120407060603027) (lf 7379562406379015110684) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711688377) (lf 1008911876090331200) (lf 16711688377) (lf 16711688377)) (node (lf 140752589553824) (lf 5682272796012252938260) (lf 140752589553824) (lf 140752589553824)) (node (lf 3391859) (lf 936857580050448454) (lf 3391859) (lf 3391859))) (node (node (lf 864779649745649808) (lf 864785692227010604) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15369543875) (lf 1035953265466703948) (lf 15369543875) (lf 15369543875)) (node (lf 69826438291503) (lf 882787997316579350) (lf 69826438291503) (lf 69826438291503)) (lf 1116987273641295883)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008905281637974068) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 94566456328236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035941177416278150) (lf 8412724223781565628506) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2023651) (lf 828753601236353050) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017453136398098442) (lf 1035933476740448320) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 24741897609229) (lf 9150566944242804670516) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 765686709349597192) (lf 14966972619) (lf 14966972619)) (node (lf 3162383) (lf 792723701350400036) (lf 3162383) (lf 3162383))) (node (node (lf 12013756563) (lf 1117015862219309152) (lf 12013756563) (lf 12013756563)) (node (lf 169328347856932) (lf 1026926274868150330) (lf 169328347856932) (lf 169328347856932)) (node (lf 120410684874907) (lf 7453178237092054122508) (lf 120410684874907) (lf 120410684874907)) (node (lf 3342663) (lf 108864403341382) (lf 3342663) (lf 3342663))) (node (node (lf 86322065875085) (lf 1026906483658948636) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015575691422) (lf 1026926276613275712) (lf 105015575691422) (lf 105015575691422)) (node (lf 15369781444) (lf 828753600833699860) (lf 15369781444) (lf 15369781444)) (lf 774704900767711243))) (node (node (node (lf 7158066364012550996100) (lf 864791193341919286) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148121765) (lf 1035922480751755308) (lf 12148121765) (lf 12148121765)) (node (lf 57730333745221) (lf 1035953267077333092) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798647) (lf 891797394520850458) (lf 7986798647) (lf 7986798647))) (node (node (lf 81605370723245044590002182) (lf 1035937872303685639) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 1026920777309962294) (lf 3288719403) (lf 3288719403)) (node (lf 15101206673) (lf 999903580008464392) (lf 15101206673) (lf 15101206673)) (node (lf 3162407) (lf 909828290939273254) (lf 3162407) (lf 3162407))) (node (node (lf 5838725143) (lf 7084360458003596869660) (lf 5838725143) (lf 5838725143)) (node (lf 1396146124410372118) (lf 8456339514) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 69825498701911) (lf 7453232280287582666764) (lf 69825498701911) (lf 69825498701911)) (node (lf 3490135) (lf 122058139484248) (lf 3490135) (lf 3490135))) (node (node (lf 6375596059) (lf 9150593952646429409308) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933595545776) (lf 8265123239698251857992) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 135805726941383) (lf 81370840498196) (lf 135805726941383) (lf 135805726941383)) (lf 1008892084880637963))) (node (node (node (lf 11074183301) (lf 105557411708939) (lf 11074183301) (lf 11074183301)) (node (lf 15503515811) (lf 7379562419573154644020) (lf 15503515811) (lf 15503515811)) (node (lf 114362699792520) (lf 666607518621007880) (lf 114362699792520) (lf 114362699792520)) (node (lf 2097340) (lf 792721502327144480) (lf 2097340) (lf 2097340))) (node (node (lf 1187857) (lf 136348770959436) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 900819989488533558) (lf 1450033) (lf 1450033)) (node (lf 14094467220) (lf 999873890375893000) (lf 14094467220) (lf 14094467220)) (node (lf 3211569) (lf 909818391173873702) (lf 3211569) (lf 3211569))) (node (node (lf 5972959253) (lf 8486322014807327686684) (lf 5972959253) (lf 5972959253)) (node (lf 9076653869361651925142) (lf 1117019159478976570) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690018385) (lf 909831587729326092) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408231) (lf 122058542137432) (lf 3408231) (lf 3408231))) (node (node (lf 4362346525) (lf 8043600165833586163756) (lf 4362346525) (lf 4362346525)) (node (lf 15235375299) (lf 126450683002956) (lf 15235375299) (lf 15235375299)) (node (lf 1621361843598295112) (lf 104465953898518) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 900814492534374444))) (node (node (node (lf 13490004101) (lf 136347495383051) (lf 13490004101) (lf 13490004101)) (node (lf 101166882275492) (lf 98961818484788) (lf 101166882275492) (lf 101166882275492)) (node (lf 1695823) (lf 7453205256490795139080) (lf 1695823) (lf 1695823)) (node (lf 3252619) (lf 891800694129475616) (lf 3252619) (lf 3252619))) (node (node (lf 11879456905) (lf 1035947767908483083) (lf 11879456905) (lf 11879456905)) (node (lf 1581233) (lf 8486484158687564480566) (lf 1581233) (lf 1581233)) (node (lf 66526426882121) (lf 7453151215494289850380) (lf 66526426882121) (lf 66526426882121)) (node (lf 3440955) (lf 7453376411968333201450) (lf 3440955) (lf 3440955))) (node (node (lf 981871590655615114) (lf 8265006121918684200988) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 172627285327898) (lf 105561572606016) (lf 172627285327898) (lf 172627285327898)) (node (lf 1876195) (lf 855766402504769556) (lf 1876195) (lf 1876195)) (node (lf 3408249) (lf 999907975907491910) (lf 3408249) (lf 3408249))) (node (node (lf 1008911880453062800) (lf 8486367059599694495788) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15369543813) (lf 126452293746764) (lf 15369543813) (lf 15369543813)) (node (lf 1958063) (lf 7674755344256643710998) (lf 1958063) (lf 1958063)) (lf 819754091852234763)))) (node (node (node (node (lf 1335429) (lf 1035926879402246196) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 1035922479141011500) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933166964805) (lf 8486529214475047567450) (lf 48933166964805) (lf 48933166964805)) (node (lf 1859763) (lf 855777398023864346) (lf 1859763) (lf 1859763))) (node (node (lf 702640716170477700) (lf 105561572507659) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 97318390292645) (lf 9150593965840568942644) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 792708308187611144) (lf 16040845519) (lf 16040845519)) (node (lf 3293455) (lf 891817190830424100) (lf 3293455) (lf 3293455))) (node (node (lf 3556941843) (lf 1117018061242564708) (lf 3556941843) (lf 3556941843)) (node (lf 101716973740197) (lf 109956934729786) (lf 101716973740197) (lf 101716973740197)) (node (lf 120410617757850) (lf 855771899526119436) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195211) (lf 12752191592) (lf 3195211) (lf 3195211))) (node (node (lf 103914654638229) (lf 981870486714236956) (lf 103914654638229) (lf 103914654638229)) (node (lf 175926222913568) (lf 981894675969966152) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892455) (lf 855780696156143636) (lf 1892455) (lf 1892455)) (lf 810733704162213916))) (node (node (node (lf 1409392645) (lf 981884783653765174) (lf 1409392645) (lf 1409392645)) (node (lf 15369412773) (lf 8043600170231632674868) (lf 15369412773) (lf 15369412773)) (node (lf 48933703852041) (lf 855760904141242376) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781943) (lf 84669375381530) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433745) (lf 109960223506504) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 864791189114060854) (lf 7449468971) (lf 7449468971)) (node (lf 5839151171) (lf 882780299661443080) (lf 5839151171) (lf 5839151171)) (node (lf 3309863) (lf 101166210678822) (lf 3309863) (lf 3309863))) (node (node (lf 819742003734659206) (lf 8264952078723155656732) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1396180759362191382) (lf 136347495612474) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 105784551419033653416149022) (lf 855777397084340236) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244383) (lf 107764890927172) (lf 3244383) (lf 3244383))) (node (node (lf 12819112095) (lf 1026906485403975708) (lf 12819112095) (lf 12819112095)) (node (lf 9445602263833815416992) (lf 981894678385999944) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1108016365720846534) (lf 7453205264187376533526) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 1035913685531148316))) (node (node (node (lf 1105927) (lf 5100748811) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 8265006135112823734324) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175202411205714526218) (lf 7305586267904576503816) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 210015244632158) (lf 999900283084193824) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 5435957261) (lf 123154362794070) (lf 5435957261) (lf 5435957261)) (node (lf 1369121227842879504) (lf 1026920777310109750) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 52232775721031) (lf 1071931485487693832) (lf 52232775721031) (lf 52232775721031)) (node (lf 3375413) (lf 7453277332776530870314) (lf 3375413) (lf 3375413))) (node (node (lf 1261056275651919880) (lf 900805692213379100) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 106115288719541) (lf 900825484362317888) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287299617) (lf 7453376395475658784780) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342697) (lf 891820484265033796) (lf 3342697) (lf 3342697))) (node (node (lf 6510092321) (lf 900814488306401324) (lf 6510092321) (lf 6510092321)) (node (lf 55530505150531) (lf 1026940568519524428) (lf 55530505150531) (lf 55530505150531)) (node (lf 15235375275) (lf 999900282413105174) (lf 15235375275) (lf 15235375275)) (lf 94567328825388))) (node (node (node (lf 106507) (lf 900825487650652224) (lf 106507) (lf 106507)) (node (lf 101166882259080) (lf 1035926877187440692) (lf 101166882259080) (lf 101166882259080)) (node (lf 7449747535) (lf 855774098280972296) (lf 7449747535) (lf 7449747535)) (node (lf 3514795) (lf 999887084515426336) (lf 3514795) (lf 3514795))) (node (node (lf 14027202705) (lf 119855828156506) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 8486511180285328752694) (lf 3691421747) (lf 3691421747)) (node (lf 6510288969) (lf 666609717644263436) (lf 6510288969) (lf 6510288969)) (node (lf 3375425) (lf 909828291610361904) (lf 3375425) (lf 3375425))) (node (node (lf 18143888236565) (lf 864776898818342940) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559197) (lf 1035933474257289280) (lf 12953559197) (lf 12953559197)) (node (lf 15504007363) (lf 6051225691885624573972) (lf 15504007363) (lf 15504007363)) (node (lf 3506553) (lf 8781587038866296668234) (lf 3506553) (lf 3506553))) (node (node (lf 3422855203) (lf 900814489246040108) (lf 3422855203) (lf 3422855203)) (node (lf 56630687899719) (lf 1117012562409111638) (lf 56630687899719) (lf 56630687899719)) (node (lf 17248936113) (lf 936831192845123606) (lf 17248936113) (lf 17248936113)) (lf 864790088797028363))))) (node (node (node (node (node (lf 155653) (lf 98961147199499) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 900814491930394668) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 123153758814294) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 140753461969072) (lf 6493974574551758274586) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1269899) (lf 105562445103168) (lf 1269899) (lf 1269899)) (node (lf 11745468587) (lf 1026919677798563892) (lf 11745468587) (lf 11745468587)) (node (lf 7449731143) (lf 7305658325498614562824) (lf 7449731143) (lf 7449731143)) (node (lf 3227913) (lf 855775199671664676) (lf 3227913) (lf 3227913))) (node (node (lf 10134659219) (lf 1026943867054456843) (lf 10134659219) (lf 10134659219)) (node (lf 12282405043) (lf 1035927978309894198) (lf 12282405043) (lf 12282405043)) (node (lf 6376087579) (lf 7453160222693544607756) (lf 6376087579) (lf 6376087579)) (node (lf 3195205) (lf 7453376415266868084784) (lf 3195205) (lf 3195205))) (node (node (lf 1946378253) (lf 8412616103305648078876) (lf 1946378253) (lf 1946378253)) (node (lf 106115691372719) (lf 8486484164185122619456) (lf 106115691372719) (lf 106115691372719)) (node (lf 57731139264549) (lf 6272613642368306118676) (lf 57731139264549) (lf 57731139264549)) (lf 3359103))) (node (node (node (lf 1597575) (lf 98965107228724) (lf 1597575) (lf 1597575)) (node (lf 10773132750418740527108) (lf 9150566939844758159404) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120453641) (lf 1117012562812010586) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121147495) (lf 7453277323980437848090) (lf 8121147495) (lf 8121147495))) (node (node (lf 253969) (lf 109960223178824) (lf 253969) (lf 253969)) (node (lf 103915728511117) (lf 9150620987438333214772) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396644407632368042000) (lf 999900281473581064) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3195163) (lf 855777398829170726) (lf 3195163) (lf 3195163))) (node (node (lf 12147925139) (lf 136348502573176) (lf 12147925139) (lf 12147925139)) (node (lf 103915996881045) (lf 109959619084346) (lf 103915996881045) (lf 103915996881045)) (node (lf 794701) (lf 855774098549407756) (lf 794701) (lf 794701)) (node (lf 3211601) (lf 108864000032838) (lf 3211601) (lf 3211601))) (node (node (lf 846763051944411276) (lf 8265123215508996046876) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115557171377) (lf 109959619117128) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029808365607) (lf 101165002719252) (lf 61029808365607) (lf 61029808365607)) (lf 900805696441352220))) (node (node (node (lf 9463472261) (lf 1026920779927552054) (lf 9463472261) (lf 9463472261)) (node (lf 56628540137507) (lf 98961147248692) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912455614661) (lf 828743704423596040) (lf 114912455614661) (lf 114912455614661)) (node (lf 206716307161176) (lf 747685504979615776) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1302663) (lf 125351037075467) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 9150449851752004452406) (lf 16040468655) (lf 16040468655)) (node (lf 1728707) (lf 891787499989942280) (lf 1728707) (lf 1728707)) (node (lf 3260715) (lf 999903582021730342) (lf 3260715) (lf 3260715))) (node (node (lf 2214780949) (lf 819740897981153308) (lf 2214780949) (lf 2214780949)) (node (lf 100617327796375) (lf 1026943867054456890) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008928926708908190) (lf 855780695619272716) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375461) (lf 108864402686022) (lf 3375461) (lf 3375461))) (node (node (lf 12819095703) (lf 810742496027377708) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 9150611991234194735176) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 828753600967917590) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 810742500255236140))) (node (node (node (lf 1122439) (lf 119856096297018) (lf 1122439) (lf 1122439)) (node (lf 11879637129) (lf 900818887292551220) (lf 11879637129) (lf 11879637129)) (node (lf 981897982089117834) (lf 855768600722751496) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2105569) (lf 104464342777888) (lf 2105569) (lf 2105569))) (node (node (lf 5436088337) (lf 136348770959446) (lf 5436088337) (lf 5436088337)) (node (lf 1450159) (lf 1008906378532274230) (lf 1450159) (lf 1450159)) (node (lf 52232641372183) (lf 6124985642184786214924) (lf 52232641372183) (lf 52232641372183)) (node (lf 3359031) (lf 101166479114282) (lf 3359031) (lf 3359031))) (node (node (lf 85232590831888008332066826) (lf 1035913683047759900) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622839) (lf 9150485886046581620800) (lf 16711622839) (lf 16711622839)) (node (lf 123709957996704) (lf 909804096448970764) (lf 123709957996704) (lf 123709957996704)) (node (lf 3342703) (lf 7674755370644922777670) (lf 3342703) (lf 3342703))) (node (node (lf 123705863938193) (lf 1116987273641410604) (lf 123705863938193) (lf 123705863938193)) (node (lf 11953940561512800755716) (lf 1035951066443415628) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 130857051963562) (lf 999903580947988502) (lf 130857051963562) (lf 130857051963562)) (lf 1026915279751708679)))) (node (node (node (node (lf 286731) (lf 98965375336500) (lf 286731) (lf 286731)) (node (lf 15235080355) (lf 1026915279751970860) (lf 15235080355) (lf 15235080355)) (node (lf 927851487757353094) (lf 1117019159478976598) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 811059) (lf 6493992588950267789338) (lf 811059) (lf 811059))) (node (node (lf 80999653353768227677749252) (lf 1026926274868150279) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 8265123228703135580212) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 8781397851398063046664) (lf 14966989007) (lf 14966989007)) (node (lf 3244301) (lf 765702103586127908) (lf 3244301) (lf 3244301))) (node (node (lf 10403111059) (lf 1117015860944044039) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 105558888153146) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066955) (lf 6272586616372495335436) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211591) (lf 909823888732012592) (lf 3211591) (lf 3211591))) (node (node (lf 88521223397525) (lf 85767678951452) (lf 88521223397525) (lf 88521223397525)) (node (lf 105565935550622) (lf 9150593972437638709312) (lf 105565935550622) (lf 105565935550622)) (node (lf 1603336999258325028) (lf 720657310145576980) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3506559))) (node (node (node (lf 1335443) (lf 100059450884107) (lf 1335443) (lf 1335443)) (node (lf 15369281699) (lf 1008900882987483180) (lf 15369281699) (lf 15369281699)) (node (lf 48933703852101) (lf 9150621011627589025888) (lf 48933703852101) (lf 48933703852101)) (node (lf 8523800663) (lf 909831588668850202) (lf 8523800663) (lf 8523800663))) (node (node (lf 385055) (lf 981894679258415176) (lf 385055) (lf 385055)) (node (lf 846771849111306380) (lf 100060658876470) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101206729) (lf 909831587460890632) (lf 15101206729) (lf 15101206729)) (node (lf 3440925) (lf 104465954029606) (lf 3440925) (lf 3440925))) (node (node (lf 810733704834072708) (lf 8043555121041219354652) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 846776247694688404) (lf 125351037075514) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1826911) (lf 828753600296828940) (lf 1826911) (lf 1826911)) (node (lf 3227987) (lf 1071967774337515594) (lf 3227987) (lf 3227987))) (node (node (lf 2214846487) (lf 981870489130188828) (lf 2214846487) (lf 2214846487)) (node (lf 141300197695665) (lf 1035937872303800392) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143526599) (lf 891794097059708948) (lf 131407143526599) (lf 131407143526599)) (lf 85771235803164))) (node (node (node (lf 10000375941) (lf 100064618856502) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912193109417990) (lf 1035926877187293236) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114362699792580) (lf 7674512142180183867400) (lf 114362699792580) (lf 114362699792580)) (node (lf 140754200477880) (lf 7453250305681208459296) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1695903) (lf 126453166161996) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 8412616117599299239990) (lf 12819226791) (lf 12819226791)) (node (lf 14161584277) (lf 909801898499457032) (lf 14161584277) (lf 14161584277)) (node (lf 3440941) (lf 8191246172719034187814) (lf 3440941) (lf 3440941))) (node (node (lf 5972959255) (lf 8043600157037493141532) (lf 5972959255) (lf 5972959255)) (node (lf 135801968320663) (lf 1035953265466703930) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338137) (lf 101164465717260) (lf 6510338137) (lf 6510338137)) (node (lf 3506533) (lf 111063425941578) (lf 3506533) (lf 3506533))) (node (node (lf 1318945) (lf 810742499382820908) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 119852807929932) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738633) (lf 747680007421476886) (lf 66527500738633) (lf 66527500738633)) (lf 94567328596012))) (node (node (node (lf 1122313) (lf 125351036928011) (lf 1122313) (lf 1122313)) (node (lf 12416491657) (lf 8486403092794760036404) (lf 12416491657) (lf 12416491657)) (node (lf 44535388872717) (lf 828750301493461000) (lf 44535388872717) (lf 44535388872717)) (node (lf 3187075) (lf 7453376406470775062560) (lf 3187075) (lf 3187075))) (node (node (lf 11879456909) (lf 1008926169741606919) (lf 11879456909) (lf 11879456909)) (node (lf 12953460909) (lf 100064014549046) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038939215052822) (lf 855765302456254476) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3522871) (lf 999903582290165802) (lf 3522871) (lf 3522871))) (node (node (lf 120407194820755) (lf 864776895462899740) (lf 120407194820755) (lf 120407194820755)) (node (lf 1116998273120780468) (lf 1026926274868248640) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1859683) (lf 5903633724897170210836) (lf 1859683) (lf 1859683)) (node (lf 3539315) (lf 936857581124190278) (lf 3539315) (lf 3539315))) (node (node (lf 1008894837821505680) (lf 8043645201829859950636) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15369576645) (lf 1117018059967332428) (lf 15369576645) (lf 15369576645)) (node (lf 1648378493358686254) (lf 891795195497594902) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 1116987274916986924)))) (node (node (node (node (lf 1106053) (lf 1008905279020367883) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 981879282807259180) (lf 1351717) (lf 1351717)) (node (lf 1035941177349128326) (lf 8486511200076538052698) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023635) (lf 855775199000576026) (lf 2023635) (lf 2023635))) (node (node (lf 95118293082253) (lf 1116998269764829248) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055082509) (lf 981883683269722164) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 7305703361494888349704) (lf 16040714443) (lf 16040714443)) (node (lf 3211535) (lf 909828290805055524) (lf 3211535) (lf 3211535))) (node (node (lf 14161240211) (lf 123154363039840) (lf 14161240211) (lf 14161240211)) (node (lf 169328347856916) (lf 1035933474257109050) (lf 169328347856916) (lf 169328347856916)) (node (lf 122060489244874) (lf 693631315408535564) (lf 122060489244874) (lf 122060489244874)) (node (lf 3457353) (lf 111063426596938) (lf 3457353) (lf 3457353))) (node (node (lf 103914386186389) (lf 1035913683047907356) (lf 103914386186389) (lf 103914386186389)) (node (lf 1581121) (lf 9150620994035402981440) (lf 1581121) (lf 1581121)) (node (lf 15369781412) (lf 7453232284685629177876) (lf 15369781412) (lf 15369781412)) (lf 774704907143184412))) (node (node (node (lf 872488965) (lf 900819990092513334) (lf 872488965) (lf 872488965)) (node (lf 11611185285) (lf 1116987274044571692) (lf 11611185285) (lf 11611185285)) (node (lf 48933166948361) (lf 1117018060370149476) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986667575) (lf 891797395594592282) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187979) (lf 1035937874518523976) (lf 1187979) (lf 1187979)) (node (lf 3288719399) (lf 1035927976698921014) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322158224) (lf 104462732296200) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3211559) (lf 936849888703545382) (lf 3211559) (lf 3211559))) (node (node (lf 5838921751) (lf 7379508363183486566428) (lf 5838921751) (lf 5838921751)) (node (lf 1396180759362289702) (lf 123151745466426) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 69825364451415) (lf 747674510937079820) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195229) (lf 12348883032) (lf 3195229) (lf 3195229))) (node (node (lf 6375596055) (lf 1008892086894460956) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933595545760) (lf 8412697192288196706376) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 135805726941351) (lf 7453178242589612261398) (lf 135805726941351) (lf 135805726941351)) (lf 1026906483658555403))) (node (node (node (lf 13221666949) (lf 105562444922938) (lf 13221666949) (lf 13221666949)) (node (lf 12282355879) (lf 864790089602433076) (lf 12282355879) (lf 12282355879)) (node (lf 114362699776136) (lf 5903633718300100444168) (lf 114362699776136) (lf 114362699776136)) (node (lf 1720444884563640414) (lf 104465953980448) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1140957193) (lf 9060728908) (lf 1140957193) (lf 1140957193)) (node (lf 35737416622125) (lf 100061330112566) (lf 35737416622125) (lf 35737416622125)) (node (lf 1605780) (lf 74773770731528) (lf 1605780) (lf 1605780)) (node (lf 3244337) (lf 999890383721447462) (lf 3244337) (lf 3244337))) (node (node (lf 5972860937) (lf 9150404801462079504412) (lf 5972860937) (lf 5972860937)) (node (lf 9076626847213796245654) (lf 126452293746746) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690018337) (lf 104463000600588) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457383) (lf 12751536216) (lf 3457383) (lf 3457383))) (node (node (lf 6509830173) (lf 8264961094718503436332) (lf 6509830173) (lf 6509830173)) (node (lf 8338874188302428700867) (lf 136347495612492) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040878283) (lf 891813891356016662) (lf 16040878283) (lf 16040878283)) (lf 94567060308012))) (node (node (node (lf 13490069641) (lf 136348770959418) (lf 13490069641) (lf 13490069641)) (node (lf 96768164659336) (lf 981883680853688372) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436465227) (lf 720650713075810312) (lf 5436465227) (lf 5436465227)) (node (lf 3318163) (lf 7674755349754201849888) (lf 3318163) (lf 3318163))) (node (node (lf 14026940553) (lf 1035947770391609434) (lf 14026940553) (lf 14026940553)) (node (lf 1450129) (lf 9150566945342316298294) (lf 1450129) (lf 1450129)) (node (lf 5973401673) (lf 7674512144379207122956) (lf 5973401673) (lf 5973401673)) (node (lf 3473723) (lf 7674755355251759988778) (lf 3473723) (lf 3473723))) (node (node (lf 981870491076804746) (lf 8412580074508629049372) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1414162721943142426) (lf 981890277923536960) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15369789635) (lf 7453160227091591118868) (lf 15369789635) (lf 15369789635)) (node (lf 3424633) (lf 8781650087062056714310) (lf 3424633) (lf 3424633))) (node (node (lf 1335331) (lf 9150449846254446313516) (lf 1335331) (lf 1335331)) (node (lf 1026930679425286276) (lf 136347898544204) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911023) (lf 909809594007109654) (lf 16040911023) (lf 16040911023)) (lf 819754097556504628)))) (node (node (node (node (lf 1597573) (lf 1035926877187244043) (lf 1597573) (lf 1597573)) (node (lf 29140078338053) (lf 1116987273641639980) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729259987013) (lf 9150612001129799385178) (lf 57729259987013) (lf 57729259987013)) (node (lf 1728691) (lf 7453250302382673575962) (lf 1728691) (lf 1728691))) (node (node (lf 774698310208405636) (lf 105562445430848) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915460059301) (lf 1008905281033994292) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712209) (lf 104465953783816) (lf 1712209) (lf 1712209)) (node (lf 3326223) (lf 909831589339938852) (lf 3326223) (lf 3326223))) (node (node (lf 3557007381) (lf 125352782102539) (lf 3557007381) (lf 3557007381)) (node (lf 103915996995733) (lf 1008916274136809530) (lf 103915996995733) (lf 103915996995733)) (node (lf 999919527894007962) (lf 7305631306099873546252) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244363) (lf 107764488273988) (lf 3244363) (lf 3244363))) (node (node (lf 103914654638221) (lf 1008892084881113116) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691421857) (lf 1008916274136842312) (lf 106115691421857) (lf 106115691421857)) (node (lf 61029942616163) (lf 7453277320681902964756) (lf 61029942616163) (lf 61029942616163)) (lf 819740903416971292))) (node (node (node (lf 2483134469) (lf 1008906378532012039) (lf 2483134469) (lf 2483134469)) (node (lf 15369281669) (lf 8264961099116549947444) (lf 15369281669) (lf 15369281669)) (node (lf 57729796874249) (lf 7453115184498247565320) (lf 57729796874249) (lf 57729796874249)) (node (lf 136356019617974) (lf 7453223284083444187168) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1695889) (lf 9060401228) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 864791189785149494) (lf 7449468967) (lf 7449468967)) (node (lf 5839151123) (lf 882780300735184904) (lf 5839151123) (lf 5839151123)) (node (lf 3326247) (lf 1071957877524906022) (lf 3326247) (lf 3326247))) (node (node (lf 86871553228934) (lf 8412526031313100505116) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015777091751) (lf 1008926169741606970) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025195727) (lf 7305676342096147333132) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277151) (lf 909835989131280454) (lf 3277151) (lf 3277151))) (node (node (lf 14966595743) (lf 9150620974244193681436) (lf 14966595743) (lf 14966595743)) (node (lf 4765294659) (lf 8412724213885960978504) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846502) (lf 720658409657204758) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1116978478555529244))) (node (node (node (lf 73735) (lf 9328754746) (lf 73735) (lf 73735)) (node (lf 11879637157) (lf 8486367063997741006900) (lf 11879637157) (lf 11879637157)) (node (lf 12175256455500754599946) (lf 7453160220494521352200) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1720444884563640414) (lf 101165808025632) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2214731785) (lf 123154631229526) (lf 2214731785) (lf 2214731785)) (node (lf 1369129474381430800) (lf 1035927976699068470) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 52232775720983) (lf 5534689831825006821388) (lf 52232775720983) (lf 52232775720983)) (node (lf 3391797) (lf 792726999885283370) (lf 3391797) (lf 3391797))) (node (node (lf 1269787) (lf 85767007715356) (lf 1269787) (lf 1269787)) (node (lf 12416639157) (lf 8043681241621995257920) (lf 12416639157) (lf 12416639157)) (node (lf 141302345490641) (lf 891789697939456012) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162479) (lf 891820485338775620) (lf 3162479) (lf 3162479))) (node (node (lf 106113677910173) (lf 94563100737580) (lf 106113677910173) (lf 106113677910173)) (node (lf 55530505183301) (lf 1035947767908483148) (lf 55530505183301) (lf 55530505183301)) (node (lf 15973761226) (lf 101165136936982) (lf 15973761226) (lf 15973761226)) (lf 981879282806915079))) (node (node (node (lf 221195) (lf 105562176585792) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 1116991671688069172) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 7453223270889304653832) (lf 5302214727) (lf 5302214727)) (node (lf 3547567) (lf 87967910264864) (lf 3547567) (lf 3547567))) (node (node (lf 1204243) (lf 119855223881739) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 9150593966940080570422) (lf 3959857203) (lf 3959857203)) (node (lf 8120967257) (lf 8781316788803793485836) (lf 8120967257) (lf 8120967257)) (node (lf 3408193) (lf 101166881636400) (lf 3408193) (lf 3408193))) (node (node (lf 18143888236557) (lf 900805692481929244) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685058221) (lf 1116998268757917760) (lf 12685058221) (lf 12685058221)) (node (lf 15504007331) (lf 6272586620770541846548) (lf 15504007331) (lf 15504007331)) (node (lf 3539321) (lf 111057654448202) (lf 3539321) (lf 3539321))) (node (node (lf 2886000675) (lf 8265042159511796252716) (lf 2886000675) (lf 2886000675)) (node (lf 56630687883331) (lf 119855223881814) (lf 56630687883331) (lf 56630687883331)) (node (lf 16040730801) (lf 999881586957287446) (lf 16040730801) (lf 16040730801)) (lf 864790093830291508))))) (node (node (node (node (node (lf 286725) (lf 98965375254580) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 94563771973676) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768159698950) (lf 1035953265466703958) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17181573296) (lf 855771900465643546) (lf 17181573296) (lf 17181573296))) (node (node (lf 1400971) (lf 981890281211904064) (lf 1400971) (lf 1400971)) (node (lf 11611234467) (lf 1035926877187522612) (lf 11611234467) (lf 11611234467)) (node (lf 7449862223) (lf 7453232278088559411208) (lf 7449862223) (lf 7449862223)) (node (lf 3326217) (lf 7453232293481722200100) (lf 3326217) (lf 3326217))) (node (node (lf 10403094675) (lf 1035951066443415559) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 1116992771602710582) (lf 12148170915) (lf 12148170915)) (node (lf 6107521051) (lf 5903651734897633214476) (lf 6107521051) (lf 6107521051)) (node (lf 3227973) (lf 7674755358550294872112) (lf 3227973) (lf 3227973))) (node (node (lf 18143888187405) (lf 8486403079600620503068) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691372703) (lf 981890280339488832) (lf 106115691372703) (lf 106115691372703)) (node (lf 57731139018789) (lf 828750302298767380) (lf 57731139018789) (lf 57731139018789)) (lf 3383707))) (node (node (node (lf 1204363) (lf 98964502642699) (lf 1204363) (lf 1204363)) (node (lf 10773348923200854310916) (lf 981879285223211052) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57730333745223) (lf 8486529217773582450784) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121147479) (lf 909828290133966874) (lf 8121147479) (lf 8121147479))) (node (node (lf 647185) (lf 109956934729739) (lf 647185) (lf 647185)) (node (lf 846773498580123812) (lf 1035926878798266420) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 123709085573321) (lf 101164197412872) (lf 123709085573321) (lf 123709085573321)) (node (lf 3277083) (lf 7453250308979743342630) (lf 3277083) (lf 3277083))) (node (node (lf 10537312389) (lf 136348771008632) (lf 10537312389) (lf 10537312389)) (node (lf 846777897163571364) (lf 5771984954) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 794653) (lf 7453223273088327909388) (lf 794653) (lf 794653)) (node (lf 3244369) (lf 936859785516154954) (lf 3244369) (lf 3244369))) (node (node (lf 846764701413179532) (lf 8412697168098940895260) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115557171361) (lf 981894675970048072) (lf 106115557171361) (lf 106115557171361)) (node (lf 61029808136231) (lf 909831588266197012) (lf 61029808136231) (lf 61029808136231)) (lf 900805692213133323))) (node (node (node (lf 10000343173) (lf 1035927979182309430) (lf 10000343173) (lf 10000343173)) (node (lf 56628540203047) (lf 981883680853540916) (lf 56628540203047) (lf 56628540203047)) (node (lf 110514274869385) (lf 855765302187819016) (lf 110514274869385) (lf 110514274869385)) (node (lf 206716307046488) (lf 8191102054232423186464) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1433735) (lf 125353654517836) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 900819986133090358) (lf 11745452199) (lf 11745452199)) (node (lf 1728659) (lf 8781541966586139164680) (lf 1728659) (lf 1728659)) (node (lf 3309867) (lf 104464745562150) (lf 3309867) (lf 3309867))) (node (node (lf 1543675913) (lf 7084369465202851627036) (lf 1543675913) (lf 1543675913)) (node (lf 105015642742935) (lf 1035951066443415610) (lf 105015642742935) (lf 105015642742935)) (node (lf 123160269275294) (lf 7453277316283856453644) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391845) (lf 936859785918808138) (lf 3391845) (lf 3391845))) (node (node (lf 14966579351) (lf 8043591158634331406380) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 1026930674659786824) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755045) (lf 855775198732140566) (lf 66527500755045) (lf 66527500755045)) (lf 819749693805658123))) (node (node (node (lf 1237127) (lf 123151745236999) (lf 1237127) (lf 1237127)) (node (lf 12416508041) (lf 8043681235024925491252) (lf 12416508041) (lf 12416508041)) (node (lf 44535388921925) (lf 7453178234893030866952) (lf 44535388921925) (lf 44535388921925)) (node (lf 2105537) (lf 999903581619077152) (lf 2105537) (lf 2105537))) (node (node (lf 5436219409) (lf 9060728918) (lf 5436219409) (lf 5436219409)) (node (lf 12953460911) (lf 1026920777310191670) (lf 12953460911) (lf 12953460911)) (node (lf 103367511432038939215151174) (lf 6272559594774731063308) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3408183) (lf 891817191233077290) (lf 3408183) (lf 3408183))) (node (node (lf 87421711769747) (lf 1116978477548388380) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526453) (lf 105558888251456) (lf 12953526453) (lf 12953526453)) (node (lf 140752589668512) (lf 909804097522712588) (lf 140752589668512) (lf 140752589668512)) (node (lf 3482023) (lf 909835982286176326) (lf 3482023) (lf 3482023))) (node (node (lf 123708011454621) (lf 7379562415175108132908) (lf 123708011454621) (lf 123708011454621)) (node (lf 13490495683) (lf 1117015860944044108) (lf 13490495683) (lf 13490495683)) (node (lf 1957999) (lf 104463671820310) (lf 1957999) (lf 1957999)) (lf 1035922481355735084)))) (node (node (node (node (lf 548875) (lf 981883684142137396) (lf 548875) (lf 548875)) (node (lf 12013887651) (lf 1035922479140929580) (lf 12013887651) (lf 12013887651)) (node (lf 8486430125394151096454) (lf 126452293746774) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 679987) (lf 855774099488931866) (lf 679987) (lf 679987))) (node (node (lf 81000833945388945089052676) (lf 1026926274868150283) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 8412697181293080428596) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 855777396815904776) (lf 16040730831) (lf 16040730831)) (node (lf 3293453) (lf 855780697229885476) (lf 3293453) (lf 3293453))) (node (node (lf 12013723795) (lf 1117015861950873696) (lf 12013723795) (lf 12013723795)) (node (lf 819754100241744018) (lf 981890277923356730) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 122610245066907) (lf 6493947545257412608012) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227975) (lf 8781560002974881234992) (lf 3227975) (lf 3227975))) (node (node (lf 88521223397517) (lf 981870486714155036) (lf 88521223397517) (lf 88521223397517)) (node (lf 105565935485086) (lf 1008911878103760960) (lf 105565935485086) (lf 105565935485086)) (node (lf 1603338648727093284) (lf 720657311219318804) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3539327))) (node (node (node (lf 1597587) (lf 100064886734902) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 8486529189186280128556) (lf 99517413499043) (lf 99517413499043)) (node (lf 57729796874309) (lf 1035951068054077536) (lf 57729796874309) (lf 57729796874309)) (node (lf 8523800631) (lf 104463940255770) (lf 8523800631) (lf 8523800631))) (node (node (lf 647199) (lf 1008916276754251848) (lf 647199) (lf 647199)) (node (lf 846773498580074636) (lf 981884780365168694) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 123709085524113) (lf 936853185225162760) (lf 123709085524113) (lf 123709085524113)) (node (lf 3195173) (lf 882806693175001126) (lf 3195173) (lf 3195173))) (node (node (lf 5838659603) (lf 9150359765465805717532) (lf 5838659603) (lf 5838659603)) (node (lf 846777897163456660) (lf 126450682921018) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 53332690034775) (lf 855775198061051916) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359063) (lf 114361558040656) (lf 3359063) (lf 3359063))) (node (node (lf 6375612447) (lf 8412724189696705167388) (lf 6375612447) (lf 6375612447)) (node (lf 141300197630113) (lf 1117002666804428872) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407143526567) (lf 909808494495481876) (lf 131407143526567) (lf 131407143526567)) (lf 981870490002604060))) (node (node (node (lf 11074117765) (lf 100064014286859) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 1116991671687921716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 936859236700815496) (lf 666607517547266056) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17181909176) (lf 8781415878990712094752) (lf 17181909176) (lf 17181909176))) (node (node (lf 1695919) (lf 136348502523980) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 8486403093894271664182) (lf 16040452263) (lf 16040452263)) (node (lf 1720516) (lf 936823495189987336) (lf 1720516) (lf 1720516)) (node (lf 3457325) (lf 7674755353052736733222) (lf 3457325) (lf 3457325))) (node (node (lf 5972877321) (lf 8264961085922410414108) (lf 5972877321) (lf 5972877321)) (node (lf 7010591510958326464662) (lf 1117018059967332410) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338129) (lf 999900281742016524) (lf 6510338129) (lf 6510338129)) (node (lf 3539301) (lf 114361960693840) (lf 3539301) (lf 3539301))) (node (node (lf 4362346527) (lf 7379517379178834346028) (lf 4362346527) (lf 4362346527)) (node (lf 15235342531) (lf 123151745466444) (lf 15235342531) (lf 15235342531)) (node (lf 1621353597059760200) (lf 7453250300183650320406) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 864785690750451723))) (node (node (node (lf 4899086345) (lf 125353654517818) (lf 4899086345) (lf 4899086345)) (node (lf 12416589961) (lf 9150485879449511854132) (lf 12416589961) (lf 12416589961)) (node (lf 5436448781) (lf 855771899257683976) (lf 5436448781) (lf 5436448781)) (node (lf 3195139) (lf 891800693055733792) (lf 3195139) (lf 3195139))) (node (node (lf 14026940557) (lf 1008926172627337306) (lf 14026940557) (lf 14026940557)) (node (lf 11879686289) (lf 8265123229802647207990) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769431) (lf 7231790286609372577804) (lf 66526963769431) (lf 66526963769431)) (node (lf 3359035) (lf 104465013997610) (lf 3359035) (lf 3359035))) (node (node (lf 711654513434574986) (lf 864776896133988380) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 172627285393450) (lf 1035933474257207360) (lf 172627285393450) (lf 172627285393450)) (node (lf 6913040483) (lf 6272568606372032331796) (lf 6913040483) (lf 6913040483)) (node (lf 3252619) (lf 999907975236354118) (lf 3252619) (lf 3252619))) (node (node (lf 1008911880453079196) (lf 8265006130714777223212) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13490495621) (lf 125352782102604) (lf 13490495621) (lf 13490495621)) (node (lf 1958119) (lf 891795196571336726) (lf 1958119) (lf 1958119)) (lf 94566456066059)))) (node (node (node (node (lf 1138821) (lf 1008905281906409524) (lf 1138821) (lf 1138821)) (node (lf 29140078338083) (lf 1008900880974135340) (lf 29140078338083) (lf 29140078338083)) (node (lf 1646665) (lf 9150593986731289870426) (lf 1646665) (lf 1646665)) (node (lf 2023603) (lf 7453232287984164061210) (lf 2023603) (lf 2023603))) (node (node (lf 95118293049477) (lf 1116998270033264704) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351106279510458404) (lf 8412724202890844700724) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14966972615) (lf 7453277314084833198088) (lf 14966972615) (lf 14966972615)) (node (lf 3244303) (lf 936849888569327652) (lf 3244303) (lf 3244303))) (node (node (lf 7748434236364146507923) (lf 123153758814219) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387137825643986964) (lf 1116998268757737530) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122060489244826) (lf 8781343810401557757964) (lf 122060489244826) (lf 122060489244826)) (node (lf 3490121) (lf 114361961480272) (lf 3490121) (lf 3490121))) (node (node (lf 103914386186381) (lf 1116978477548535836) (lf 103914386186381) (lf 103914386186381)) (node (lf 21475369008) (lf 1035933475868033088) (lf 21475369008) (lf 21475369008)) (node (lf 125909249589412) (lf 855777397621211156) (lf 125909249589412) (lf 125909249589412)) (lf 810733698323546119))) (node (node (node (lf 2483101701) (lf 100064618528822) (lf 2483101701) (lf 2483101701)) (node (lf 15369347237) (lf 7379517383576880857140) (lf 15369347237) (lf 15369347237)) (node (lf 57729259970569) (lf 1117019159881777254) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712130791) (lf 7674755346455666966554) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187975) (lf 1117002667811340360) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 1116992771199549494) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 7305793433487435923464) (lf 1728595) (lf 1728595)) (node (lf 3227943) (lf 101166210547750) (lf 3227943) (lf 3227943))) (node (node (lf 84023517546408279781031942) (lf 810733699934355484) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1396180759362289686) (lf 125351037157434) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 69825364418639) (lf 8781397853597086302220) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293533) (lf 891820491110137924) (lf 3293533) (lf 3293533))) (node (node (lf 10805829787) (lf 8486529180390187106332) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933595480224) (lf 8486484168583169130568) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407143297191) (lf 828750302432985110) (lf 131407143297191) (lf 131407143297191)) (lf 1026906486276390940))) (node (node (node (lf 13221798021) (lf 109960223064122) (lf 13221798021) (lf 13221798021)) (node (lf 15503646887) (lf 864790090273521716) (lf 15503646887) (lf 15503646887)) (node (lf 1663051) (lf 828744803935240200) (lf 1663051) (lf 1663051)) (node (lf 210015244697710) (lf 909828290536620064) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 2214731789) (lf 119855827861590) (lf 2214731789) (lf 2214731789)) (node (lf 35737416605713) (lf 981884780365316150) (lf 35737416605713) (lf 35737416605713)) (node (lf 48934106587207) (lf 1071931485487562760) (lf 48934106587207) (lf 48934106587207)) (node (lf 3309873) (lf 8781650069469870669862) (lf 3309873) (lf 3309873))) (node (node (lf 5972959241) (lf 819740902544556060) (lf 5972959241) (lf 5972959241)) (node (lf 9076653869361651826838) (lf 136347898544186) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332689952801) (lf 999903580276899852) (lf 53332689952801) (lf 53332689952801)) (node (lf 3539303) (lf 122058542219358) (lf 3539303) (lf 3539303))) (node (node (lf 53330676293661) (lf 8486322023603420708908) (lf 53330676293661) (lf 53330676293661)) (node (lf 1613893) (lf 8456421452) (lf 1613893) (lf 1613893)) (node (lf 16040878251) (lf 909828289865531414) (lf 16040878251) (lf 16040878251)) (lf 94567328743468))) (node (node (node (lf 900799099506311300) (lf 8456192011) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101166211170440) (lf 1008905279020564532) (lf 101166211170440) (lf 101166211170440)) (node (lf 5436465223) (lf 8191075019440519381000) (lf 5436465223) (lf 5436465223)) (node (lf 3326211) (lf 909815091565248544) (lf 3326211) (lf 3326211))) (node (node (lf 11879587985) (lf 1117012563415990362) (lf 11879587985) (lf 11879587985)) (node (lf 12953460881) (lf 981884782781349942) (lf 12953460881) (lf 12953460881)) (node (lf 8120901719) (lf 666609716570521612) (lf 8120901719) (lf 8120901719)) (node (lf 3522875) (lf 909820589123387434) (lf 3522875) (lf 3522875))) (node (node (lf 981871590588432522) (lf 8486367050803601473564) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953559221) (lf 1008911876090413120) (lf 12953559221) (lf 12953559221)) (node (lf 15369789603) (lf 675621313871790100) (lf 15369789603) (lf 15369789603)) (node (lf 3449251) (lf 936859779073704010) (lf 3449251) (lf 3449251))) (node (node (lf 2617548835) (lf 864785694911365164) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 1008926169741606998) (lf 1630279) (lf 1630279)) (node (lf 16040911055) (lf 8191264178321450680342) (lf 16040911055) (lf 16040911055)) (lf 98959939239947)))) (node (node (node (node (lf 1138823) (lf 1116991672695062580) (lf 1138823) (lf 1138823)) (node (lf 55528894341157) (lf 8265123224305089069100) (lf 55528894341157) (lf 55528894341157)) (node (lf 40136939708425) (lf 1026940570264436826) (lf 40136939708425) (lf 40136939708425)) (node (lf 135255098540210) (lf 7674611231267590848538) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 774704907479523466) (lf 109960223096904) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 95119232770189) (lf 8486529193584326639668) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553310987325458780586000) (lf 891813890416492552) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3326231) (lf 104464611213348) (lf 3326231) (lf 3326231))) (node (node (lf 3556941829) (lf 1117019160754192486) (lf 3556941829) (lf 3556941829)) (node (lf 99517816152213) (lf 1026930672914726970) (lf 99517816152213) (lf 99517816152213)) (node (lf 794715) (lf 7453205258689818394636) (lf 794715) (lf 794715)) (node (lf 3342667) (lf 909835988728627270) (lf 3342667) (lf 3342667))) (node (node (lf 720662262378037388) (lf 1026906483659030556) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691389105) (lf 1026930672914759752) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029942616135) (lf 104465953882132) (lf 61029942616135) (lf 61029942616135)) (lf 85765799510027))) (node (node (node (lf 4630618117) (lf 1008906381149601846) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499013) (lf 8486322028001467220020) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745161) (lf 630578720528236552) (lf 57730333745161) (lf 57730333745161)) (node (lf 2039929) (lf 828753601639006240) (lf 2039929) (lf 2039929))) (node (node (lf 1302667) (lf 9328836684) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 8043645207327418089526) (lf 11879702699) (lf 11879702699)) (node (lf 6107586627) (lf 7674737322161552801800) (lf 6107586627) (lf 6107586627)) (node (lf 3162411) (lf 891817190964641830) (lf 3162411) (lf 3162411))) (node (node (lf 100065692762246) (lf 8486313007608072929308) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015777091735) (lf 1026940568519524410) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025195679) (lf 7453250294686092181516) (lf 123710025195679) (lf 123710025195679)) (node (lf 3318163) (lf 936857586895552582) (lf 3318163) (lf 3318163))) (node (node (lf 10671579287) (lf 1035913684658733084) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 8486511190180933402696) (lf 5033730115) (lf 5033730115)) (node (lf 1071983720075411622) (lf 8191075027137100775446) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1116978477548142603))) (node (node (node (lf 188423) (lf 9060401210) (lf 188423) (lf 188423)) (node (lf 12416508069) (lf 9150449850652492824628) (lf 12416508069) (lf 12416508069)) (node (lf 13893198019) (lf 675614716802023432) (lf 13893198019) (lf 13893198019)) (node (lf 2105593) (lf 891817190561988640) (lf 2105593) (lf 2105593))) (node (node (lf 3288473609) (lf 126452897726550) (lf 3288473609) (lf 3288473609)) (node (lf 1369129474381414416) (lf 1116992771199696950) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 48934106488855) (lf 5682263784414951669772) (lf 48934106488855) (lf 48934106488855)) (node (lf 3424565) (lf 909828291207708714) (lf 3424565) (lf 3424565))) (node (node (lf 32437539397651) (lf 981870486714007580) (lf 32437539397651) (lf 32437539397651)) (node (lf 136901614297269) (lf 8265042170506912530496) (lf 136901614297269) (lf 136901614297269)) (node (lf 123710025113761) (lf 891789699013197836) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244399) (lf 936856480538820676) (lf 3244399) (lf 3244399))) (node (node (lf 123705863954589) (lf 981879282807029804) (lf 123705863954589) (lf 123705863954589)) (node (lf 11953832472922519257092) (lf 1117012562409111628) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15973761194) (lf 891817189890899990) (lf 15973761194) (lf 15973761194)) (lf 981879286095626284))) (node (node (node (lf 352267) (lf 105558217064459) (lf 352267) (lf 352267)) (node (lf 32438613270563) (lf 98964502839348) (lf 32438613270563) (lf 32438613270563)) (node (lf 6375989323) (lf 738665111585325064) (lf 6375989323) (lf 6375989323)) (node (lf 3383707) (lf 999887085186564128) (lf 3383707) (lf 3383707))) (node (node (lf 5570207763) (lf 119856096591962) (lf 5570207763) (lf 5570207763)) (node (lf 3959873587) (lf 1008906380545622070) (lf 3959873587) (lf 3959873587)) (node (lf 8120901705) (lf 5682272791614206427148) (lf 8120901705) (lf 8120901705)) (node (lf 3440961) (lf 101166881767472) (lf 3440961) (lf 3440961))) (node (node (lf 2214830107) (lf 900805693153017884) (lf 2214830107) (lf 2214830107)) (node (lf 12685058205) (lf 105561572687936) (lf 12685058205) (lf 12685058205)) (node (lf 1859779) (lf 6493947549655459119124) (lf 1859779) (lf 1859779)) (node (lf 3187075) (lf 114356189331536) (lf 3187075) (lf 3187075))) (node (node (lf 3422871587) (lf 8412616112101741101100) (lf 3422871587) (lf 3422871587)) (node (lf 56630687948871) (lf 1026943867054456918) (lf 56630687948871) (lf 56630687948871)) (node (lf 17181819088) (lf 82470352125974) (lf 17181819088) (lf 17181819088)) (lf 900818890580885556))))) (node (node (node (node (node (lf 548869) (lf 98965106901044) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 981879282807177260) (lf 11476983971) (lf 11476983971)) (node (lf 113812943986883) (lf 1117018059967332438) (lf 113812943986883) (lf 113812943986883)) (node (lf 974947) (lf 7453205266386399789082) (lf 974947) (lf 974947))) (node (node (lf 1663115) (lf 1008911878707740736) (lf 1663115) (lf 1663115)) (node (lf 11745452195) (lf 1116991671688151092) (lf 11745452195) (lf 11745452195)) (node (lf 14027448523) (lf 747672310840082440) (lf 14027448523) (lf 14027448523)) (node (lf 3178765) (lf 855777398694952996) (lf 3178765) (lf 3178765))) (node (node (lf 12013707411) (lf 1035951068658057312) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 900825483422728250) (lf 12148170899) (lf 12148170899)) (node (lf 52232909905947) (lf 6051225687487578062860) (lf 52232909905947) (lf 52232909905947)) (node (lf 3342661) (lf 909823887658270768) (lf 3342661) (lf 3342661))) (node (node (lf 2214830101) (lf 9150485866255372320796) (lf 2214830101) (lf 2214830101)) (node (lf 864796144030826654) (lf 8412724209487914467392) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1603338648727339076) (lf 855771900062990356) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3408255))) (node (node (node (lf 1335435) (lf 98965375664180) (lf 1335435) (lf 1335435)) (node (lf 11611185315) (lf 8412724198492798189612) (lf 11611185315) (lf 11611185315)) (node (lf 48933166964745) (lf 9150612004428334268512) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121147447) (lf 101165405372442) (lf 8121147447) (lf 8121147447))) (node (node (lf 385035) (lf 109960491614280) (lf 385035) (lf 385035)) (node (lf 792728653582860428) (lf 1116991672091082804) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448521) (lf 882809989696618504) (lf 14027448521) (lf 14027448521)) (node (lf 3293467) (lf 828759099599880230) (lf 3293467) (lf 3293467))) (node (node (lf 12147990677) (lf 6641602571436743295004) (lf 12147990677) (lf 12147990677)) (node (lf 846777897163571348) (lf 119852807847994) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 630813) (lf 738667311682322444) (lf 630813) (lf 630813)) (node (lf 3293521) (lf 111063023157322) (lf 3293521) (lf 3293521))) (node (node (lf 1302559) (lf 8486484144393913319452) (lf 1302559) (lf 1302559)) (node (lf 106115557105825) (lf 1008916274136924232) (lf 106115557105825) (lf 106115557105825)) (node (lf 108203214782563847118798918) (lf 104463537471508) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 85767007469579))) (node (node (node (lf 11074084997) (lf 1116992772206690358) (lf 11074084997) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 1008905279020417076) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912455614601) (lf 7305577260705321746440) (lf 114912455614601) (lf 114912455614601)) (node (lf 17181909238) (lf 747685506053357600) (lf 17181909238) (lf 17181909238))) (node (node (lf 1695879) (lf 126452897726540) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 900819986804178998) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 7674755336560062316552) (lf 14698569923) (lf 14698569923)) (node (lf 3375405) (lf 7453367402570055188518) (lf 3375405) (lf 3375405))) (node (node (lf 5972877333) (lf 7379517370382741323804) (lf 5972877333) (lf 5972877333)) (node (lf 135802505322663) (lf 1117015860944044090) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610177917086) (lf 792710507210866700) (lf 122610177917086) (lf 122610177917086)) (node (lf 3424613) (lf 111063425810506) (lf 3424613) (lf 3424613))) (node (node (lf 14966841503) (lf 8264952087519248678956) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 1035937873914544200) (lf 15235326147) (lf 15235326147)) (node (lf 57731273498697) (lf 7305658333195195957270) (lf 57731273498697) (lf 57731273498697)) (lf 819749699509993516))) (node (node (node (lf 1368199) (lf 123151745237003) (lf 1368199) (lf 1368199)) (node (lf 12416589989) (lf 8265042163909842763828) (lf 12416589989) (lf 12416589989)) (node (lf 44535388921869) (lf 693629115311538184) (lf 44535388921869) (lf 44535388921869)) (node (lf 17248821441) (lf 104464342908960) (lf 17248821441) (lf 17248821441))) (node (node (lf 9731940489) (lf 8456421387) (lf 9731940489) (lf 9731940489)) (node (lf 12953460909) (lf 1035927976699150390) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038939215151126) (lf 6493920523659648335884) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3424567) (lf 909831589742592042) (lf 3424567) (lf 3424567))) (node (node (lf 120407194837147) (lf 85770363158556) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622837) (lf 981890277923455040) (lf 16711622837) (lf 16711622837)) (node (lf 1153045214564843680) (lf 1071933684510949388) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3359091) (lf 909835983359918150) (lf 3359091) (lf 3359091))) (node (node (lf 123708011454609) (lf 864785691555921964) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907571876035) (lf 123153758814284) (lf 125907571876035) (lf 125907571876035)) (node (lf 69826438291535) (lf 882787996242837526) (lf 69826438291535) (lf 69826438291535)) (lf 1116987273641295879)))) (node (node (node (node (lf 548899) (lf 1008905279020367879) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 1116987273641558060) (lf 15235113123) (lf 15235113123)) (node (lf 1035937878814244998) (lf 136347898544214) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1666396739890462770) (lf 7453223280784909303834) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 81000834017446539126980612) (lf 1026926277485690944) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 8486484157588052852788) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 7453250292487068925960) (lf 13893198023) (lf 13893198023)) (node (lf 3326221) (lf 7453277329477995986980) (lf 3326221) (lf 3326221))) (node (node (lf 14161207443) (lf 1117015860944044043) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 1008911876090232890) (lf 1482805) (lf 1482805)) (node (lf 122610245001371) (lf 855768600991186956) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293511) (lf 107764891713604) (lf 3293511) (lf 3293511))) (node (node (lf 103914654638235) (lf 1008892084881031196) (lf 103914654638235) (lf 103914654638235)) (node (lf 864796144030826654) (lf 8486529200181396406336) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 125909316706469) (lf 7453223277486374420500) (lf 125909316706469) (lf 125909316706469)) (lf 9060728843))) (node (node (node (lf 1597603) (lf 864791188308672523) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 9150620983040286703660) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120437257) (lf 1117015861346893920) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798679) (lf 7453376403172240179226) (lf 7986798679) (lf 7986798679))) (node (node (lf 647215) (lf 1026930675263766600) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 1008906378532044854) (lf 1433647) (lf 1433647)) (node (lf 14027399313) (lf 104462732165128) (lf 14027399313) (lf 14027399313)) (node (lf 3227941) (lf 891813892429758502) (lf 3227941) (lf 3227941))) (node (node (lf 3691241495) (lf 774704906270769180) (lf 3691241495) (lf 3691241495)) (node (lf 1499191) (lf 136347495530554) (lf 1499191) (lf 1499191)) (node (lf 69825498701915) (lf 7305658327697637818380) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424599) (lf 114361558171728) (lf 3424599) (lf 3424599))) (node (node (lf 2080595991) (lf 8486511165991677591580) (lf 2080595991) (lf 2080595991)) (node (lf 7121298999747529801888) (lf 109959619199048) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 127008828350631) (lf 999880487445659668) (lf 127008828350631) (lf 127008828350631)) (lf 1008892087498440732))) (node (node (node (lf 13221601413) (lf 100064887291958) (lf 13221601413) (lf 13221601413)) (node (lf 12282290339) (lf 98964502691892) (lf 12282290339) (lf 12282290339)) (node (lf 110514207752328) (lf 8191020976244990836744) (lf 110514207752328) (lf 110514207752328)) (node (lf 2105533) (lf 7453277327278972731424) (lf 2105533) (lf 2105533))) (node (node (lf 7600842271574581133446) (lf 136347495530507) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 9150485880549023481910) (lf 16040583343) (lf 16040583343)) (node (lf 1720468) (lf 936823496263729160) (lf 1720468) (lf 1720468)) (node (lf 3178801) (lf 909818390100131878) (lf 3178801) (lf 3178801))) (node (node (lf 2214764553) (lf 8412535038512355262492) (lf 2214764553) (lf 2214764553)) (node (lf 9076653869361651925158) (lf 125352782102586) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338081) (lf 101164465848332) (lf 6510338081) (lf 6510338081)) (node (lf 3359079) (lf 999913479236993104) (lf 3359079) (lf 3359079))) (node (node (lf 2214830097) (lf 819749695282135084) (lf 2214830097) (lf 2214830097)) (node (lf 14161633475) (lf 125351037157452) (lf 14161633475) (lf 14161633475)) (node (lf 1621361843598311496) (lf 7453277321781414592534) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 900814488306286599))) (node (node (node (lf 9740205138888510980100) (lf 126450682773515) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 828759099600830600) (lf 900818889976905780) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12248998395249496195084) (lf 7305631303900850290696) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 3227907) (lf 8191246169420499304480) (lf 3227907) (lf 3227907))) (node (node (lf 10805715081) (lf 1026940571136852058) (lf 10805715081) (lf 10805715081)) (node (lf 12953460881) (lf 8412697182392592056374) (lf 12953460881) (lf 12953460881)) (node (lf 6510288983) (lf 7305577262904345001996) (lf 6510288983) (lf 6510288983)) (node (lf 3391803) (lf 7453367404769078444074) (lf 3391803) (lf 3391803))) (node (node (lf 8043492070650799079562) (lf 8043645193033766928412) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 172627285393434) (lf 1116998268757835840) (lf 172627285393434) (lf 172627285393434)) (node (lf 15504023779) (lf 828744804740546580) (lf 15504023779) (lf 15504023779)) (node (lf 3375481) (lf 108858631192646) (lf 3375481) (lf 3375481))) (node (node (lf 1008911880453079184) (lf 8412580083304722071596) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907571875973) (lf 1117019159478976588) (lf 125907571875973) (lf 125907571875973)) (node (lf 1958095) (lf 8781541974282720559126) (lf 1958095) (lf 1958095)) (lf 819754097288069172)))) (node (node (node (node (lf 1204357) (lf 1026919677798285323) (lf 1204357) (lf 1204357)) (node (lf 55528357404707) (lf 1026915279752052780) (lf 55528357404707) (lf 55528357404707)) (node (lf 44535120453701) (lf 1008926171754922074) (lf 44535120453701) (lf 44535120453701)) (node (lf 1859795) (lf 828755800259641370) (lf 1859795) (lf 1859795))) (node (node (lf 6346382602072256233604) (lf 105562176995392) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1351104630041640972) (lf 8486511179185817124916) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714439) (lf 792708307113869320) (lf 16040714439) (lf 16040714439)) (node (lf 3260687) (lf 999900283352629284) (lf 3260687) (lf 3260687))) (node (node (lf 1220629) (lf 1117018059967332363) (lf 1220629) (lf 1220629)) (node (lf 169328347742228) (lf 109956263641146) (lf 169328347742228) (lf 169328347742228)) (node (lf 122060489179290) (lf 6272613637970259607564) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162443) (lf 12752191576) (lf 3162443) (lf 3162443))) (node (node (lf 88521223348365) (lf 85770363306012) (lf 88521223348365) (lf 88521223348365)) (node (lf 21475368992) (lf 109956934762568) (lf 21475368992) (lf 21475368992)) (node (lf 15369535652) (lf 7453250299084138692628) (lf 15369535652) (lf 15369535652)) (lf 810733698323546123))) (node (node (node (lf 4630585349) (lf 100064886964278) (lf 4630585349) (lf 4630585349)) (node (lf 12148056197) (lf 819754093328646196) (lf 12148056197) (lf 12148056197)) (node (lf 57730333810761) (lf 5460866824533992112136) (lf 57730333810761) (lf 57730333810761)) (node (lf 16712130743) (lf 909811794104107034) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302673) (lf 1117002668079775816) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 7379562420672666271798) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 7674728314962298044424) (lf 6107619411) (lf 6107619411)) (node (lf 3260711) (lf 999900283486847014) (lf 3260711) (lf 3260711))) (node (node (lf 100615985488019) (lf 8043591149838238384156) (lf 100615985488019) (lf 100615985488019)) (node (lf 11437512780695877238806) (lf 126450683002938) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364418591) (lf 828755799320117260) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211615) (lf 909834889619652676) (lf 3211615) (lf 3211615))) (node (node (lf 10805829783) (lf 9150611967044938924060) (lf 10805829783) (lf 10805829783)) (node (lf 9445602264933327044768) (lf 9150566955237920948296) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 135805189808295) (lf 855771900197208086) (lf 135805189808295) (lf 135805189808295)) (lf 1035913683047514123))) (node (node (node (lf 7231862348606289805445) (lf 109955995090955) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127005875298467) (lf 8043645206227906461748) (lf 127005875298467) (lf 127005875298467)) (node (lf 99739700883462732043010058) (lf 855766401699463176) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 210015244697694) (lf 101165807894560) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 3288473613) (lf 119856096297046) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681342992) (lf 1008906378532192310) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48934106587159) (lf 999873891047030792) (lf 48934106587159) (lf 48934106587159)) (node (lf 3326257) (lf 855780697632538666) (lf 3326257) (lf 3326257))) (node (node (lf 1261056276323024916) (lf 864776894657544220) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 9076653868811560468630) (lf 900825483691229248) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288929) (lf 7453367388276404027404) (lf 6510288929) (lf 6510288929)) (node (lf 3228009) (lf 7674737355146901635140) (lf 3228009) (lf 3228009))) (node (node (lf 4362346513) (lf 864785690750566444) (lf 4362346513) (lf 4362346513)) (node (lf 55530236715075) (lf 1008926169741606988) (lf 55530236715075) (lf 55530236715075)) (node (lf 16040681643) (lf 101165136805910) (lf 16040681643) (lf 16040681643)) (lf 94567060389932))) (node (node (node (lf 1138699) (lf 9329164346) (lf 1138699) (lf 1138699)) (node (lf 101166882275464) (lf 1026919677798481972) (lf 101166882275464) (lf 101166882275464)) (node (lf 6376005711) (lf 720650714149552136) (lf 6376005711) (lf 6376005711)) (node (lf 3449251) (lf 909815092638990368) (lf 3449251) (lf 3449251))) (node (node (lf 14027071633) (lf 1117012563684425818) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 8412724203990356328502) (lf 1466419) (lf 1466419)) (node (lf 66526963769417) (lf 8191020978444014092300) (lf 66526963769417) (lf 66526963769417)) (node (lf 3350935) (lf 909820590197129258) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 9150449837458353291292) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 1026926274868330560) (lf 12953559213) (lf 12953559213)) (node (lf 1892579) (lf 675621314945531924) (lf 1892579) (lf 1892579)) (node (lf 3473785) (lf 936859780147445834) (lf 3473785) (lf 3473785))) (node (node (lf 2885984291) (lf 900814488574951468) (lf 2885984291) (lf 2885984291)) (node (lf 47834058006599) (lf 1026940568519524438) (lf 47834058006599) (lf 47834058006599)) (node (lf 17248936145) (lf 936831191771381782) (lf 17248936145) (lf 17248936145)) (lf 98965375107124)))) (node (node (node (node (lf 1204359) (lf 1116991671687872523) (lf 1204359) (lf 1204359)) (node (lf 55528357404677) (lf 8412697176895033917484) (lf 55528357404677) (lf 55528357404677)) (node (lf 48933703852103) (lf 9150621008329054142554) (lf 48933703852103) (lf 48933703852103)) (node (lf 2023543) (lf 765696604954247194) (lf 2023543) (lf 2023543))) (node (node (lf 774704907278172292) (lf 109960491532360) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 103915728511141) (lf 9150611980239078457396) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396576851988690042896) (lf 909828288926007304) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3408153) (lf 909817290588504100) (lf 3408153) (lf 3408153))) (node (node (lf 99516339626131) (lf 126452897923174) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447573) (lf 1035937872303685690) (lf 103916265447573) (lf 103916265447573)) (node (lf 745549) (lf 8191075021639542636556) (lf 745549) (lf 745549)) (node (lf 3391821) (lf 108863999901766) (lf 3391821) (lf 3391821))) (node (node (lf 846764701413228692) (lf 1035913683047989276) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115691389089) (lf 1035937872303718472) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029942616103) (lf 909828289731313684) (lf 61029942616103) (lf 61029942616103)) (lf 85771235573788))) (node (node (node (lf 2483200005) (lf 1008906378532012043) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 9150404814656219037748) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135754527527676485877828) (lf 5534689829625983565832) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1693419988264484952) (lf 855775199403229216) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1433739) (lf 119856096297036) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 8265006136212335362102) (lf 11879702695) (lf 11879702695)) (node (lf 12470404365078690807826) (lf 891787498916200456) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3195179) (lf 909831589474156582) (lf 3195179) (lf 3195179))) (node (node (lf 100066162565254) (lf 9150395794262824747036) (lf 100066162565254) (lf 100066162565254)) (node (lf 135802505339063) (lf 1117012562409111610) (lf 135802505339063) (lf 135802505339063)) (node (lf 123160269373646) (lf 765688908372852748) (lf 123160269373646) (lf 123160269373646)) (node (lf 3342687) (lf 108864402554950) (lf 3342687) (lf 3342687))) (node (node (lf 12819095707) (lf 1116978477951549468) (lf 12819095707) (lf 12819095707)) (node (lf 5570601027) (lf 9150593976835685220424) (lf 5570601027) (lf 5570601027)) (node (lf 1108012517094375590) (lf 720658410730946582) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1116978478823964700))) (node (node (node (lf 319495) (lf 5771837451) (lf 319495) (lf 319495)) (node (lf 11208532105) (lf 864790092957876276) (lf 11208532105) (lf 11208532105)) (node (lf 14698537163) (lf 8191029983444245594120) (lf 14698537163) (lf 14698537163)) (node (lf 17249018081) (lf 909831589071503392) (lf 17249018081) (lf 17249018081))) (node (node (lf 5435957257) (lf 126453166162006) (lf 5435957257) (lf 5435957257)) (node (lf 11879702701) (lf 100064014467126) (lf 11879702701) (lf 11879702701)) (node (lf 52232641470487) (lf 5903624713299868942348) (lf 52232641470487) (lf 52232641470487)) (node (lf 3473717) (lf 101166478983210) (lf 3473717) (lf 3473717))) (node (node (lf 50031738724379) (lf 1008892084880883740) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526455) (lf 8412616123096857378880) (lf 12953526455) (lf 12953526455)) (node (lf 141302345375905) (lf 8781541968785162420236) (lf 141302345375905) (lf 141302345375905)) (node (lf 3285391) (lf 936856481612562500) (lf 3285391) (lf 3285391))) (node (node (lf 123708011454623) (lf 1008900880973905964) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926681079912863791333380) (lf 119855223881804) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15973564586) (lf 909831588400414742) (lf 15973564586) (lf 15973564586)) (lf 1008900880973791243))) (node (node (node (lf 614411) (lf 105562445021248) (lf 614411) (lf 614411)) (node (lf 10994466657705893576714) (lf 981883680853770292) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449731147) (lf 828753600028393480) (lf 7449731147) (lf 7449731147)) (node (lf 3178761) (lf 1071944679627227168) (lf 3178761) (lf 3178761))) (node (node (lf 1812127763) (lf 1026943867054456839) (lf 1812127763) (lf 1812127763)) (node (lf 3959840803) (lf 8486529194683838267446) (lf 3959840803) (lf 3959840803)) (node (lf 1794139) (lf 5903633720499123699724) (lf 1794139) (lf 1794139)) (node (lf 3522881) (lf 909831590145245232) (lf 3522881) (lf 3522881))) (node (node (lf 15944730714125) (lf 8043681221830785957916) (lf 15944730714125) (lf 15944730714125)) (node (lf 12684992669) (lf 8265123235300205346880) (lf 12684992669) (lf 12684992669)) (node (lf 1859747) (lf 7453178241490100633620) (lf 1859747) (lf 1859747)) (node (lf 3219847) (lf 122052770775128) (lf 3219847) (lf 3219847))) (node (node (lf 11208532131) (lf 8486403088396713525292) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 1035951066443415638) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17181819056) (lf 6051252716781923729434) (lf 17181819056) (lf 17181819056)) (lf 900818886352863243))))))
set_option maxRecDepth 524288 in
private def p26915 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x430e8618f12a05706dc032902aa1a715f40184ef582a63bd2868c2970dbe1b363b286cca19f0ddc1524ecf82a63b3a09cc065036e04e4081810f099d43361478d48a197432c0bd817919e1432e68e817f1b1143161358d24a14f09fc35f86c50efe1cf4368868d05ae022c1c990a6a17b0a3c1468d249bbf42f475f8eff1dce377c71590c51cbe052c7a350c7851a09ac74d50c580f643148638d50a1933a6c1358f12a18f0acc03d81fb051e09fc35f877f0da2035c16c50c581de0acc03180431e2609ac8618e9b00ea3d2c072828d1e8a412422385a11e75430e0fd82b304d63a6c146904504fd43061358eb0a17f010c0739034a17b32ac85dd0bb1bbd026604080e90131411e0409046a17705347a35085829a3b3a209c06908251a960a68ef4876f421435243af876e193c1d750b98a62284a38ec6f70e3942de0828030a16b06dc0674fa980923ea2859c4150941406e06b901a8493017c12450b181ca11dc05846978d2e02c2857c04301ce40f2856c0f90916033a855c2e3019d42a625586048e131c2433f50a782ee07a2852c3c108b51c3638680b0a03b0adc80e50a38e161c663bf87188d23016c05886910efa19fc037800520450bb617680cea14303d40f54345868a0e4284fc32f07214276019808e8d371a6c058509b81621a443be867f00dd3ece2aa8fb28ce3016c33850998d2202c2811d02304911da63c087690c1d425e34186d28e1b1c341255031802202c4818866ca12b1cf4362507b867a41ea382c76d0e09424e08190628e231bdc38850918d2602c27d9c0b109423ecc348508f858617f2846d07d0731422e160838ca11306cc805836f210f1e1c377c7810ddd42163af86c2a10706fc165838ca10309fc045907f8d8a1cf4346507d8ee61bf283dc39d01913fae31086408ddb3fac37647738eea1dca34cc699016141e639887410f1541de0a183129f830bec18946bd8d7a3f0416b5075822e133a7f9c3951fe61bb2839d003062141c631585310cad41be17d8310a0db1114266506b8b8a3e72834c2fd06dd40ee074903a8f071e143c1900aa0cf0bec1b786ed0f0a1dbc3205065891a033a339c0e70ce5405605b80bd2029418e03281c3067a04e282fc39f01de07a235bc2fb20bd093602f86970d6e02c42f3824ca0c309fc05890310d7d1ad63b686b48d071db4341505f86223f841b7505d8f0a1bb282dc0cb072141661889057a0061902822c6bf208a0b627dcc0451f71401680286408d131dfc3445019a0320b6204dc081013519f633e87830cad41562c490278c1e409c3a1505387aa1332824c07d00be07ec824827f20871acc820c77f0d7d1c3682186b48d7307941dc409b81da026a358c05f209119ce0408043012d19ae35886b90cd619cc33f870f20811a5634a80b08ce302c434886950cd619c433f870d2083410403750518eda1c32827c449099941361dd90490802412e35c873d0e1d41260fd8248a08f0a2c04d50458efe1b42821c76d0d291b5633986d4a083001c200503f809a40f6040809aa07702040cb9014a0731d7c352503788860fca81ac081013140a681486b0a0671df435846a38efe1a8a384c77d0e1140c63bf8692a05f06e4816c2c107420e320b8c08302e140ae0818138a0531df433f50278f0a1d9a812c6730d71408e35c80b10ce61a62810c33d203f0e7c0644175810605d280ec1fb048d05d60858174a0370b5c80cc0b10d9e1df43485017878a164280ac04b012d404e05b80b9072140461b18648a01f0fac2664f95810605d2375c4950a8d0e2e3108f94871312542b040c9871603241c4467b8cf61baa7f0cfe10dd90826104820b0c3940367f89001a0021e0a805c6210cad3f767ee86eca0130bec803c643200b0c4c801c7710db71e0436d46778ee619dc37e8394a00319f43b786429fff18bc1fc84e49ffb0c0c1934ffb822e0c4a1b0c6370cc20d843254ff98cba19227fbc65d0c8d3fd631086429fe719f437c4ff18c5a195a7f7c1d9072d3fb609384ce9fd719f437c83969fd30e5c19a8fe78df21b8e3c286e29fcb07541cb46dd8dba0e5c33b86fc9fc71e0c7f0c7850db13f7e17c83128d4304cc19a46798cf21a827eec7850edd3f6e25885689fb307942b44fd78cee1b9c19a472d8f0a1cb27eac7750db90b9617a82e5019d3f4e09984e69fa30b1c1444fcf8c223f3632f86469f9718b4199429b84020a6c1444fb187923ec27e4c36506ea0c927e2cfc5199a108465f4fc78cbe19327e2cfbb199e109465e4fc385b21ac47e0c77d0d9d3efe1bb86509f7b02ec06581ea9f7710dc20f8cc2881701a42054fb980c603bc03a42058182031c01842038406081430e4fb780d2123c2054fb58932033a0f8c6610c9907b60f880b703d93ece3be87209f63021c24784628abf157c3284faf8ab619427d6c2390b2d3e9e04383c51f4d1506244806908860f0c206453f8a82032c29f4fab8376157424585429f53018c079844900e93e9e24384629f4b1224223840a9aa7189c27d86429a0334040a58d529f470dfc3284fa186f219427cfc20705113e7632085891f371dc43a2c7810e893e6630d8613037a06fc1a84f97894a12b40674f958c823e4e32a8f918ede3e3e3c287829f1b189427a86429f17189c3214f89898613140184f8785fa0db27c2c207058a09627c1c3f9087d) (q (ReplayFast.packedGroup 6 0x9ac7208d8f02a23a7a720c1fb01c242926b1c39301911af61e184128d0f065c0f440a58eda07ec15880a501ba1af43438d1d051e00cc13f90950d1a431a343c6bd014a1db40589067017203740fd86871c823522343cd6303720374158839f212642f434390b1051e00cc863c75b0a4e022a6b1c1fb218e33c40a98d62a18f037472050bd83f640cc844c247065e0e1a833c6bd014a1db40589089037207ec8338d49212642c668190a7829a358a844c0b103721af4052876d03f6419c67890891a92051419e8d02a1131db40fd80a5016206e483386bd203e3522833c0dd056201f41478033214d1af635e8e550d7a02c40528e731b12424c7bccdb91ceb053473a4f778a3a058a739c1531ce91af605280dd0eda07ec03e80b1037203a473986bd1ec7367c0a98f268407080c11f4f29a0524072739c0e903720e7c0f481972182355e6ab814502a637ca6b0c68300dd355e6b9814d1b591d9e24b83c308191b063599041208e09fa052c76d014a1d9c07280d7187635847d48d571a9207ec158826b217a349413f80410d821abc11285851ac91d9e0fd876718763906147904a8ecf1d9c7204e699e521d62720d0cd21111d9e135905e814b1db41588e4118e2039c0218075082a3d8c05280e51ce63ea42238e691cee39ac1dd85a10ece1ac27b1ce5503f609ac8528e3a9c831db40588e411ec602646248c9f073e33240a390c118b53d8e07280e9016202040218f7704d6411c03a806303721d647b184471e533ca42d08f1c9eef09c47db819b01d2010c8334f639eee16842cf8f63209a3de2720c0e90eda39048588c7b009a4272860c33d019142c60fd90a585620a343be4e419c821db284ed047211142666cf8dd5028e3c9a844c1fb209539060fd8e41209542062448412a0ff065c81a5067854a40f282fc1fb217a412a826c2cf092e033a35ed03b032e0a2c35e839303d1412e158877ca0930de40cf50458e421272742c0e92079390602180e9208d1db63b68e4101623a146428eb1029e364c84981491b91183e33d860e9d0b1db4742503f807607dc815c08b20fe09fa742ce851c813eee03e828d03ee1af2742c0e11d620ac41358e85051a07dc3bed04504fd1db6058877d1a621db47428fbb1b2643047678c849f773eec758502381ee07aa7ddcd310eda3a14849826b1b924214642476d81ae0a3c158803b03ee09fc84a868d0ed93b3637f83968efb3b34058877d1d613bfe0d887408efb0cf404c8dc91b261df40a28c849d9b3b347584ed1859e0e3a766d01f01613b1e19987858dc61b623c0c65d0c991dfe35786c08efb0ac41358e851da20a340fb803f04fe1b0482086af0da2089416c858501ca3b1c7d48ecc81633bfc0588ee68eeb03dc259476d8306022a3b5c1031fa102c675f876d01620cbc0fd82b30ed609fc1478d508edb3bfc3b68ee68133012c04c476d9d7e1db4058877519561a4e3498e5e8eeb07ec159832f01d24074359904104fe0a2c146903f1d351db677f8ebf01620cbc77381fb056640743599041209a09fa3b5c6c106ab1ad4123434d869a18541aa4767a096100235ec2b10d791d9602f90228e1b017c38647638c4e419a126c2bb04991d860d790888cd70184335475f80fe42923adc07921391d6615b90488eaf10e47dd406f80b601ba123c05f048d023e03c808e84ff01f413f416380f6058a200c0610801022e03c808a88b301fc22c43ff80c20ffa202c0610809100e03084028497017c125413580ba04d222bc07f08ad023603c808c812301e4048428180fa0a0222dc07f08b51cbe3ba872e8dcf1dd437347478eea1d1a38fc7810e3d1b263c086c8897f1db425f466f8eda19ba3a9c76d0ead1abe3b686ae8e831df484c46698efa19a238bc77d0eb51c063be87168dff1c0437f46f58e021bd2370c7010dc11cc63a087308e2b1d0438a474f8eca1d4a389c7650e251d263b287488e571e14395473f8f0a1d3a37bc6f70ec51cf637b87588e771bdc39f47298dee1ca2383c6f70e0d1cd639e87608e671d7c39d46758efe19d2336c77f0cd91c0e3bf87028d5b1dfc356460f8ed6183a395c7670c1d14a639a85288ceb1ccc29444bf8e5612fa008c675002119be33780108cdb19b400846698cd2004280ec05f20393f46190805102553ede0dc905e9f4b18d43234f9f810a3f4214dc08505353e160348fa488c7021c231409f8102027a12cc06704b10a2604282889e9302147cf440d80d210320a0c065028101d60318074812f020404b409d8102027209ec065027904ee032813a82df020c0b7416d810605b20b9c08302e5103e034840e882301a42084ddf8c6a3fda362c3c91f6d1afe0338f848133065c04c40b19bbe3afc77f8e2b1dce0acc03d81fb2056397c07080b11aa20a3c0bd827f0d8a1cf4346808b006600ec8648caa816340ac72f80b10d2632aa35ec6bd04fd1a4e0aa8f468163010c0738eff2056397c0708e2b03523b9c0fd807b0566017c0328075016204fe032813e816307147a480b10d261dfc35f827f209b431c78940b1816242c42408f45088e3cea815cee703f638ac03d8eff056640ac6d2904d1aa2035c147803902fe4202826d02b1b4a38ac8268cab2187054c7a3504d81d201ec7738eff00ca010c03a90c3082a0acc02f80a501ca3d147d484471e6e3d2c79d85a12099) (ReplayFast.packedGroup 6 0x31ec0db90ba9b4b0e846d24c7b81ea0adc0f48177032e31ea6d2c3a91e25367e6d28d9f036e40b47898da58eda41ec6ab4d9f9baa05146cf4c7b84ce3b3a3b6d0c31b4902c60018c7b016231c41f08c9f1b8232aa1f0cc711892050c77b8caa8163024400180b11d5209a415b8df504da3c4c1f080810ed9347668e8e3b1cee39ac1488f0887c303c413683e09beb09a415b826d1bea03c40218e9f00e9363e6cf8d8f1ca902c6001826d1c4a000c048826d04d23904001809101e202c413680811c9e0f860228075056e39540d483e09c830adc3b6cd491caa3a4c0bd876c816303c4754826d01623c4c0ce82c10102412472a909903523c140e184711de502c613480f1056e09b478982c1016237d68658f3681633c4c15b81fb00be01f4339828b04fe410472a81a901623b6484881c3038e39046fa4f3b8122000c1348fb91c6a065c3bf80f5074206e425581ee98f7000c07a8091056e417c79d9047205607a40bb819718761db463d8267193d40ae1d08caa9e77000c136826901220adc71a8177032e3cde6a4876d1d2538d67dc826901ea40ac71a877f856e354474d8f4b00760a443bf87590b0a168479b84451e75417e001905f20cf42640db902d1e25417e1368c49195641ec62d81471991411e0dc8caa9d9f35443b68e9a9b93331c1368f249b270f341e5861c990b40ec0cb82a30abe0e9c0f640919d6202446428ecf1b263afc84990851b9140fe1be8324a05703c4022907ea05340a412443ad8752157c0f643a7875a0e9c328468783721a1a7e1c0d51a913ede1d081b907193ed672a80e31e493cae0dc908a9e4f09b46554f1d86060c92786c26d1db93c2e24a84129e0f11dc3a04f0580ca070c0674f038aba07ba1d1c3a30ca13be67f383949def316c83d8c9e9deb15c42c84ef3856e07ec03e805f0d2a1ad48444ed980c601f40408673019e0a2c23890609d5309b47124ea580ca42d2727c26d1e25392e2b6858a9c6b0e840dc81e89c47071c1c342a181d60134150903c9c370dfc155409181223ac270ac2c1038e42b2688c1c71a211dfe0fb827f0efe08926e7c5770bc1366e2ac849c9b2f17bc067409184da000e00180911df1359637b86ba8123000c0488edc9a8b0acc2cf85ea9a230b3c7da46c18ae21782052c5770b7d024636081fb1c2a000c71280031a9202940018091193e32560aa8f268efb125420543e18162018c03e805f1baa070c0818141065e4074812869908e2033c1678f2b08f2120c79284471e3902c60a58f2681230294360804301ce038484e400381620f840018ea91db20244727877d1c6a32523becd451d520adc7118e4f02f603543b6826b1d1d1db6148903e8123024464a876d1b36424c6e7814d1e0d1db60a98f0681233b6415b8d4504d63edc7478177052240fc06c8f051f52134c7dc84471e161d642d08f0280070f8405886c10eda000c0708e1b03f60acc688828f0ef9000e0018091029e05246cb90931b9934f617d836c81230acc0fd80910066392a048c14f19e2424c0a48d02800703840018d3d191e05ec135809100763a22346c46b01190246159826b1d120a4c04540038352038415981fb1de6000c34680911ac91a36779814b1992000c0fd81a901c20acc048cea5051e05ec13f86c3212a40e434681630a3e0242779c1fb0566392c61d82b303f6392c752d0c501c2084c82f4d659876316c01c9093189135666ac85a11ac9392e070817b051e40aa3b6c6c107c21db470d8d1103f6385614780d720951db636083e10162029469e8e4b0eda323c3528dcd2126383e77a8d968edb035c159826b1f6e3a240bb82930076022e045868d0daa0b62360ce150eda3a921f0c0b107c21b0464a8e0f1c6a393a778c48908153bbe1888e378db61bec1ca4e35829e05246cd90931b9d383e81080991b9e05146cd4c65891212ca360c3e101621b046478c651b2e424c6e680990292392a703c5190a8d3196632814f1c9537ce05c80b70719319681081451b991b061f080b11c0e319470380b10d82383c8498db382aa05246f94d7f805e0fca632cc65029e35fc84981491b65383e0a78dad82aa36b2703c3e1016202946328e07073e02646bf90c1028a36ca1f0ce3507c23aa476c804301ce01d42238f0b1e06168478643e19c6a010c0738e0f1d4a0acc1f047039f8609221f0c0751f5209ac20a84471dde3bdc7448ef1008216140fa85a107760924359870307c138be7d484d29c1f38d402180e71de6419c03a826b088e38dc7078e2f051a3c262d087589de71db470a4e35816238d47548f050102018c0738e2300f63b640218f0b214a393c0d480e3208e0adc0fd805f04fe1d648208ef32122071c23b8f08a14b039c0218f0b1db2018c04081b91de63c3682387589de7167c2d08f0d209a3c0a71ace351d4a3bcc072804301ce01d41358ef71d12411c0fa82b305b21b4c35786b50492168477884451dde01042c282249c6b419c70a8e3503f6039413590a51c1d419e03586c09f7700ac11f4e9f888e39a68238e689b1f054479346c1814a1db40588d8f0d82039c6e0d0931b811b06058876d014a363c84986c11b83316c6b1c14b19911b06849804b04d607ec6b182b10d81358e07081fb0562091c1978d631b82052c74f4d639ac63eea720c4771be2052c7ba4d8f9b1e31240a88cc89b1f))) (q (q (ReplayFast.packedGroup 6 0x1e6441647ab86f2020404190a48f33189c0438025002a02141b287f705f21e64095879f02360c4c36c872d1c16218c43084f5026612dc2738d6d1ae614246bc47998fee0be4040808306f240b40f288691aa61dc436d909d06250ea63cc836506f240b41d4839f0f5623bc04080851dae0a4c69c48ef86ca0de481683a9073e1eac0428e87010e02141458015004e23ba3d5c28b010e020400a8085004e350c4778d828f330d941458087002a021401387ab07520e7c3cc8d0d19fa009400a812b0102057c6828ceb051e3662686c39f004a00540958085010638640af8d951a0b382c08d880c99fb343468388ef8d8208fa3ccc087010a1b043cc828b010200540428027047e1ed410e8d831d0d1eae1b283691af6021c04288ef0f361e6431382fd0d821ed410e906f0db21b8c19a81330f5523be012801506ca04ac81580810106345c4778d791afa33f40a18d0491df0d940af8e0b101a057c012801502560a2c0438081010a009c360811b047e23bc10e8d8102f633826bec28f0522061470182671bfd35e6040808319ba0a3c1488d7d04ce35e2844c6270c4621126a1c291051a350a746c7710db641ba686c08101060a441468d0c9b07348c1478e8c9a2f02148448d1702f605fc6c14d17a11202040428ce502f2345a852c1e50341427608b81a29c1318cc3504d7b90e635ec70487bf02be426647b8e0b810e020c8524e0986f2021c041902d03ca244428e90a69af702040418d7b0f7e0de41b28821215a42743f59099010e0214683821d0d822462683c081010a020c6838e09051e382a856c3651042084c35b50a791ee42962608518a13b0de4040808501060a9c84cc3a9034135ee84c909d02ee02040128015010a020c1b2812b1042046c66e8d79052235ea84ec1770102009400a80850106099c1b2812b1042046c66e8d7d051e35ea84cc7eb0102021484987eb06ee020404282670551424e17382a6a113020404280831a1638040c28d7a8eff11ec3bf507b866a41ec320507f8c4e41fa7e1cfc31b0e05fc68c4fd79fae1e22842d07b066941fe19a864320f719ec3bd50678c4e0bf482fc31320ab1e1419a5049910a147c43f50478c4e0bf47f4502d8102020c0d0502b804a02f40a04e6b86ee39aa330c6610c953f0e0bc817b19d50836106820f0c393ed604d837f20693de623d83c1080a3dd6851845a8cd3017c0fa86689ec718a432a4f458372033a79dc0f51e6f06ec0674f2b892e1042793c2bd053208041444f2585820e841c34f0d808e01d23c1c7830edd3c260f18f8a9e0b33d40a68cda9bdf03dc0748cf2867337b46f7859f1b8d0cc6198860906713bde28484569bcf10e42178de69de7021416380ce9dcf19b43404edd8af218e430e4ed9856207dc146827e9d9f06f408581409d5312542084e35891e38d274fc30306fa0c9a749cfd50df939de16083909c2b0ee470a85689ceb15b42c44e738ada4152735c2e7077139a61b481f09cbf08c41924e558cc21942727c10502d9390626084cc9c770b2414d4e3587921032707c613099937d632e86509be3191c30885929bab1b841884dcd83961592464c60b0b0d1ede3db88c891e3130426847b78f6e147c4788dc98982133a6e0c66505e217fa6dcc6630ca136ce33184ab0ad136b617c833490df0dd4328481b86060ca23dbc7b7022e049c40d886f1b1f363c6d2c6f11faa3f026cfc5710bb5363e03d807d06e136260f283b29ac7193c2fe4d578cca0bc41dc4d1d858e0e32681c6650ca1331e09284d0991f15d42b9803085db130428942df85be0bb20eec1dd0acd078e83e839683bb078c0ee80ce8f6f323c3db4c9f81ea07a2647c52711913216093832a98f715c42c9437385f60dca638c2e70761316e3b986429893122c25880ce9877017c3879051204a1a5400582488eff0f04214870988021c24037477d806e037421a806e8edb15dc2ed46a5837a042c0b646938b3a17aa343c105036a062c0b643e187861df2151c16d02e2044c2894091851a07dc82540038006024415143ad8cfe01ba151cedd05460eb46e690931dcd0eb678686a5191d0a8e7868e0f191d02c6027903c8123000c058809101b6037c06982a31caa0eb473a8db92126397a1d6ce731b110a8e1f082a3075a32146a445b1836e0e840f743ad9ec60a8e2d882a3214e340c8498d50854740ec0cb82a3075916c66ab90210ed90f8679283e11be205347ba43e1a0423d12048c687000616c41f08693193e02c40688091000609a40228075088e1dfc7e18d1c8eff02c4068804500ea111c73480908d2709b4638869318b6424c655469384da358a1f0c3e104da363a2d8c6870162000c7da85b104da038c6634687800602443498687205e1dfa349c68720ce000a343c0030d0e41ec79346878d0e000c1d486931e763cac65546878162000c34380e31b911a1e05880910006312434385b11ca91a1e06886870efe0e840dc81e9032e3c9406c8d488eff327c1348e351f72065c3bf468781a209b41d48cc701b230ec3438caa98934264349c6931892051c1368cc8989309b462d469384da31222d8c26d18e102c663d80b11b3e16c463d8693016132562bf90d28b6336948498c951ca916ae2d585b10c3936966d98f789b3f367c0a78e729b3f36b46c44c7b800636947958003012202c46cf8da51e26) (ReplayFast.packedGroup 6 0x31bc87d852b00d205340a48da91cda32442af4c6f98de311e034806318fa43ec02c852b188e32446dc4c99884a10c465a4c918c9e0fdc2b24c4780d2018c62343a58cce19441d28564988f311c626842518a131f664e8ca1084a3292637c06921fd20660348063190e2062625cc4b1eb210f47ad4c4b886610d47b74c3d883a10a42138f608ab701a4031855b0eae30f46378cbc987b10942138cce8ab7156c63e8c6e8ab701a40318fc519a5016602c8c3d084e108c6258daf0ab6324464c8f2d07ee15a266ac1fb0ec932666258daf00b230f42138c91193210a40328e7b029237f264cc55d07ee3cc2649cd0d0b1932462ad8650990f109c63ec42908463df261ec05900d2313c6d78059187a01a4032855d18fa37ac0a48e6c8d630adc3584c7d80b210f46d78c3d0aba01a4738806500d205246f64c3d80d231f22adc069187a31bc2ad8c7d9eda10f47b84c6f80d2313a61ec4230852109c7bf855b1ef90166034806300b23f14661806900c620667e28cd300d2018c7e2841f199d1f5e3c18fea87ef007c009831f033204aa02ccdaf0fae15748728daf18961f5c2ae806900ca018c02c83f7084a31640a58c6e87ef0fdc02c47e58d5a1b421fbc55d00ca018c630814b18ed06ae661841919750166031855b193230f4669855b0ca20c7c00f801300b20dfc095405980ce018c6438069197e16842ae8c7301aa01e40328c5d0356016464985fb0b7a335413387e510320aec2418c7d042a1d9202cc06700c6321c0348cbf01aa01e40328c5d0356031401082b300b20a3c1448c9080b301641fb9018993302d40098fb50ca1325e1c38ca8992701a40318c991926109464b4f818c4e415c7ef47d780c601a46608cd1084a335a1fbc3f70fad3b5618f86509b5f36bc76a84230852440276aced5018e030c46c854518bd3b4e3b886db1fbd36be20a80c7016a01a403184b31da636bc6278cbc9da7105406380b5096601a40318c4f197d36be03480630ead313e627843908763dba627cf69087a3daa625cc4b00c601a46238dab087a36a2625cc4b084e36bc06380c31b92151a625c063189e10546258ed31899312e0318065187e312c620814b1899312e2ae8c4d083e312a76ac5491f0243e427c841500c63b5466651038ade164a880c415018e02d421391009f0343e420a806922063e0421e8ed51ed13e0620a80c7016a01a42598f6a9a073e0468181eea207109c20a8429018e02d487c910189663df22e0c6db062d16f62e086110b7943fe87f843d084e3c8a87fcf1f08523cca87dc4151da943e687d843b087243e40348f6e9aeb05246ba50fd8c42194a87dc4f921f2018c0348cbea1af07d486b50f98846108420f806319a543de1e08456a1eb1b6c18850f38ada161a3c9c7930c8943c610e858ca1d71b747e0466186c61982384c00f000a1c22777c2f91ddd425e84b82d8994743ac65150ef80ce01940318c871b9605247214ed39da6236427c88a29da713bc27988ac9947328c1b48ed3194603140618363071e3d42769ced321de43c462f8065018602d40f781551b7943c61b48ca2a1df328c1b48ed309ba328c1b18069018603141c78f4098bf01a4032806319a2317c26e8cc09da7328c03188d921de33447698881018602d403181d903de31d2769c06500c6317c0a58ed3073e31d2877cca306d2236444090ef018602d403281d903de36f2877c88111b2030c05a81ef03b2053473c50eb818e030c2a24ca3818e030c0328ca321d60534876c5451bb143ae06380c30a8a3cc2651c0c70186018c2a28ca2a1cb4394032806321d332840a58c54a1cf050c62a50e580c631aa6c2cd850292053c6b74d859b0a05146da4f81818602d47b9c1ef06f207aa76ac0c7016a12ca769c06319613b2e7b98ed31d96167476a4f739f023dc42cf8f729f0316842d28f808cc30314061806700ca0d3431b86610719438e7f890e1872a437e37f878ca1bb1b6c18950db915a076443c50d98bae17642dc50d785661d92335c66b04913fa60d78fe8a1ab3f9c1cb50d3877610641ff50cd83ea432e15d82489ac312746b087248087010c0738074a193006c0118029005e431e7c484d0a18b125c206434585960d12861c3c508c514362868f94a18301740d98698a17b014c22883f2a177064472750b58dee17aa858c3f100a21652856c1d9214f078c32250a580ca04ec01280cea13b1dc43a28586a127188c31f50818cce3efa814c44f2102114a808c637202138ee30583149c330f6c2e585868d0f13042ae85150d0e3722701c1b91de537fe310863e9bab15c43608e3b0bb5373e2b7859087df0c1c091832a87cf0f9c1f780309b33013c04f4d95810e02146e74d818c6a19826becdd50e9935ee0408085212535e6814806e9ad33b8c6a7828f1df91fde04380850c2217823f0c9111c16147447b47ad8f961eb43ecce0b1ae51eb670587a98f5a147c3d447cb86f2340a3e3c5e50ca91f0e2f685fe8f271dc436d8fc0875340ac1d487cb19fa1f1c70587dd0f261eac28e87e08f27382c3ee83650f86020c3c987f70236057c6b481330fb135ce2938521117d35b604080850551345e2c48d0d8e921b7a3e5c3a919fa1f2a682c235054d33f61bb8081010a0bac15448ef85f2046c18947f7804a00541b2812a8f33020404181a287530da46bd902b0752)) (q (ReplayFast.packedGroup 6 0x68a8fac629175547ce16a82d30d2d3a160cf8e85034547c611d8596a1a3434418851ef85f2189c19951ed8c462a928f5c4910a8947a631086270c462c0a8f3c12109a1479611c832aa3c7049c26951e1a3c22a4c2968a88a3c314c42978a7ea3bf13ec27a8a80a36746cc291851d14e5477605980bd03de40b27a7c4f509fa2e9a730ce611e9e15647324e618aa6154473051db9cc63d342aa8f50a3b3148c5b74abb8c86189c3128abaa3af067c0d180e903dd4756291851d15a9474e312862715c547462918bf2a39f188480351cd84ba19228e5c52317953fee25a860d1ff543868708654a39312d426651c78b7e16ec24b840a9ff73fec26850598426416289fcaed0a3e2b5a88dd11b0d953e763108f9ca1eb44fc18b4f9d9fd635f67ce87710c1643d2304c6091af947163bd8f8aa38717942ff51c18a4614745ec51bf8236074488e51bda37a147c28e8be4a37b30542918bdca377098c2de51b98c7215ec30e51b78a6614bc60051b5a36a305429089b0a36b147429289a8a36729d428f8a8a927346cc49c8521151546ce28e8525126d46ae8d5851d2363148c5ef51af85f2401a8d6c52315bd46ae5f3851f182d46a68d48b690a3e2dfa8d4c51d0a462d9a8d3cbe10a3e30428d2cf8909993d5e21b8431084a3d5a8d1c3c52343014c1f9519f898213341e283f300a6133a2bac5750456164a3abc64304261d5a4dbc9b70a4e2faa8ced19b132a148c4d8519b8a4e14945f25199a32a3f7a88cd1190aaf155c2a59197872e437c7f851199f163c243b7854f2231463e8c785230a4a26428cac1171b91464e8c88b690a4e25c28c8c5230a4a25aa8c7cbe10a4e26b28c6d18d17ce149c4d9518d8a4614944cb518b9852148c5f65185a30a462653a91878a4e24e28c2c5230a4a24d28c1ca770a4e24ea8c0c4c122ff01548bec05109a119de33b8640a2f717941688602a2f314c432945a787f2172427885a70c851cfe39f876e8b4f1ddc3a785a6a2ef0874835c56d0c4641aa8bac2f90c621caa8b9c2f1076145c66868316a11f423c302515b8c72456a8b7c21d229345247c5507385f241cc321516d8cba4042855c2f3215545ae10e856d05f235f42c551518c46454204fc04d013d45a610e916785f20c428b2c65d0bf9458e1099102a2c3072c88b5035809a40d28abc2f922ad457e2429018a2bb0b4415250938b8a424a8adc2550b7d456615282a90c0a08cc07690349f37161c7cd8dfea007400c31f515784260c428aac279217e0ab28a9c4870926180a8a8c5c50c81453e2559128a29b0ba4302514b9d9a1e32456c0591159452617c9072a28f3f0418982f9156144561bb9114a28b057c4c151438eae190a8a0c0871f12133426783c5024200c289fd0030c8944f60e98972a27713ec27e8bbaa16f021c26684cf078a42da62dc62118b544e61af834c9cab0ddc72a5137820a04aa89ac059117144ce02c88b4a263016443c512f837e0e32896cd3d210e195a895c65f0ca142368468642a253198c2b0512785d20ab2892c62d0ca93f867f08d3ca2473fac7ee8d3ca02f3f048018fea87a30f4480b5121841e08042c95111a2221e2288fcfe30ca9447636e8fde853309dc14c82748b7318d42dc511b9faa0c5a3abc5c10ee114362868756a2333e3c7f851178cc6159a1b9c3731fc241ba3c1c7830c85445617382ac9da73b4c7c5511383aa3c22888c7731fd5443e0da80cea21b01643fe510b846a164a884c0590f4542b6834900da10e19526b0c0df1ac1360e27d90ac9a8718b48064cb58b8a32d2625cd431b051a4e24186928b6303d42d843ab80760eaa61ecc3d18951a3606c868c997b198c854446588e611922a1c1c10a8500e601c8cbca20f19947354fb5836e04ea1a2c1c306893d260768fb48eb7034c3ad41138382044a162c2c51e91441687f886aa203169433550ff80f601f41b950fb8592033a87cc21d052d43961b887f4a197204c29188029f8b1d1c2c44c878c26191a627c6190b7d1c26076809c8cd71c24335462f8c5e18943158c348a1b14347e247578a1a333c3ab8cd28a1b321c62741138226143284ec4c10a2940060e08e4e9edb15ec0184ded87863bc26d7c6650c0511961de846508ad36a608985111f29150e248850f0a850d2e085906286870dfc6dc4209810e01941a58343041218741e880309a070f142664cd183fe0962664c1eb210207a265ac6230ada42743204c598b4a432a02cc06500b2316465a8427085237f265ac06500c631742128c608d5f1a2c357822498cf40043294c478bda16f21d2c50f02dd01661d2814500b10e961d2814700b10e9602c8117074a134a40cc11709a50e9662c8059022e32d4031814318e6206403180c3016a36a46648d030aba157c66883a509c607a40c78c4718cd340e06180b51a0532d602c8063196a05140a38ca0996b3164032806318aa109c6eb4c5980b231640a28cb49b5337247d34cb580d2019465a419b8336194262cc06900c6016462c8cbe997b061406a808c98b3018c0348065028e3162648c3d511e131f630984ce98df185c26843ab8526023a1d1c3ab0745311e28b850911a9156e312864280b3156c0328c4718fa10a42138dfd00b2311c63790fb18fa10a4213852b1b6232442af81491cf531f6623806900ca31f465acdeb087a37b263ec059188e) (ReplayFast.packedGroup 6 0x1924486806900ce16f42f284f5073d1d5e0a183968cd315c496d41f983f219a40fc8649121a18940338063115a0d7c1ad8887102213d47c6877b0dfe0e541cb82d102861d5c1394901828a050c63b48ad9ba6019c0318275042607e4324890d115a24042b685c50b121d0c3a489131f1e1ddc80584db212522b696d88ac9ba7019c03286190c220d4a6e5c06700c6371e1788276907b0bec39547af8db60bec7fd872a8cd304cc41e43ad806a19a41d6439f8c9224347c9891283f31924486806900ca07e427a8dea83f3372c324890d00ca018c27a839f1b7631340fc8365110e074409387ae83f301940318649121a13d462e8dc71b960e7c6dd80db251201643128811200e450c0fc803500de19fc489903318b23e4a1cfc065018602d40f7839f1bc1372e03280c70186375c26c90ec9b8f01940338649121a13d46e546619dce01ba324c06900ce0194651864911b219846e384d91b95198665188d90c9201a403384e309b63b22324c6490cc220f2324c64902662362324d0dd10220d9c033806304ee01a40328ddb1ba61684483863525b217e432450dd8cc220f49708369016a030c0f7883d05f20314032806312260e3c3168dad18ae36dc372814f21b94b86033806304ea084c489927d8c5a49f296fc2fd06654b7633282eb0bfd4b6e1f58590a5b301a403385bca5af0fac72052d587d6373a919c37524650eae06b83aa9f6b040c7da4fe983523fa2969c04500e9397e1bd8e5ea5a316442ba83e6a59f0dec328506581ee4192966c1e30c814b2e08d9006a5930b0c79d52c79b4232840a28dd68b87177416285c290ab21541be82390b26186464252c58106021c28c4cbf987a32e465f8cd2a587193c30252c186a209741ab433f867e187295fc2fb0db94af612f835290ab442c42a52bb8c7209548e352b98ae60fa42c8528d8c3218441a85135849e08426bac51f11ed229e27a84fd114d21562b885910b260fa41f88213045635d426092b9221a016489a928d10a94ae67059264a47f188491f45b38b66187295bc37903ca069295ac52b0ac94ace0e3838ca3db18e42df4e8f898213147ca4c15836a3e525fcd1b717f230522cac5710b2918be31791ec823f0df40d281a1023e3a3a76ec3031db9447e88f906ea56317c415e8602a1cf361463590e718854abe1fc8c0ea55b0a341ca52aba5562cec28f8b28a55714742918b26a553276c29189dea54f17b42ee52a5851a34f2946d2530d6e41bc13d815b0db2177428a8f8f0bca14ac32c528b8a462cba6bad281251a4a2c1008d7493db279c29189ec9d1f020c0184e89858a4a72692cd251d1e0a3c7444ed798963b5c69c82931d0d362e0438d8aa547193c2ff52a18916151294fc37d023e05a40d1529d8d8a16f2925c16924950af615e82c30bb94a6e79385dca5330af4144529783b239e28fec0b723f94a560de813aa52701542c8468d807a1a32948c1c307214a3e0df8f949b170f140184d75819a0a22626d2891b1635d4626528d8ae217742f085ef25170f44231528998e631740a78dba98e7050c0a28c72a50f0d4c1a781c302751b7636e8310a44b02dc91252858dde1da4283836ea47f18bc91f51eba3d614620b2c165033e06dc08a52838c5a36b2940c5711b3e17841009274a4ff04ec1a64cbf883632fa93ed1670f0a36b2938c1670a29497e30292710bfd421631090851fe9369e92f8da6a4f718e4937861ca4f349d46cf4f4f89f63d3a93bc353021e187293ac5e10be20a22939c305060e00c2937c30924dd493603380c5249949c624684b2a4df0c2c018526d891612ca7c9c6211f25319e3108c66a4d73c542ac8e5297f314c45fc52698cae421c1b843ef87de0cac1828030a4cf244c47c852d11c93ffe25b85331ffd49967c480310242133a931c6591ec6307c2978c2aa4c3186c1a7500da01a0dc292fcde1028a32ba92ec63b0c39496e3738788a4b3041c084861ca4af02ec06581eea4ab06ec2a252539fc241ba928c2fb05f22aba885c5712215493e7468feaa49b0194061838d0699492e2648514a3db188c60651118c823fac8f650fda22243f2924c49508a1491e30d84cc9927324c188524596b204cc55b524381da02c2920c65f202148fe3148c0aa47b02e405b838ea4770f0c207523984ee3c3413852378a3e22a290fc62b243d48d625584509fa714cc7e9523386ca355a918c1331bad48be2958ff09f3b08747ce4fd3896e3f4a916c3d5196948ae86f8654a453452c89252278c6a3f32912c0bb0a8d458629591608cfb14ac33e522389ea2ff2910c52314ed3db62918bea8c1318242c445798af23db290fcf8f0a66195a83cc51f17cd139e31581331fe241e427347838c421e0a8b9c66522e5316e8388c5b0f1148263a38fd5062e0c4408b860b24121342868c2f921a1487611482370061486e31c82550af210242df521981ca485e15a9018a42b0bcc2578600852b09ec14a52138c5a18cc60152118d2e1ccc29c520f826613cc1fc8deaa41b056c0cf520b80a23eea6c0c3691b0148261ea858aa17314bc85c52079fe23f8c8b350d1843a4342749c2f91d25446e10e911b052d3a4e7f78e9306251a7e36d869e880f101c1e952059a1a162a901c4c1233e1462900cd93082547fe05d85449f273e4c32151fd819612ca8fdc10f027947e674291f7809e)))) (q (q (q (ReplayFast.packedGroup 6 0x24e04982aca52b0f543d74353869e0d4c0e192770275499e26084cf24c314648008512a46708742f94d7f803235fa90fc0ef03d5486e24c92c8a3b7014c26651d78aee4a9a8e7c1050212145278ec35b1e3946662f6876ca2033c442d08eaaa1eb1334876c61324c143a62419100a1bb034c03750d389121042866cff31f0d426e1ed858689d30cd430684e8a12f24643f5821d10411abe01d82930d5e0eaa849d0e902aa05246eb508d805604aa495c51f1255422e07f8162a0e7040c09d505f86f206827fdc20d05113fbe24890c2987f052c61f4fd7899e131409d42d7851e0ac416b43c7878e0fca7e4c20d1f3d3c862d0866a9bdb110c6f64ec9802e3b220b6c1c102d93b9e0e2813e9a1701f403d8d0a9d9300b41f94e799296147c4a44e6f828633a216dc2b105b539861bf912a9cb326bc0ec89749c8b26244c0852f12fd37ee32f85689bb339848ed4dbba3ae06dc0cf4d9b82164a526bec13f027a02dc00b80749877123c1e48412941b167c86686bb0e7a1732006cc3b0802003400787649417107c6cd4a0580ba017c19b49b18b8a16a23eac1030279182608b90168be717cc30386088be735f4320435d9b7626c45078a050c4a0d744e185f313ee172c2e48a0b141a15bc881821320e6273c95c92ba8be726c45078a050be6279c7c6877b0dfe1f545048dd905a20e640e58db29bb31f5450484ab1362283c6dd86010bca3e4c50847d58be626c45078a0513ce3e343bd86ff1fdd1f4e06e909700dd17ce1ae89c31362283c2f98dbb140a1f5450585970426156c3b886db0fa51f56178835d138626c45078a050b8a28347c687710db637644e7835f04aa1f541384dd9940a04cc1ae89c305f226c45078dbb20fd374e3bd855a9b7b0b34668492385f2206418947d584261f4e83789da8be726c450787d3141a17142f947d39b7626c4507835d13861f4c4e78a111fea1dc436d87d52332281a3eac9b1141e36ec7fa876f0e5a28143128fd28fa71f4c5038a111b7628144d88a0f243e1dbc2ad47d387ca0fb43ea87d324de18e426089229b7728144d884f5141d317e02a823e936328141ae89c31362282432f86470c26187c31b84cf139e045c17c813320bd26c61ae89c3142245b44e7891385f2241e09987ba8be70fac505435d86ba283c32e835d141e0d9c326435d920e0d744e789131416172c4fb85f313ce28442f689b098b713b462d49b1a23228244b8c4ab0cc617f2486c4fb1e1117ce3e987d506ea0bc4919836522e606e448685f30721243690a8601094e033c16585bd088e09da1aec90d141e18dc1ae490d921a241e4838a0c921b0d6c18187d30faa18e412a834f06a6070c4898a0b0b9627dc90d890d243a043c491c5770c3924367e4890c922708e4881435d86ba3fe2486d08b04e1241e2e285c9141627dc11c88f987d6165a47ac1271d3d1cde0938dc88d4714e40b186a30e6d239612a839091c315dc2dd48dd84f634f246cc5ef0bb923561c283ae910f0dd444348bb92e239a445d48d388c2144a463c27b06d922ee4b882f10cca26c431088bb0ede3e3c3e385fe9177225c4d78e6913623fac8a885c9135a26044c7851f25ae268a44bc66505e21f0a449c3591ff9221e1ac8f1c910301546c5485d8c5a3f5c7f8484b81ca127a008c711002120d602d909a90471204869481d88f60f041ff43e188860f82107c289041e176a408c5710bb9201e312900887bf1c141ef47bb8c563f5c8384653900e1eec40e865310221e0a40ec80703f2194c2768dc911a5201e3dd8653100e238465188119b92221a403c1f90a62328c6e4851d11e91eee32981f91b92231a329c1f9103a07e432988d30ca6221c65187bb11ea14740fc47bb83f213b43c14653818e030c2a28653100e317c65184c10a2a07e4032882310961eec41a818b102237ea425c52503f1208e62f84ed098214540328dfb003e004c095818b1023052473c48079946045c40388e110ba220417d91ce8ca707e429888ba875b07e432983ad109618f465186371046221c4088dc9022e13bc7498806909707e41d684fb1095220627d81f890f73f8c7e0484b875a238441ac4ef03f10eb632983ad106a031c061854503f2208c05a81ef252d20d632983ad018a030c0348067106a238431b8635071e237479f8ec10b423d4a41ac3ad03f220d432983ad104618dc0fc85311096030c05a806503de07640998dba904707e4449887b19450eb63298823075a07e443dc8810a62225a411c1f9075a153c30f81e30c851e3e291887a875b1e0c4728653016a030c0f781f90c3e031c034806700ca018c46a8639123e225c2a288230f1e076402c8dbd1c8a39bc63a908d025a16841fd814501ba0eb487a48d58ca602d406181ef0c7a07e4063836b112e15140ec8e58918f147447c465383f2194c27d81f9103a231c3c1865291a7147446a48cd85f60dba463c1f9118e22ee29188ba918f07e4298881d8a46234a329c1f90ca620744038ca30a62208a456c15b20d1221e0fc92670a6214bc46a46539cd2194a423c8a30a6222e2329c88706be211c17c88e1108e04cc0fc861f00d2019c49188350c7616f42f28fd70ca5221e47081f9018e030c03480650a8a20d47908dd909ba3cc241ac9230a622382408c8350a62212a324c1f90a4623321cfc523118d07e646c81f9120e) (ReplayFast.packedGroup 6 0x22aa202c51f113d000e06a80030b92172c20281171c16229c282851f10c6201c46b450590b6201c45e4405810200a4041819d0fb21ee43da856f220613f4109914925761e6a1ccce0b04f9035670580d504fb09f4460851d117d09f628f852311d9035670581cb00061eb406a82d120920e6437e877304f90a9e406851f100907de04080851c35030600a80270181035605e80b30f5a07a436081f7002a009c06a823f06fe35b206ac7ad0d8207dc70581cb080a045c0428081054e021c46585050a3e2314402821d01a91416442880d21d6218a202c6c10052005465e83f309a50e1e30d84ce84fb09f428f8f8d117909f67c688d683ef02f405987ad03d205061be81270f3102fe333886e800702fc00187e081830ba411f4003800603040148ddf0825034e32791dc817f000c0608029017e489c20940bf91a2382c6ba403b85d217fa001c03b22da1f8401d916d0d82365448e800300d624642e387fa807700ec3d680bf01a6225205fcd95017e009c12c803b2056000c05e808307260e1c0a080d3109218c43c2827d080a07dc4798924880b00ec001806b017a02cc040808304720c8448c85c7116e48d40f7819d1f861efa13ec0bf017a0e4c1c380870a0a3c4a0a0c03b1b2a2474069c367192d00ee001840501a6050401d889506be01ac00a802705e21fcc13c40d38006101401d8cfd112900ee0a08003080a20840358081010a034c1748d6d00760a9c1bf89190f7e09f448e85c7116e48d48cd427d8f7e0e4c05f80bd0c7209544488277071a4b043b5890881a702148eb8003080a24743608003080a1fac4108087002a02140138919212e08fc2e3856d124a177c2f288730c520e4c02d80bf017a021c0408077010a020c17d838d1ec63a1c6918e991c1a3a6c3c3827d01a600cc1e0876902021982282c5052131174601985d121ba1cf434247fba46a22da0a0c003080a01ac3fd87ad002a009409580bd028202cc1b581e921cd1fee0018405017a00940a080bf0f5a0dac3fd83871ca605246e847fb86d622544108849017a00940a088e30ff606646e881451b391fee3cc8873022e1fec49247f38d8208fa3c2ce290b42384a202c7ad017e02f4040808312222484816819d0c9e045c80883871c1610143c287f3109e209c474887705fa3f04319813320a91fce3f980bd004a05044168861108a218a3f9c0bd004a050440587f3107220dc87585330292378a405c7fb101a211440547fb8c5a3f0487586d902921b8c6d647858ff620c4429889b05f63f043c2862d066a04cc44149218f5a02f405981ef0cbe1fdc32349118f5a02f405981e9004a02f4488892122da0502490c06b02a64a22488c015004a04ac05f80bd124245b40a0838f1221248605e802506c20da40a08d849223361c0a48d70921302f4059817703a2046c0f48d8691e7167c2d081fd029237720fbc05b010e020403b808501063a8c7098d2d1d7e371475e8e8303ee034c01980ff08520f0433048e58b423312001c6c10005238e05f80bd071d232e1ae851f0fb9211609985331bc500ee04080851a09000e05f80270076000c4228d95123a096447288e301020214880826b119523964228d95123a02fc0138259017a0bc413683872201238e05f80bd0721232e1538ed70fd5224630a8c4e908b1fdc7fb470b8e7a1aea1a7cce10b0a33b2001d16d007624644928087010a475c2ef85e1123a179430b86190b8e18a445b834f0e162254001891103b207f2001c087010202140418cbd09562344134826305d209b400190971a42119c74a470b85e219948278604869f0d3c44a86ad8cca21ba1a7c35b017e02f40438393071a0d3c131825f197a206c81f926123690d3e05e802524fd088e05f80bd0719035668385051a4900ee06a803b044645b448e422381aa088c2e3916d116e48d43f04223a2da246206ac03b11c6088c2d080d50b42021c04285e30c2e4b14465851f11e5035649088450c5a02fc0138259017a021c0408077010a020c2f2800308f60e443d6889103fa30e46318c8d0352035415b8cd4844702fc0138259017a0e4464040a5810e02142f0403b817e02f401d80a50c720e42052c0a5007602fc05e88e48077238c01d822320560d3a202c0c1017a151a1a7c599010e020c6558c63080a315c1a78cb0880b18d47e680c1017a15121a7c4e30a123de2111c63506c60d3a01dc0c1017e02f4059803b0c7209548f68619214a0d5a01dcc9b0b32238c1d4836b010e32ac1e0847b010a32340408c3910920c3c8158c5702661014385870f0d5a40943588c8104ba098463c8c4b007607dc11145bf86ee31c21a7c2550b7e18641a743a986be0ea2471cd951212238c64b80bf017a009c1b4836304b2320c2cf8ca91da23312471c9190b8e22dc91a8925018202f44888545198214c44714c978fee3fe2484c0c1017a24744908c971f8e24242a288df0a62330264bc0bf017a0da41b18c96a5df0954174827300860ab432787c282db14640b68512a5db148c293895e8d83021404386c0a4570dec11882a483fb48ac1cb41f583ea07f418852eb8c4e415c8b352e98c160c42973c1e50ac9409e8138586a5cb22ec4d952e383ea0acc12451758ada45d2970c4671ac14b3631392cca5b3486c2fe52d7895e1812964c5770bb94a9e1b29172a52f3e1c1ca827b22b9)) (q (ReplayFast.packedGroup 6 0xb0e1618cf70902201c67742c3906e201c677847519e612c42a242c1803e009441b80d101be033c2468cf2855f167c67c4135890611fc6778c3b19e102be1a0810f021a00ac12c80af19de16bc2db861c815f043c086802b04b216b467d85990216337405583f5015e0b0c61b82af026a06c467b8491091633c467985b510090abe24180df19e6121c2458cf119ee33e41e0850908523dd420041358b5a0b0c61b8cfb0906166403d8134815f043c086802b04b216b467d801f004a20dc06780af186e0d3c0798cf2815f009400f8837019e0344087810d005609642d68cfb090616640858cdd00f602ac05781358fee19c2057c025003e20dc06781b1035233dc66f8def1e762012055c02b055e226c1608cfb067609640558cdb021a043c2d640ab804a0abc00f8837058233ec015889b067609642fa80cf19f216642d98cef015e02ac07d869d026a1dfc61b8429026605242018ce919be1c4412e8685105a33823bfc22504ca39bc66f41358ffa04d234ec025055e007c41b82c119f600ac44d833b04b217d40678cf90b3216cc67780af0d3a1c443bf84210ffa100a3bfccf31bde03cc66f8149186d0cee19d889a8b6b33bc12c825b0b3246ec6708c370efe33e22d9c89b0b660b0467d45b3805a16d2160c89b056a0b022d6c5ad0b65226e67182b719ca0acc6738ceb057633ec157883707223edc1c6830b19be0e742ea9277069239bc66d489199ea3c140aa8ce92042337a427c1ad109d22162f283f50b7921e61e190c88def089437b8cde906f20dc66f8ceb0386336c37bc14b19e9037e06f80e30ded21de00d807480030aec000486f8aee175c2dd48399e0a30da413c0e101ba1bde66f8225186d1aee21e8cf486770cec67542c199ce0984674424980d2000c0678ef3055e0b2c1608ce519c6339c0fd886f04921aec37b8d448b6b16d4403c49708251f9607a8ea48d2711cc1de8458869f098c4138ce6844b0894161c26519d1089667a8cf910f20894679800300c60b0c1a5c2cf19d50b0e41b9064844b221443c8cf9000603bc031869319de125c43b8ce5107221e46718cf90586339c072834b03f60adc6768ce1069e010414688070fca089243cc879110b33d40248cf901de01d47d4844519e61a4c677487999f2338c67d8ced19ea10c41a58ce1069e283243bc49701de018c7018cea90df000c2d0859f19de413467d4861a16a1a6a429c2c119d5213e23b8fb290930d2c670484787923e12422c1c5027520b60778def186e202c01ac0350e1d1dfe01a877e8ffb137467a470f81be01ba349c00301de018c41683c119e21a4c38784930ffa168467182cd1073033c41bc1b919d51ff6077880b00c611d420184d90ffa33da416c82d0d2733ec3498838905b03bc40584750e1e10041ff85a109ba13646718cdb19ee0b340db849921491c3e00180ef1016018c23a870f20a240943928845106e339c4168830908b4144392880b08ea126467b8551106220e6673883784da33a2418c0e5094120b62a88cf70376033c15782c9059a339467181fb0b420922413c69319f1202e20f8cf4900f0a3416c4341868233a219dc33b19d11d9603e8cd48a17003c62c42ab8566017c3b2901903e607ec1458f9f19c900062cf800105550d2e1358ce8834f33cc3498cef1f6233ac679869319de0f2403481a700060d2c66e81af0362336c67b850b187604ec09f80170aee49ea1a5c50f19ee06cc66d834b19d11ff66888cea800300040058d788e2f35941244693856a039421084750d261c5c39087fc900b339c15a80e5084643a4671880504ba33a2402cce7084611d40728ce1006a01bc34287290ffb212c29184a08ff733d42128cf88fef109c67a47f38fe6337c80f8cea8fe706a47678cdc8fd7369446647e185e6181407982788fb316d424b841318760f342f047d18a422f623dfc6550c42498a3cdc2e924551cfe8a8873f0f351ee681e819c8f6b395c635814d1b691ea68498e528f473e2c580479b8ada26c23ccc14d02a605546b5478588261af41e5c3cb09991dae07080908d2311d42ac841f09410aae15d869081830304155473d8bda2382202ca3b13a6087457b429b81e64b4a011c65d0c8e194420285050fee008c32e8611057a312429e86350c6e184c2668fa70bb617842fd86bf099a3ea414d8272857b0af4330c5f10bfd141624591fd0a891016011865d0c0a17f484785ef0c8e193430987f71e7637ec29f8545038214648cf826718f50e8e5e0852317450a9e5338fc1163509f631591f4831f2b142938946823f46445ae40c7885a3da2011c059117219740118605031e0b44323864d0c6e0e8c41990e310f1008e06380c304fa151c720865d023e09f432386370c9a016441988b90c263ebc0c7802300260fcc2678c7b063e084c90387fc84fb016408f88a3117218ac44e818f018a030c034806700ca018c00980211bea3d2413e88790a4e44241bf8289071a475c4598cb11d8623cc7aa427d818a030c1b0908106f20e443e887a3011235520c7c11f1f9a14ac0c780591172228c29988a8831f184c08f865d1bea145402c889d0aca063c2939108823f328c0fc8059108d035612a827680070354001801c804f3e2c7ee8f86803b00740408029002a009c7058d73054e047c3d4400381aa000c7058db304f9000e00184051c16) (ReplayFast.packedGroup 6 0x162a386c21d0def1d1436d92e90b111aee2b586070f8e177234fcff50f061dec2a78ecc8d3b13ec7fa467f9d1a3fd22fccc950bc10f9e2fc865086171864185830907ce1642338c65d007519ae17d8c928beb03a404e45b796360764583447d890e118a0d0c47d1ded067e0d0804b033d16d6028804d034505be082816e82af046c0ab869f1fbd16ce6c9840e8b6345b457e45afa4e618722d6cbf9185d16ae29e92708b171d1436d8e3b0b11146e11991268a17074496644a5a332475c7d890d8891f4b442ba8c8f07ce47c2241d1671fc64492240c66505d6181223fc5f11b2d0fbe1bd83ee88ab0dd444380511125100e0e890a6880318843128bfa87c30dec1188f1c878f268c2938bd686a300b400d812a869f021c2488f3681b7036c6a38d27051a35021a5c1b5243d0d2619d84ce86834b1c1a08d6f02a631521a0c14d028e310a19ecfbd0a890cee309861b06a10b2e33383791b110b1e03c82b1051e4062161cd9f078e176a160c2b70ec9073e84987b4834f0be4965406b839e069c0bb81f90c3e184430a861300d6236c59982fd058231f408b8127024a2a048338761099a0f9493282c31f82094410986d90422417446e42c3a0de1adc36c80ff1f1e402c32a84850a061a8a160c2c11e9e3fd43b886db20de3fb454042c184260aac54084cf1e9e045c80442ab86fa3212035c1cf034e18e430982ab026613d47c687710e8a13341ea82af16860b040358b1b099e172c3ea8dfc8583162c305908480d7084c30984cd07ca0fb426782ab0c6a18e40e7813309ea0abc5a18f8d0ef219e443481f9022e049c09087d502b2291c0188dd700d645bc128836b04e60b9c4ef42af87d62152155c1cf0492069a149c0e120310a0619a84db1fe1092e7c3906904fe0edc0b1424985fa089609984f52109073e31c8613039e2bdc8078854839f18e457186130b023e343b886db044a073c26742258c72069c5718f8d0ef61bfc27a883b107e0a2c7d18665157e0e5c1ca8f930f0603840e682b50a6a40620e7c117024e28ec2028316834f073c54d837d034e185409391e4839f18e457e82f90c3e300c27a81a70c861dc436d91630621069e6148c031f1a1dc43a286130c2a18e457e91ab034e2a6c1be81270656084c26883d5230207e42c685cb0bda475c8cc8bc1242a08046c5823101624a7a0d3c4cf05f2300c27a811706261b846e940ed8b96163204bc0ed012d058611a9102826b0b3c7a2410f80c64992055c0e10155037e1bc83b481b7036c76d82911d21036e149828f1d1502be0718f06801b0dd4449400180020032056c3c3081500de01b842f0e1d02ae15a869480030004675906319d1028e248850f08c50006000800d99b61bdc41c4001801a00041a58cfa80030034000885319cd0006006800119c60b2c6754001904e028c0858cdd00f602ac67b8485000230dc157882721ae2122000c0a300021aec67c4001800233e2055c0ab106e02b423c848308fe04d46798cef19e216641f0884719da30dc67c877d0cfe40cc125832f027d02b602f8827014600340858cdd00f602ac34c902519d6033405c82c719ca07ec62c80af19dd028e00680cd0172042c66e80ab003e009405180ad036206a467b8cdf19d6344411282cb19f630dc67180af19de1fdc87440af906e092467c400d803e009441b80db019e037c67d810f19e2003466f80f70fca339c05781a719f102be012801f106e036c067800d19be37bc06f8cfb0fca339c23c80d119d602bc671810b19ba01ec0e782aa801b003467780df19f6009400f883701b6033c016816108f233cc2578ef0839f037c67d80af055e338a0b0c10b19ba06a40578ce301be33ec15780af19c6042c66e807b0156009400f883701b6033c06882c119d5003606f8cfb004a007c41b80db019e03440578ce30216337405585a50906058466f81a90019058606882251bde202c8748c36821f058467780df19f611fc22a8025003e20dc06d80cf01a233ac0578ce30216337408780ab005a104c2cc833b1c0e33da0b0c0df19f602bc67185a50679037e012801f106e036c06780d119d602bc671805f0216337403d810f021a02ac016834119e20d2406f82c30c3a17541c88ce5065e07ec80e86b30d6a410438c8695050205840e740df906e037c6754349906e04340878ceb068233c42cc85ab067a33ba1a0c5d301be187219ec025003e20dc06d80cf01a202bc671810b19ba02ac23d800d0352337c1128def101619ac61b400d8ff6003219dc07b03620b0684f870c839f15dc22d8807078233ba06fc3490721036e19d8ceb015e338c0858cdd021e037c1608cf319f61224245848719de33dc28d8cf10b4a14240e78c3701ba036c6738cdf19ea109c4428bb5094a16c20e7ccdd01be33cc2438cf1091633dc284848919f608940ce85bd044a337c67180df19e6122467785a5039e269a19dcceb067633a419e87f2867711c40578ce300be042c66e807b01561a6434a869b204a414438e833b19f60d04247848719de33cc2d2850b08e2202c20043418216337403d80ab08e202bc671805f0d361c7419d8ceb19e233ec238807b0156017c34d871d0d321cd46cf83410a1233dc24a8cef0b4a17aa1a0c471005a005c22d83c1077a33bc67683f3088a224461b433b88e2125c24c849319de33dc67885090ebd))) (q (q (ReplayFast.packedGroup 6 0x33a6009926499bf004c9394c95802649ba624c0132439305600990b69733004c8a0491f8026380a469c0131de50b7e00982de916b004c62448b380263442172c01305c9033e00980ce915f004c7cb4031802600c2454c0131f11145e1be865085470a8c28b48a3a2da273244ed16d1551170e2bb85c29067149c2908b988fdf0fc485884d08f1f004c26388d3006119262918b9e875b004c64a40c399d2337a034c37f13b1019e60a81a4804306d40c581e88027004c01083691b96004a031c6671fb1008600982f1004101661dd83dc804301641d6806900c6113c033827300420fac3248c5e80b30eb4009806700c609cc13b821306be0164899910d1066030c8a446b98db623ba329c6650c09192600990810ca50fde08b84b5099d0eb6009806700c60d9413b40c389fa030a1c3c387064d0e7e33383790d710cae032832a816b049c05a438f824e0e1c1554341829234820fccc7d1f99031627f8462816b0aac032c61b09a1007e11c8c7a8027004c1a0801f00ca1fbc48f4065802601640328d73226622cc05a80c389ea228a05ac06700d216f42f28f9280cb07e400987ef073d007e02c8ddf116635cc00f4013818a030c009865d0c8e18dc1c7834100b201a40338065003e35cc41988a3026637146ee85a11bc9004e0098059116a35cc324401f9fee0d9c1d640139ad61e3c06180b500d2004c6b981f903de13ec0ec8d7521dd004e1a08059115e22746bc8db9114613d428f88a91b920fdc1a0806500c6007c0098c4d063e21540954d7980b2030c05a806900ce07e486d81ef09f6390c6bace6d0b4239ea6b9c06900c648d26b7d2ad1f0d35ae8a887710e8a15b42e280591ae6161c1ea8d6f1ad535ce9168059113a35be0348063089d35ae72092369a4b0dfc1524c9b8db6311e83a8fde905334946f147ef80d2019c623434180ca018c0e780c501860d04197838f1e2e03140618341065e0e3c0318d6f029a326a1a0c06500c60d0408b81cb0f1e35ac92687ef21d620a26b8c663259d35be0328dd09ad7030c05a806500c635ac0f48127068135ae0328063039d3596093837d09a2186c1934c4b9a4a37823c7c78f226212ac625478f8f1e07e2625c0631895355602991f68593176c2f082c91ff5351e29389609a77148c58b4d2d85fa0bec51d4cf38106443a20dd1e119e62a2a063c41b018d105e7b08f6f082e3df2693c96902be2d6a691c0831f32348c0b748db8c4a236a692cd2509c6136c79f4d259e8213747a84d238c3a131e26484c700610f3e1e78edc894311e42504d219cfe39c42d28e469a1715a40dd85609a0f12ac2254d058a46149c9724cfb89ea1e4a67cc1fb056e09fa67bc57f050a177267ac07b1dfd33ce54d8533150133c6297852d175d33be746863e99db3e2c7c8912499d72e742938982867f49bc19f469580fa0ac434a4ce99e9e13bc5df4ce780fa01e469d4ce5918a428c40e4ce386b63a7a670c61b0986131490e82aa99bf3d3c5d684f9180133760899001099d336e26c84db1bb93356109906e99630dfc4ca851f06fe26a42608cb1099d33162e3856d213532c61bf89a912ca0dec49f89a1022e32c436c8fc099830a142bf9134996341747c788cd02b642744df852b0c56195a655c51f1351328e26684d3098a04aa468c5e511a11c463888396992f0d8c4a54c938dda41a2646d0031f8132162928c8498f3148463c4c858a3a148c4c64c818a46264a63cc51f131d31ce08d895e98e3124c2314c6b82962172632c14b072d318e88e8fdf03961b642b28f8f245d3116622814d1ae10e263278489071131661cb907d1fd531560e8839696cf0094095496f96ce25bc28f896a96cf14842938b66989f255c2908b0c989701a422891309887398c65781491bc130e61b58f16986f072c95a41e383a2078a5dac11b12392bae9768b288e7f188c39f4a0da5da2ca4292895a93633e3c7b149219b1a24046df491d83a243aa48cc1e31fe924462f2890985a217fa479d069210e3fc2476c2f911d34a0c83b839691c725a40ec898090f721ec80548e182f20e5a272c4b70a66139246dc6270c422baa46bcbf918451fde07b87f69073076441c469181c61a42468c62b22f10b5e06b82d6919706ec781484b88f2212a462c47b21ed00d621d80349183199c97348bf8cca3efa45ec2eb219d22e601990dc90471364411462f8c7a18ba0dec0791a1505d60de8174915711e490c45a78c4a169a453c62b1fa5227e0a38c728c5f1884317489b861246e2449cba5177214c45d844978bb6178424b90fa9123110c63248858256014c720485380a200c411f83e9234921261008f9e8117035c04545b38c2218642d94579824a04842bc4847878640da41cc39720fa1a7241bc6e7066520b61bc82ef03c20ee217ac66505ea4b5a3ddc1330f75209e25786bd88a61af4228433d83760cf23ddc2fd0f75202e1bf8df4900f0bf470448058c560e5486f86568ffb199c1bc8e1505951fee08b920c826318d42b79103239a471a096c131025a40c23fbc48d02691fce27a92308eb34b7c3ac8f868f8f0ddc3328c708f5f188c65a83d522a21dc43d7876e862b162468683148f6b4b64302477f80fa41823bed26b1e2d1d9609983368ebf04cc0ab431585f60c52325c6131daa192a38ec52b21391c467f383328e1f0bf43b4458b843a) (ReplayFast.packedGroup 6 0xbc48b985bf075e390c1bc8fbd01ee07ac0da81bb036e44e4946833b049e145493a8fa709a20d442314e838bde0b92618cbc50b9230c2737d09d092238ea736cfb50699067e0cf903d20bd39160ed83b28eeb19942ff420f841e177a259c4b30eea03e41d74e438cca4b0c1d84e3b8982498271bc0b723fd38a62f685fc9c270e141c184a69c0f130430e4dd794fa148c54d44af915235d2253c4a7095e033a6e6c77b1fe936fe8c785cb065530566938c1496b704a45ad4d8d8a8a070428c4d898962033a6a1c4b10952033a693d1db099d33766e68396998f133c2668351234131ae1748cbc9873148c5b84bbb89ea13ec6014bb79806148c5ea42038982080a5d8c2550c721cf241ed221152919be4578d89019d160e08281728ab714cc80540ab89ea02ac48c411d9f6a133a055c1cd0ab61dec37f876f1f1e1dc436d8625201241bc80583950b06047408c82190a6a195405584b90cdd160e837858310792e6e1ac88f496c70fb466345798c2e15e42674b5b824600c2177c1e706be0bbc1d74b17934a147c4c84b078ad2159429e88ae959f25cc2908b8095933724442857724b1261e71b906e92d3147c5f649598a76117c28948b784ae47b2419c5771ae9080e8c082028ec3148c5e746878a462daa1bac53109da319a1b2d12522f60e52153c2f920b102fe08f8acf031e0a9c4c38e1316420bf45e4862d178622fc5008bad026602fc536905522d10a9e08f8dbf121a063e08f8dbf023e2f240c78987054e2c820c7c18f023e29b43318bc916c62c8456782fd17860d947d18d8d1d290d960648c39031f047c5e48b21031e261c153c5211d222eda0c7c8b7023f0d94153818f023e0dd471d8833098222b46e486d9022e3f7c7378de086cb0a9c0c78365023d0dd67fa87710ede1bbc1b2837520d222b40af824917490dd658b836592b209244be411f831e047c1538e9b164626245d782fd1c1204cc37286db0dde23bc8348a6f02b6057c5dc909d06ca3b9c6eb41d586ea4a9a0c7c2a7031d047e153818f1cfe1a1c4b48b9b023e075456481d110721d82564c839130107564c18bbb03aa349a4b4cff50f062b243b8876f0ef61bbc45686ff20d239140af8b5b1fca2ec2343c18f160e383417e8c6b12d21a1c295924510b91a1e33185650ac21a1c7034c6b8cc615243138cdd18d61d840e585650a56195c6a1878698d70bf471481cb0aca14ac6354e29a32e411c26d897c99bb198c4c18d270396159466e852124062eca693cc9319c2390a583c6631fea1e0c3b8876f0a561bbc58388ad20d238a46934b079d3e2c1a6a1c6ef02fa41a25d3c6630ac91d8617e8627072e31648cb81fd208e324c38886fb0b8a121426d876102be1bbc29c8f870e721ad43584ac9960e25648898b1a854f1f2c153490d8f5a19940f288c10ad212c41788e6d116637022dbcd7f099914be23085da854f2b2474c85b7121a0a9c5ae84fb0d3a350c3b7852f115a2d6a153c0c3054d0dbe449852f0a662e9a153c2fd1f16246483f87710396050c41c86db0dde0a9c1b7837d024e4832486cac90b6e3a64486824916b124363318e831c52362c7d18de105fa09244fc821d1d2916de5648e99160e3a8c58d85b712193a8e5838e3b1c513a7e6e68f089d332c8c74c8e9b89ea2eba74cc2fd20fe04cc5d74e95a4fa052c36e4e298cc6350c61b891895932b445658ab71c5220e45644e299b160d0c7144e8d82660bf47468e089d232b3c5b181d119c122b67c7905d115a3fc2746c6e510ba1bbc456c52b11593a2e064836b1e313a1e099853310b933868cb8c930a56056c84e48b7824e22dc67048ad915a4272741c249175139fe4c48527174539be091919f02d939b633381e501bd398e13d86ba85830bf43108ced1f163c243b8876f0ef6350c0d686ef0dc61bfc2428f8706660e5407082c08ffb07943d587fd1181390e8a28bb282af07440ab4c8d823632324bdc83312f51ebe2b687ae9c7713d458c4e29946a27345548e29043a3a323afc1d309de1d7a714cacf1f1a2b1a70dc8a9099d38565e184fb177525fe8e7888492f725fc28f897a9c2714945df4b9b92b2149458d432b8656149c2928b9a86572604291897a847b0dec268832b098a130c11e822d006138364ac8b178a4e2c5a703c52116b5380e5d08527130d37be05d80cb03d133962848ce483470064144406780ce068a5decdc9099e134c26284c307e62ef402780669bc73e5482f4de194da13d45314dd3978613d45d44dcb9742147c5db4b9789ea2e5a562cac90a462b1269dcd3b16352d5e5ab852316b937160ec90d5100d2ef66aa83f28c9319245de4dbf9742148c5df4dbb94ce148c5304d8d9b1a29b26dac27504e203c403a4da59b3636ea6cecbbd09da2eaa671c12719c5365e8358a6a9b1b08745004d8b8282049c670cce1099d36260f38568813b03ac04e4d858a4a261a009c013218d33ce0098cf29a47004c69144c78026131a670c01319c10cfe009833e892f004c24b4579802615e23fbc0130fed1ff600987fc8f6b004c3da48538026214a6bcc013215517e600985f88617004c18543ef80260fba1a7c013069d077600981dc8b5f004c2d7447f802611fa440c013110104d600981349aeb004c93d4c8f8026323a6b9c013234935ae00990649a43004c90d448f8026123a688c0131b15)) (q (ReplayFast.packedGroup 6 0x10d666684351ef924064808c608b8717b42e14cb99bf210bc6f444818902441a46cc8d908c5320e1a38276872306e41c840c39906030a645ccdf1e35320e7a78f4897833ad40a68dc29127224c641859d19150a466a68e9705223b82472c5dd0bbe021c1d6443b9ec23d7421d8cb88abf157c811448199fa1202449c59f11c90dbe1b7889319e22f020d5cc3d03553da6786807502520cb27a4c4f909e6300278dcb5b064d3a6674c8f1a9e8b033482d4e999942107478f4c9f8956198c6d98d0b193d2f6e74c8bdb0a3a2f8a683c9a312e614942908bd68dd7198c255914f1a0e342c3754f3789ea3022503c4fd178924ae50385271255281e4948521140d351e6a385271e6d351e593852112b52cae6a38b2a9e83188c3128b7891c323344708fc09193390408b83d51192401279dc213052d0aa610985f283ef045c64840c1810a020406082a8812707dc16f8093019d3b6e7208d989347149c28f8523134513c627b84f117fd366676d8d989e6f147c4ae4f03964a148c5994edb8a4e3c0a767cdc90fa10fbe11683ee904f02ec4134c8f8c4e19043b786e305fa0cd40a592cc931b04940908c8e928b26344a24159a3aa44fa096c12d02b10afe15f82589cf7129c3024db19bfa04fc3ea8d7d036e36c4669814f1cf51ee609f8ecf0faa02dc0db87b89cf348b48f14ad595aa39e20b2c96d0a4e2d92086c13d027e04340b2498d8a4e2ae24b9cedb131912864b981d1227a2e1a1e5c3cb081d039607284a089cb18ac2724a0b81c6282a6b2c1411ac905c60df8170919703dc465412d80ba04b2140c62b05010b1e06b82c6821f012408746a383621a8a790c4291e41069e31381a6815f06b40574a0b88ea282a789ce4123652ef61bf8bbc92e725cc0ec89ac9e0714845394c498c3613142618c4906510aae78184cc83df25e42938b70803b02cc05e81ef003902d60a080b51d7e0aaa783c52513493c165ad8c49065913a609984e89e070fb41f28b5b1c353bfe0f292b7020a417a77bcaf90a462b6a779d1c1234d3bc627d92229dbb193c1524b17827a1f5426284ce8fa32c5c29387d09db714744c74ed780e211246514ed585661f4a0e4c0c903da0722707c5bd0b7637b47074ed187da3b3602884d29d8733446744013825600c41f2801299a30f946b9451b86fe025428d42cd85e209e413b8cd1059a1dd26b2c12706fa35941938ebf87da0f9466f4ea597aa201c59841dd8a5607726c4c53d1af125266c489489d4713d45994e9f83be36ca4a4c9490a46253274dcb6b0a4e25ca229c70908a535ae8fe8d6a9d33147c2918c129233172c2e489189cb31bbc37f8d6e9c274ae46744dd38982189c83a91ae823f18f408f4dcf884a32a2139c04304e536fe5f685271371366649a851f126d2b56293852115a93626292852715ad33b656c851f15dd338e5608af710722c02640c4f7222530c67098b42945b2bdc2918ad8936b1b643718fca927b198c2ff478b9f161dec37f8ced090a3c24398c395035a0a4a2caca590a46294a2b3cdef0ac512be293898486170fac266859509861314179c23b045600c20e3c23b18f504de398878b0cad02ae055830b095e32f417984ab12e2000c247866318f617bc23f826704b604dc1a68135038e159a2b9c37d1b7112be055910b01560c2c42a84af0ae61fde1c08db88d0f29842938932895f198c001835f05e237046df8605059e1fdc1c28d8907710c2e0558003095e15d4247801707d622a48f384af01560fac7d68003091e005c2ba88a906161a1c268430b895e02ac001830b091e00b496a83eb0b2e40a413585910b2e40a430892bc920b1f1c5c4435585b200141aa86d290c317bc86145738aea000c1ad83030472164c194857316b51f1e0e88e58895f02ac42a832b095e02ac42a85c919022412343c10302560144343439d8cca0e748e18f928d0f000c2cb859307e2323a240d2dd09021fdc3e3456f85e2194a257c0ab000618e46e791030ade015495c91c704ae12ba0eac93d0a4e29e2055c6870cc6000c58f8687136a0d0c05581d50c7a13f46e941d59762075405589b519c630c44308a2d0b9229a44fe8be9163928b65168a9d16962fa67fa877b0dfe1dc4377867f254a0e524dac0ab0d0e07545d88d99123217246754919936a149c5f440ab8d0e198c0ea8bb10006246467180ab163f12ac458c5610f6a36ca055c5c50f6e172c5e388b116c22eac53580ab163d24662e585c50d0e07545d889191b33198c00184ab1b66342c6f78d79197924664c28527173d114e6cc90af08a521865c785c916bd1a1e0ea88610d0e30a45c38e9919c62a545fe84f51f1a1dc43bd86ef0dfe2d0c33f8919072a34f40eb80908d0f2184343918a9d3321848c7468790721a1a709c52316551a1e43081d50d0d26be292893a920b384c4d748618b8a07545d88e99171230b443084f517fd218631089050f6e24643c18f930c8607340eb84850ef61bfc1ca82b510c13a665d88e990b8a3a5274cc4fb0d3e07545d885c50a462db274ac52317e13a462918bd09c27149c5f14c818a4a32020eac1d51c260e0c1c28db91b130bc400192c31b8212346c44e43802e40f2709c1d51b7f000c1af82f10eea390c1d7848d01ee12ac0ef80cf059a48e20eac2f10cca18140ea80030cca384c7d08dbe83ab370433281d506be) (ReplayFast.packedGroup 6 0x6064b081d11e121bb4914417d825e15cc0be86ad003a0d9c218417d825e1ab42b981ef025e35c409786ad0ae62514356801d025e15cc1838453049225b4356801d025e0c1c22983670ae61e2c83480c902fa06040c18db9063e361c2fa80008f17188437886f50ee61e3432186550ddb13f4367c5e512e2063a229c57316222c4c65a83d51b72313c18f88f0825f114c3cd827b051600741b386ad0dda1b3c6178b4715f6242c5c5890f0c5a3e1c17e90cd0de21bd437786e70f1a1bec96f83351fe244941cb82bb025e121414946cf8dda114c3cd827b0d5a1e3c3678b4915fa189c3c580268d9f1ab4229879b04f61bb43c7828b0c421b3c75184f515c61e2e7c382fd0de21bbc37386fb18ca0cd2367c7831f263fd424287710ef61bbc37f8397072a038415a82d90d9e1e2c0138371107633d23c5caaf10ca219c3c5478f971a2c3c55f824916e91bb600e83670f1e114c3cd827b0d5a47643e38b55160a07643768f868f8f4a2c0ec83970df61be43778f8f1f0e41c4574478f88a61e6c142837b0d5a13ec1748d6d0f1e1a7c8d681d91e111e3e61c87830a56464c8d4851b24961e3a229cd8b08a51d9e07f86a28c97148c5b24453803a0d9c356919d0c961f64064876708a61f8441b9193231a252488c8e4115d60f546708cb50f8d20de8c98d4712922f6c2e28c8e8fc307b42508d1909f6289c4d6808917c11d9e8f486430ede463c3b39193231a252488c88ad15d51d9e8f487670c851f668cc864b0bda475c16285bd1f6221bc30f857704f61f645dd8e4107da211c30082d12326252488c90cd15d51f66321877b0dfe383c30082d1072a464a325c239233a192c3bed19f24cd192e8f4818f0c96172c32087678ee21dec8c98d4712922f6c49586ef0dfe35bc835464b8942192c6718f09159d192e27e8e14889f12ac331844e8b2f344426644a7803a0d9c65f443196de149c4bb414d829a05540a58c56829b31b40a68db687a716ac067437d92ca149c597414999660524733432987ca2d6a0a4c1491bc90c6e71a87670bb50afe24c85468463254c2938adc841710c44808c5083933cac86985fc835724b42908a22819b38d4066802f070d007600e86ad0192133c78c80031891041e78682690c95007600e837d020e193c0d588370d5a032461581c91f52111430282631e3207b43be9101120a394a0e4c01d106e06ac1918275057e09e435f820b039217ec2ee41c988a21f646b141ab803a041c32788370646014c11881ab0652007432788370646041c02981c9046315d43f08075057d06ae0838053003a0c8c32781ab0fc201d20e4cd7f057d06ae356801d06fa0dec0838d7f0462048c0298b5b02e734441c34107803a0c8c2cb883706fa193c3568129020e30ac1e9818f0fc201d415f802f081e06aa083c01d06fa04a432783230fc2048c18d88370d5a05cc08381c90f02129a0e4c64f0bfa4a8c22382e30391129e31d85ef0be248040e4c4cd1c82112c30b81c9014a129a083c23104f209d41d686bf0bc2239461d810682e7165c6da80750d7e08c415f88e50bf200bc2f7817308c530ae64f8cbc906f0074327837b0aee17b48eb8e29058a383a3d4c04900e9192e25886048c330c94267458380e63ea4227cd0b03d215a2226cee7027e06dc2b2406580ca1344114823706490e261c4841087a7193c32584cc8653193c7dc83d280cb0194194442b864a1342210cd93040a480220bc4c70a291026033903d016e3e521e9c29b0ad10f26615852317dd0e662cf859d1d7900766c5801c870f15f419643278c5a195441b8788818f031c7ab83271ebe107c7ad40c7882e031c7ae84211eb10c9e21584191ed50c7623083d2860f08e4182c5ed12e10afe13c82bf04e90aae705816d1e0907263ea85830a7e0722083c5fb089900760838305045208dc00e82ab017a0e1c356830700e60f22155c8a905550c1e7e3831d060e1022192c617014a22a200ec107060a1ab41148237064a0c9c187801d073110265ad88a907ca1024227439999a22d6a192c61b063a133a182c325060a186c08386ad07320aac05980bd079307a46d94399820e0c9492383991d7d08c60648230860f02f405981e92056073a083cdb90d5a041c05982231ed208c681581ed0f5105ce8cf8e3a820f041c72f823107921ab4183817287933da402180f10559033620690c51c6a03341074239a3ae46642f68e88820f041c11b823904521ab46458df50c323da4079923d0afa0cb40c783c91e32332e78884211e2918660838229046e322c01686ad02e50cb693a85da8593344493a82c282db00b40b64173827a07b40e74107864a0cb4083830516b6332c0b981290c32185430d86ad059211747d885c30faa14fc0e48d79199e02e42f88f690bba0b141374ccf84b236d2666c0c31e2d332e2308e3a997f2fcc29389be99770bc425586670c0905b6230816c997326542908bdc987b14fc61e4cb79cda0eba64cd1eb0a2930f62d68f3097f32fbc29389ba91af329472d81491bb5102620483cd24b916b65fc85ad11ae14b4607492189ea13ec5e6443b8a12332a218c921029e05246bb442f887610bc21e8431086e32da0d5ccbf187a32640d54c6199723182459c8b31b5d10ee217843b086610ac667443b997610e47af44359bee379c62e442f887610d4216842f19a5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7dc8784287803a036c8c24211850e084206dc32901b6221c63d83bf0c722b243e843bf98f6036c44383290156460c317847d0fa237243048b2a8653420406d80ab110e0ca424c82738c423fac3b8874504e623246e4432986be0ca405583bf094e18e45648272877f272c54483bf09ea352a253c2731c8248b40ea4499a4662844293892e88fb26e479b8c8d169d10ae00e8d9884e73fac3b8892b0e1a366206dcc7b05e2036c65e8dc10bda11f206dc0db0bda10aa06dc2f101b622f488a8c6b0d7e09ca23ec63d123202fa0b6c4c102d9114e4d18972871b147463c42c98c36348a088c63309d1038e071884e821f0f9408740db98f6370406d85e5003a463424c90fd0a5604064bf8dc881b7036c178866521520b2206dc0db18f6463c06d918d01b647a400e839308fa040206dc2f10cca31ec06d90a9003a1f448f4863f0ee21d1425384be81b70bc433290a923d218fc3b886db1b821794178801d18f60e34229811121fa14ac06d438da3d218fc3b88745003a0e3425fc50b0e1a12fa285ca7d154a3314537438d98f600746e0850b0223179487e852b23d218f484e82ed0c76174c70382f702220e34803811711e235fc186450b9b82179487e852b05e2036e19482ed0bae036a25fca31097e280a080c63f02021dc497289c70d72274a25fccc51421129e49587d11f3a3662215c42b1b7112668c7892b08fb3e748c2445393722a844778b00886306d484e442b85e24a8a1e9c7ab12b20f4a194c7090bea0ca2204c4850ecd0fbe68690f087c312ac714437d9d3e0df21dfc941011229f21c6c9270a4e270a1c3ce410dd50d6e1ad819e86fb12ac33380030c0a3a0c4b843678332133a1b2c53b08be0bb21abc5710bc22184408425784ae0d5a18ec617131a1342164c31d0a4e0b22033c017024a019a1add28f0647390c191419f83ca0de40cf43298cce15a2192c54525421264301432383ca3bfc6f1431f8a7e3cc478f8f2d1942108c1b741db83b6235218ec4fd09ea25f2164c4fd172d05668ca81588583148c4e142ab8cce36bc2b48d0b03ce11fa12cc3931a0908a61148067009a102211ed01d208633e211bce35218a177a114c5b51d0905060a08127047a0fb41f283ef0061082631382fd20f5078e5848523161d060e27d8ea282bb13ec0ae4181817a15820b9c8af0ad1057627a899a820314942918928803b04041ad830303020072027c067009e47e2094c60f100d048e9578bc8817b492435e4065859e078a00ecd8b0039007e46c832c803b057400e86ad0606060c00f8065024604a405e83ad02e618dc104919c80cb057400e881b045208dc30c401f82ba0074356830300ca048c09480bd075a007c0b9c3530c3a093c192401f82ba00741f0801f00ca04a43568123017a0eb430985b705921332032c15d003a0f8400f881b045208dc0b98064846308c40184209841201cc22742239972149c6554209904e113a0f7c01904b107162ee85df0afa118a0c1c18307c204020c1c01f02ba060c5d8801c830707141148237064a04040ae88f503de02ac3568209019a05cc2158323024636e41558f4f12f6088c06385e523fa060c47242098202057435681c5045208dc1928619024602f419484cc83df0714080815d01560b1412f825b046e08a41608209064610ac1f98ec903dd08267fe8db904110b061928cbd099e082635688f503da0c9409180bd0bf2082446b417387e63b240b94231898e0c720f7c881070d0716080815d10360c0c3568129024602f41d68231038a0c7c160802f03dd0b061a9861305810c7e12783250583165c19641c59036048c09483ad060640fc35684c102da2d6c1278211050e0712118c10102ba206c09181290d5a02f41d68303207e3c7432780ab256208c4017824f06a6184c0e282c10bca13341f98c2b04460e2c5dd42c18bb6118c065838d24fd07160f1927f069a0714352909c846304040ae881b024604a435680bd075a0c940188d030659088e317863d0c7e1dbc7c787bf235507be23e85db0bf609c20f1d12f256614520c7c8e5010a0eb42978030817b02f411180a502764a320c1cd1d24fd060631c82550aee0d4a0bec3d521e505761ad8100809f013c204412f85fa41fa080c01f020204bc331815d0a2e129a0aecd8b003a0d9c080823102fa0074080812f06ce0df40ae89950a3e26a474689a082bb0bf4316854903a20e5c649919703fa1c4437d86fd0df23fa40ae815f090a1d1437786e71f1e3e1c403827b0a721aec39c86b50d62167c60385870e1e0efc25f4101825e198c967812f0d5a15cc0be8307020206045808b0312aa078c8a841818302060c0c7892f137a454483587711cb21dea0c7c1d10a163c242e284f51819060e4dc81d11e1230ac503418196a62d3c4b385c50a15040609786ad060e47a42b9817d003a0d9c0808181030607444a88cb507aa36e418f88f115a9060e62c81fd0b961b3a0c0caff129e074462c81fd0b921b3a080c6ad003a0d9c097817d0ae60c1c0c091e90a920bf43c5824920d2060c4ce818f22a217142b6877107161f5c3879285090a0404351418f858213f4615818e8307074478486ed03f906060c08ab112862acc0e885c518b106063318181030607444b191510ee21dbc3bd87451f1e1bfc1b284ab12b633140c741839e12316427a85c5166d) (ReplayFast.packedGroup 6 0xbbc0f08121019e0c8c10242ef9f7a157c35e42d786be079c1a4429986be079c19d824f0a4209e2137c1251d85079e1af83af036e3ed47eb41cf84de073c0f38667070a0e0c1788fdb082d079e0e7826f03ce0d7c1d09239039e079c14c8fb900ea01242694299839e09bc1af81e50742093c13c829904660d6a137c35f04de0bc41d7426f839e077c177835f04de3ee403a801702760d22137c1cf03be0bc4333835f0b7e0b5c1a6826f02760b860158017047d0b5e1af824f053309e4107c23f18be3b320e7c1cf06be0bc43328fa30cca0b820e7c36106be073c14c8383070a487c33282f11aae441c10780f325850a661af8ccc839f0d84061835f053219941788f17070a0b5c73583251e620334080836f1d32073c764813a85af030c7de833d03d6104407b8101063d0ade055838a85330d7c31c8255059e0adc16b8edf05323e7a16bc2b7070a0d7c12a8eb519420e4c197901d0d6a1b4c16b8e57029e368483981ce85af42840f580e91df60b5c6a542b786be3c5a0fdc1fb056e1dfa18ec3eb063a164220bc0cf095222cc88b409d8ce6027404f827882d7162c24780170aea0bd46e082f10afa169c8b983af06f23dcc19e8ef506ae05ac20b45a78cca0bc41c183851cf5165e42a8d848b1721540b692b91b8215d42be8571003d15f62ea85d724f105b617886651b82181492f848d02da12cc0798c8282db13042b88e0702da1fbc64a4521847e317c8be447f8956198c458445d8f1a41c21dcc5251eed0ec67cc8e8e874f18e48eb82c50e790aae2558db3074e0aaa170c2e106f20ee41d881e10706083a218c35110f1101e08d892c841f033c23f9153041d0f4e91f8656873f0cf4218430986121482191c45d07ca101a170c379070a3912165c667073e0b2c41682e1070a0f4c19143538c2e186c1a9456991e2049409083ad046115166938ec28a77095431c801700e20fb494382750c3645f2297ca03043a29ba026c04d012d14861138cc08247048c61a450b89823262278c71d0cad12b68e88c2e8917014411f409589e23672033c09500cd0ed60ef88d486b722a46634057812a08cc03883ed024a015a167c02b0612093c94341c181ea33ca089c6db0dde13a2031c8c100c6122c256819f038219bc1da88d3059e0d6c08981690a1e178c69383ac89db19947d143b585ca0ed2274cfc10ff6233225fd07114e10f4e26083d28647067c1918f94895f1f2c0ae44a79a6616946ae44999e86169476243298ada169a154c21d19dd07de380904482bb160400e815c83ab39d44d8874282bb00ec109815d03aa07dc4a491670db2452417c82a90a4a2f9c1948bcc8553263c276898a854f189c153803a83ef057401d82a90b8a07dc1f08bf085530aa40ead18502ba07542e285cb14f20c1453041d582ba28dc313803b042619043b887450b1a0f5476d415d8076084c0ea84990a4e25240ae9148893300ec10981d50be6172c835803b07c200ec293851f130a269c65e8365095609a435e41d5a30a00ec109906b007607541f0c6630f860f848cc85ed04b64a7223ec4d100a23eec09544539afe317a154c2a900750e361ea88188077007401d8c7b1b7e00ec63d838d08a602ac06d8b6b14ee26447f582251655114e01d8c7b071a29dc56c8453179d0e3600e803b18f636fc63d803b08fa02ac293899d0c4a0e34320447d8a4e31ec01d893b129e2674229cdbf18f600ec3e882f91b92045c7698fdf077f0ca436c438d8ede3e3c3b886ef127626744b088cd0ab6402c0ad871d13490ca67c786e305010a1e5728c5b15ed08963b8877b0db61bbc37f88e08077007401d8225050e29f44cb80ab16620bec194862517a90ca68028521022e37245ef428781b600ec0558225050e0ca44b78a531612465480b4287807602ac7f5876f1f1e1dc43a28621126a256c14392950b0d0ca60e88c58844b00741124273823633ea112c225007602ac293851f04e61ebc19489ab134e448c13d838b0bca4b22194c2730f5e149c01d80ab1c1613040b684cf1a4e045c80b883313790a1e731912284e7149c01d80ab12ce351c3cf8feb098205b43b8874520a632d42c389630ad6349c6ba422584e6089401d828b0156149c3cb879512823fac62c877b0fae0e2c37f8485035a0e54070921684e700ec14380ab2466149c139892e850f036c1c08db92309089606d803b044a149c4b789310f5e25d431c8ac8844b149c4ab403b8076007406d8225230a25248c9918d223246fc4c74225807600748c285230a4e252417c899b044a46320bcc143250500ee63d803b0b8a172c0bc81f717e20c145d141f78b9617140fb801d14f22b6c5cf8c6b12e20d742f2821d090505e62e58c7b02f207de182811e82f3000c3318b1f0b961714257403b81b6007401d81f714fa2b7c5b889971662189c17c92cd0ec605e480241f78cc631ec0fb82e918d6047c3e183db196a149c4de41f781b607da01dc0db0cc60e2c2f2803b03ed096630b851483ef00743fb41a7803a461206dc0db18f6463c0d380db2319069e0d384fb01b60e4c0d389210a4e22ea0d3c1f70b8a096414380ab112e264c0d38ada850f007444b8a7884b3036c12c41f781b6463414380db072637fc3b886ef1a0a07dc1bb82e7141a237415241f7871a1d14194852508a607dc49443298e8a28245eb81f78b16)) (q (ReplayFast.packedGroup 6 0x29ec2918a9885df006484642e785fa292216bc46708b10b3e27f853e854302c447840298d8200740384025803a01c400e8015004a00a43d586c1025632ec05283f318dd0a667f08fc0852304cc704885d0dce14ac37e8cdc84fb18b4199925b1fe105868a59070812f025c148415f84c64baa04bc2a116b20a645d48baf059e25f46e08c7b0426025c56391670db23e3c82e85e502c209f458c90690cb6056c0af852b213a2e9204bc2a116b20bc414c8ba90cca181416782d718f608ec04b85751b8227e41af916d0afa2eb40558d6885af0a648858ba8859f0a6442a8ba8802f31ec77a801706ad0a865d78b1902c209f417d82a1223e195410987870f1a1bbc37f810106da0e544be827b05a20a3469289f885430a645d485e50ae2204413d92530426164a14cc161175622944508baf04fa2c6414c829f175a1974150821d0597447c4888986854327e445088a502c22eac5d7827d16320a6414f8bad22da19c456385e50906449410987870f1a1bbc37f8101252e0dfc4be429f8b8a3164891923307161f5c33b80e1035a0ae48af429996320bec0b08581175e09f45d58b591cd22eb405f85c50c82493c1448771042627e437788c711790a4600e8a62851302ac7ce41618bda0a240b082388513095c5d68ba904eb2ec4137c18f02b9098e1098c7a84af15dc2dc86c50ed908de32e85fe845f186c3098256840f28d410e89cc833b3fbc7d3856082031bfc37086f511c1030e3208feb0c462f1a02ac20707a201542318ef518f6124c1ab8f270c010156103819d0c02174c2c9859100aa0f442f686050cba021c06184c1020218ec2d74101840e0674302865d0c02174c2c883eb10aa0f442eb85ed046e040406185930bca194c0e0909d0a560fac109918d0cb21e1c36d919d0716372408b831706d6332c34340c3840e07040ce86050c02174c32e85910bda04040618593187642741f58e371e1a14347a980ab0b2e2efa061c207033a18042e986050cba070496d80c28203081c0ce86010ba6164c2c881c10a860fac42a8100833b31ec115819d0a223052114c531100906762b8859307a2021c114864f033a08ba114c3e7045108be28a84c905e508a62b8929a833b0bc42878c7b040e19442fe85d3053e021c2c883c5003a1ed4150838105e604840ce41c1840e021c33186050bfa423c24985d30b22164c86180550452143c0e091168453362428a822b098d040684e84c1182a08bc080420798f608ac77a8487218613041038c152139081e0438571040e4a8433182bd1169083e18b9184840f121c77a90c30ae214f496d91fc831f160431e8085000602ac2e591d7031e1cf410384a5017e13042a2418f8b0202142f6863d015612bc8cc91d70c2631f4093812502420dac107818f233e080410385bd20da09d2107c5ed18fa04948cc91d71f62083c2de404f9b92133c26984c5009d070e0e19072810b2ec4042420f840e2e62042c4af2332475c31e8085173208041c78e8a810b04946938dc90c26129200bc25b010a095402880170c9e46041144085841e021418e420f90aa080400e820e84b708041448f270cc10956100801d047d094e30588c70d75081610e8e4a83cf035c34a41d381ba0acc79041cf989a1e640e7889f02a2314a0e7c799187e31020a6c14d188506ae66d882883033aa420890d30acd05b66d38c4502a6051c62b416b91c6074c0e88b5c81ab104420780bb10ed033e218840e80e30d7c009807103c2403c00980d50cce033c0838c7a81ab0d7c240816a819f0d7c6e38071802601c412f8c7a80e3004c185836106be05b4055817321020b2c1af801306c205b4055817321020b14038825318f6096c1da80d508e2033c6dc84b125850356652805b1dc60e4c1da8efd20e6393c1588ddb1c4e06bc06a903b11ad05ce0618f3282db0bc4009824f02da094c1af83b51b72350c961416d86c20d7c0618c3d0982390469383e919d205b2038c01300e2096c63d407186be004c12782790476386a009c35f003e199c0e787fd002601c40f08d27025600ac081834d07060e140b983a104e2420424540dba0ae0c5a038c35f039e007c3fe80130cce0d84129818100e2098c12f812b076a036c082866f1cde088a0c0c01f039e0954129866703560e14457818083570954129824f06be1ff400986670b7e122c06d8181115e077c583835f0ffa0d841114013899e134c30984c507da0b3c009401f85e2007a06acefd037a35a480d8d4e803f007c1af81cf01aa076c2d38cb6803f0d7c0e780d503b601c4127825f1152007c1a38ec3070a0d841af8e4f0a1606ac1bb9154835719cc7e4803b0355007e12780711d860d7c1d78fb500e2093c454825f06a20cf41a5851503ce0d7c946824f058a007a0edc0711c36093c0f084ce81ab073c1af81db0c72095406a82cf05ce09d429d823e83b70bc40ed41ab8a7e16b414881aa83b70d7c0ed827683c3184c1a941db849e073c0f0826f03c2076c1c28e4f0a16341a0f0c1db03c20d141af90e683c3076c1278385039e0d7c1cd81e104f2014476182ee83c3076c1cd8385039e0784127835f099e0ec44548d5509a507867de81eb01ee1af20edc35f075e076c876811d0699076e1af83af03c2076c1cf8d0683cf026488a41e1839e0a641bb835f03ce4a3419d8253049e0ebc13c823305ae) (ReplayFast.packedGroup 6 0x32c01b8dc3001e3ab46958007009201d475a8415088a136c757909d21863ac42338ce4805700dc01580331c7a00e47928eaa807300cc71e902f069900de0198e3d036e04fc0f0811c80573a9c0078ead006638f4003801d04ee012475a923904e200dc6e181471b22132c01c812b00560fac2908eab0372332201cc0331c7a003c7568eb5028e36442228eaf08ea018475c80031a56062c70881af058e3a84100810e806f003c756800724720fac0198e3d036e003c7568277000e48e42228eaf08ea3a9c1388049006e34ac06c803903d607a42a4839310621c9c36a82db05ba3a841458254807300cc71e800f1d5a09dc00392391d72000c0db813b0056043a01bc007082a48e2007c00f085a3ae2007cd2b08d600f40078047007200dc0438eb1077a0f7201bcc7f08d600f40198e3d00de00dc6b086810d1214943464039801e31fc69587070071011e0078c7f1d4e34ac05c846b0d161c6c392875b10960a3c75d8ea10bae1a4c758400f9a5611ac01e8059002a011c0228e811b223ae42c2805b1d4e0eac357868b001e0f7a02dc46b007a00cc71e806f00ba11ac06c80331c7a1a2c392868d093a05dc0bf85490696384202cc0331c7a3ae4001805900de34ac1348e810b0a11ac01e805d08d60364345872500b61a32037c47908ee3aec6908eb680bb1c141f140599d7234ac7538271000611ac06c80331c7a001c02c884b093e3aec23881351d550166235803d01b21c9439187050d12023c145828f1d4209542c083e2806700cc6cd80591b22054475a4059820621141a38c7f000e011403a810300b23abc0e58eb7213a01747d48eb31d723ad42b1855509b204f45fa916d015646dc617405d8206070c87a813c80b3111426681e123f500e634288b8806b31fc0a98eb480673ad40a58dc2800f001c63f8eb5016e2f040a990731b21001e75a803306b603cc75980d1016e039c0778d2b1c7a15640038ead08d600d40bb818502f63644708835302de3ac427f847303ee119201ac0e71a5603cc75980071d5a11ac75a80ef1c7a15641ad80d10d1a1a3c39484a2800f001c0748eae800f039c69580ef1c7a3ad401980f31d660164756800708ce3ac41e28fef014613fc708817b035200d40b180fb01fe21146e140358d521ca4348400781e63acc23a80ef1c7a039c6958eb500660d6c05b8a0b0e4a1c8c82887190d1200e46c88035000e0ffc26e90731b8500d60738d2b01de38f401c8d9101a202dc046803502ee05ec27f816f1c2101660778e3d01ce34ac1ad80f31d6611ac01e8a0b0e4a1c1402c405b8a4a127201ac0d1016e00e404688c506ad00ce0798eb31d6e00cc2a88eb480673adc01a8eaf00b634ac02e8e3d01de00cc0578eb0806703bc63f803300de03cc759847706b6358407a8ea701de31fc03c806101e63acc23b835b01a202dc23585d71d5a3a8415880b32082425484890c10362370c708810b027502ce14782b100c209fc76c81f31d02220405c81e7036206cc708810b1b85017603c806101e63acc1ad80e300de03cc759847706b60d1c63f80f11d4e0ac4750805d0e4a1c8c82887190bae3ac41e08467103a068422b84e31c2213fc0ba8dc280df3aec059807900c203cc759847706b6034415a80e50e421d0467a81b31c22366c6e1405b81d6039c13b40359d6e016c01a8eb100de34ac07580f880df3adc02d80351d6201bc63f80f101f33a9c15a82b101f23aea037c0f31d6611dc0aa8ea701ea01ba0aac35b00ba1c9405cc683117100d60798eb308ee02e439287230d061c64344803501673a9c07a80f1016500d61ad80f31d660ac475580351a56055475688b901d231fa0aac4650d1a13fc284817702e23842074c0bb0786111420540359d4203cc75980e718fe3ae401a8e81053a212205cc35b01e63acc068849d08ce34ac07588311d4d016e02d8d2b01ce03a4059cc7f00df0d1c71e405d86b603cc4188eb280b703cc7598eb708ee0d6c068807900b6370c02e81b30e821a6c390873b093a119c7588fb109fe14e426d8eb480b703cc7598eb708ee0d6c06880bb017202cc02d8e3d01de1f9463f8ea7006601bc3428729106102be63f803301e63acc23b835b25c1016e03c80f31d663adc23b81550e0202bc004805b05ae3ac202dc05b18fe01cc362415586b603cc75980d10e42127423584671d5a3ac43628eb5088a055463f435b81e63acc75a84371d710d5e6c88eb106a705dc0bd8e11020a0e9207cc5d71d4103ce07980f904ed0d1e0aa8eb4867b3bbc4888482864b2d441928c3486770b4413d8d24864b0cec192906f0d6e1b640ad8f8f06a50c9619e8d3d0de23f547e08117064a2fba19ec213067a09ec1468347145d0cf619e8b93072a1bfc1ad4347861e0cf45c9834706fe0d5c1af86ff0dea0e5c1b0c1cb09d10d7e1a3837f22ba0d6a1a3c30f068d0d6e3c6833d17260e5437d86ef119a056c1a9c35317dd0d5e5f78aa30db23e3c82e88cd02b60d4e28f8c1f06931c741e94347867a2e4c55189bb02021e3448e811718160f4c2998dc9183d0d1618e8854867b2fe448683c8864b3724192433b803a2a8a192c51f183d06ae0d58c4a86470cbc099832281ab105406a923b081e434c016813d08690c8e20a832301aa48ec20790d3005a04f463043239bd604e43ea8d7d1ce236ac0a78cc2863f))) (q (q (ReplayFast.packedGroup 6 0x16240832f03e20bc433280ab1dfa05cc20a809d0076353c12d80d71ad23b8c158904b047a001400387d304be3292022c7cb112e0bc43328605059a3ea40224015802a2d9a06acb1701aa37aa0a5c5250f2d01be0a580d8808f011c0378f5282eb00bc2bf828502e905ee00e830c82eb177463885e082e34274683416f880e2722022c4d3008a328a0b0c3ef22d10556286923b085d054e9058fd082973f0401c4147803a03620a2c65d229904ee837803880e701cc2578e6915f501ce06c89d300e62bec0ae9177031e2be2039c0d9157e274c2c084051fee377c309807312922d8c267803901921ee481e811721d6261c929828f1a0104d617c8ec71fbd04c665e84ab1f8e489c13680bd225104b600e836a823b02ac32041119faa02ca087d171040904360ec81608217189c6d6406786fe019a019c0f7006504262bd88b6820f06bc8454103803a328a07dc663020d024e1bf809280e701cc41340f9920e183427340f5807a3742079c2f922920efc8b340f198f6375411d822b173103ae291803881d32154024832a81cf02ac7f540e3963a038c5e280e716be03a45e180bf0c4202ac320924f224619dc112821304f60b4414689831a4a27f2074cbc522da2b2c04b8b9d0a3e3a345d940e78cca19441bc8cea81cb201c04b40e3803a29a206cc0b915320344020910b015e2a52068c81501a22a541a2918481a302e454c80d901a22a5a06cc0d901c602ac8b68a9881c72a6c52c803901c628ec89287890dce1e1c3778f870c62010414590e125be07f407082432095038e01c8d2d14b228ec54d863101b2010440788130bce17a42cf827d05164b7c38886e7035a1bf4149839481b3166452c80410516203c54d862901722a6488887710ede1dec3778f8f0dc61bfc06c8a3b224a3fc42f38039072e0e547c392df035a03840fd40d98082166405c8a9922221dec37f876f1f1e2a6c52c828b101e204c15b900b0bce17a43988396817319740208a751f46461a020c041153245b451d8a81153602e45458e871a5a00e205cc04115322a6c8b68a8114763a3401c4041a30a1f2c02040af815e12ba020c9c701722a5c311881501b202ac32087710e8a0d1454a804114ce331453a4041902a03641a28a95152e41ac10b8cb5008202ac311864107aa477c54084150ef61bfc3bc867914b22a6c4098a7523660f6447881171f260e5462c85e70bd20b540e688350259036652c8a9701b62a548a887710ef61bbc37f80d881b719a442a40d9947641ac6b78038817302e413a8a9481a3063c8c240b99dea0abc8c440af8b02205400f403781b200dc3348b42806f00dc00e8a47015e060c05c8b46815f00dc2578e69168d00e601b8aaf003a291c01c8b43015e2d1c0ae818f168a171465a838d1f0100e606c8869063a283201bc01d148e21a48b68b470156034406d8b432466277c07187710e8a1b6c2e083130426182c17480370c26184431c803b06fe146c1568b290a3e161c59d83d511e2048401c8519061230ec1184037803a291c8b68b4701a2036c5a180e30ee2170436d831305ee182c01b916d168e007452380ab2466277c174821301c61dc43a288690076146c6928b290a3e161c59d83d5098223c41068121084215a201bc01d148e45b45a380d101b62d0c05580e30ee200dc2e040e381563fac5a440db81b245b45a380ab003a291c96a88f9168a084c31180da81a3007452380d910d203445a1831d18e5034608b916d168e2ca49558c9101a1036605b8855141902be8b680ae816f2d0c06c8b47016e03648b68b4681b32d0c58d85cb16520f6c5a48feb196a1dc45a287450b1a084c02140d1996a149c5a2818f12bd02be0578b43016f2abc00e8a471cd22c3c5a491bf12be2ccc09980b681732abc5998133161e2abc8df895f155e2d2405bd27d043a202c4ef40af966619a458d84f30cba45b495c8aaf02622d141fc801d148e02bc36c80b3a2ae31ea057cb33155e1b8c39681108147129c6b34099967204cc55a408f842600ea046c213016902062f6825680df3d1c7808caf1e7e3b0423d81d280bb347c68d84e319fd016e00e8a6c80b34a4c2c94035865e3cbc6528f331a9e3b8c00384390069012e31490e0808f011c21e84271e8501263318c7b0ca207046ea40479b9e32ca021c18f007500f63ea91fb021900e60258105032204aa01bc213010a00ea00dc02f003608fa01acf29117100ce2ae926c8057363429f401189fe3e9a007c2f9136a3f7a003c0331c7a001c63f8eb51782054c7da8d90800f001c7598fa90056364414d8045088e007475c8eaf000600d40198e3d0316384475683bb00c23ad40078d2b007a01e40038eb31d8639040f98fab1f6a3adc6e1882301fe004201ac12b02121332015c0071d663ea440c400f806638f400781971b2200d40198e3d001e065c0038e2f1d65003e0198e3d217e00da003c007007200cc71e800f008607a2007c039001e42fc019802b1c79010e01c800f006638f42fa8007006638f401c804303be3322021c039006638f400381eb03723aaa015c1b71b86003c63f8145005500e600780331c7a065c6c88035001e00cc71e81971b2200e46e181471d6900e60078043006638f40db81970102076c09f4037806a00ae04c8d90801f00dc0078bc118fd003e0198e3d005606ec75b81b51c22) (ReplayFast.packedGroup 6 0x1fc40248817101204c409987ff09e6377c3db85c71b6103b600c80ed01e6020400c8791013601dc03c807d009205cc6ef87b30f4a1edc87c821d0b8e15b47e286ca81e7006407987b0816f007441240818102149405b40ed803a1e5a05bc01901da020600c806b016e006404081070f39020603d807d06e21bc43a3806b025e020406bc01d01a102063788747013601dc6b8817301ae02043ff816f100504be04d801900ee2ed43d8804902e61ecc04087a502de1e9a083c52710b1035e00c814b102e012406c40b78f4202be293887c813702dc00cc09b0d8e417400c807b00fa0dc4438409b803202bc3f4809b00f201f4024891721f2035a057c019013605dc6588db8813702bc00cc06b020e45b400c80c900f601fc03c8e2b1aa206546fa401980f60064295809b22da04bc42888f3105d04be00e916d01360064295807b00fa05643fa812f0fe1056640580190a56026c8b6815902f600e4415818383b2465a0bdc07b00fa49a41b986290c5a084c10e87b7220621020acc07b00fa05643e440b18306222204dc0190a8624548b6889900f601e40648d0f0cba066c0ec8e048033006403e809b01620d8c77040b180fa032477540658072148c42c401980321edc04d91d68033166404d801900f201f461d80b1030a05ec473852d11f614440328ce709b234fa032c52d11f601f40c6819700ca153c726419780fa39242a98ee882f701ec03e85310c52403442f40b18b3230ec04d80b100fa3b942ce8eec8163026c00c8599187605ec0c8880b1be606fc0588da909a105ee03c807d19ce169469490831a71026e405809b0bb2175c162817b0c6a16ea0bdc2c51876028a04dc80b0bae026a00cc1970bae006204dd1650bb2026c32e82bd034500660cb880b058a01ec03c9165046e4a6400c8ddf0f6e026c0bd41a19a8a167c38b419780f601f47108197034e3874408880b0cba15340d041a7890e071412c85dc834301ec03c807d00721f7c48183710de61b3487c85170081065e03d807d1c4219742f281bd00f601f40cd8e01030a154c70f418580f601f448a8039201a18a46ef87b68307148c43e417f8dea1172083c01d020e01dc0b9417b9a1234542cf8d1282e7197c58f4107820e1ffc3fa880300f6012440b8ddf0f6e33143a1905d22da41a43f84107820e44aa0b7ccc50f6d05663e2812f8c5a49a2083c107025e217c2798856825f041c913885710be01ec03c87b707120fe46ad81951c61041e6c780ff822e07e2035ce6900d602de05b87bc80d7243403540a38f6e01e403e80a301fe34a469785d70b3a34d2051c7b701f601e403e8d410bae028a07fc0790b3e16846af85d719cd03ee03f80791ab234c2079c52501db148c3d340af815e243a06bc01d103d01ae0358e69015d02de29388ce815f148c467406b9cd2243a013c0270a461604022863d095e02bc0ae837f23ba019c26680bf0b960f5465a91d3007219043b8877b0e8a1bbc37f80ed042601ac5c4929715f101ae0138581008a18f425780af02ba0dfc8ee8067099a35fc76480bf0b96474c32087710e8a38642b5806b02f61872057c027000e01142c080af13a627ec31385cb07b6190465a87710ede1bbc3718759016d02be2918027800e12bc057804513ee273c504835d0c4e19043b886ef0ede1b8c27b862713ce276c01392df20d23c240978cf9035203fc3619039077102be02285810c7a02fc0ae84af06fe47740338d2702ba0114257858106fe477403384cd07aa02bc27b8d7f1d9234441d685db0bc2179413d80d7065209bc596802715b5035e592802715a5019e26284c1098605d40338030815f32d40ae818f17c5011605784f5095e01140ae863d15761dc436d91a9025a359406b8523232a01ba06bc4af008a057431e91a9025a35942ca8dd3157102be257804500eb192c5ba4073803a2952022c0731e060114291807302ba12bc31e812d1aca03643d7818f17fd01ce02280730a4601d427a8133025d01d6312815d095e18f40968d6509ea34b406c8159200d01ce075804582ba12bc003863d008a171403980751556276c1bf812d007a1fca03ad1510ede1b8c3b885c50ada188c0ae8177000e01d400e87af146d01d63778f8720d24b7c387820919f212dc1db810680e7360c5e6404582ba01140c78b2d15b637145f14045831e2f42003c007231a001c0228073031e3a52039c045000e063c61640459cf2001c8bb8dd6800f001c257828900ea2e6c0228cb507aa3c4a022c007095e01d41448b9b015e148c0c78a78800f01cc1448007008901ce003801d03c6001c8d4828b0b0218f42ca821d246641bc2e586d90dc202fc456877b0d3a01ca003c00701ae17140798dc9031e2f6a079c0d7015603ec14585810c7a172c05f801d0c42045c41c80d924a201cc10e800f0fd6447c4c3887b01e6017c159807b1fd2140c24282d5242103ee01c852322322aaa06bc01d0c4219043b78f8f1f3a035a003c00702ba0a24073876f1f1e007449880d781b2027634f854b201501d60ae8289034d011600e8594800f05dc0ae80ab246614940a34005800a009465d889705e219943028775059a03ec25885f100ea07bc13840058f960bc433281f1008a00a43028005000e035c0b9400789020bc404e800701af000c03840079dae09dc13c81ff058a122c6b4816f1b45)) (q (ReplayFast.packedGroup 6 0x1e243c686db0dce1bfc4764095812a149c1a1899e815344947f8848505f21bfc370867b072a0e5c8b38fcb01c206b40544095812a3014088801d150a286410e916d15ce19740ac8b79067a3032088c095180a2864192800711be007454292330b9611fc04b4095812a05645bc8a19003a2a140a5924115ce044436c86db1f1e1bec09741599cd20c9404a8c05095e3a440128bfe812b0c9400e80951509052e7488bfe825f197c606812b9fe2047661b839682230be41889169042631ec602400586d2001204ac09502222b9a04ac26300920252088c0ed0ee21b6c131906f166d02568a48ef507d60252083c399093103ee7aa85531ccd03ce0248d0680bb07b404b816b18ea39f42e8805c81db02ac08e86230c4a3fac5d88c0c81cf30a40038a2a81ab276400e8b2101c62c8c1448a408017002c14f40c38016484205bc00b206102c600588aa815f002c8f940a98016435a053c00b0cd9028e00586968143002c848409b80161a62040c00b049901a6005901880870204021866301560074034852f1f462c8c04b8273131101a66dc8043010208745d880250142198c01d800b0c423e8c03487cf13fe0a7c4f2408181562ec4061876f1f1e028431e801d14de29ac6dc8cb507aa025c6f0808114ca23c401d8193213a14ac3c140818ab629ba021c0ab0be60284055801d1b72026c021808081432ec410980ab003a36e404080ab0be6026e055863d003a27041bf9081126629446f08402810348cc6cb407f82fe34f203ec9eb03b2287203dc21d1a2e459a03cc95d0a4e2c9a03bc9a50a4e2f62035c2d1052901665398527126d01468d58051184601645dc8669183a0074549806b15ea489c6108fcd03f2184c08b84cd1fbe0f5436f8749040a31ac512406b80a245b4611405180a201645dc806b0cd23072035c06b144a001c9198059177217141828c2080d701645dc806b0156442c60e8c6b004d01ae03d8059177223f42f982130076015c0ba8ec280b30074549805900d6308c03b89ab023601e432287710db63f045a0407980f22e140358c230b92225c610407ba216307203cc06b1846016420086430ef61bfc03b8c55135501de0358c23003a016420086430ee21b6c5498077183a31ec109906f168101de0358c2300b2100432187710e8a172c5ef8cc5010a3082035c06b244e49045fd8c2107f2016457a813301a901ae8d88c1680b313cc5fd4051803a2a4a009c01d0025013e6448cc30b4a336201bc62d2159006608b804e802b0c8400a805100320bbc6b940198642163c1778051025600541a8925907d6163c11a88a904720cb431d833f00a9003602a92808017006403587710016047431280e711cd002e01b8875016e01f4006884d1f0e1bc47ea8019219a01ac3b886270dca4b7c050800b014e01648a891690e05016603e884d1f0e1bc4088891a806f00dc02c807b00fa003400c8621201a1794035878720161dc437d8ff5072a0e5c1688553127a20fa02cc07b00fa003400c8621201a01ac3b886e5001602a405392df219a06847f5403780d61e1c41591250bca1dc400c8f8b00ee00dc013852510d601643ce407780d61e1c41591250bca1dc400c8feb00f2016443585cb12e2215a02cc5711b3e204402c83d1224201da03cc01902ba0124435407780ee33a2035c06b0dde01ec03e801d21c901ae37790ff00320c3c36d806b0f9201e48b3882b015617cc885808080f31bbc87f806b0f9200641878077042631ec01d808100ce13341ea8cb5031e1eda035c30f0dde1b2403c807d21f2026c1318080801b0064006807f01ce0074412806b00f601f443a8373042631ec058821d117e1fb203fc06b015e01fc6e0856f221631ec77a8571112e36f418d92430f6e028c07d40af803201ac257807f001a038c4208627015e172444b87b68163006400680e7123501fe00e806b00fe01dc038407f801a01ac00c84af00fe210465d8d53120502be320801880ff199417a804918f63e8481a910b0ade37041158ef50ae2225c448832d1b7a028a006c06b001a01fc00c84af015e42044818523118502be885807e813701e403e829680ff01fc3e287710dde01f47c387c880ff026c00e807e81371dc4364807d00f20a5c10986ef21fe00642578c7b10d501fe00c84af0ee21b2403c807d102e3cec63d400d803201ac04d800d00cb0094003400d8ee201ac04d86ef015e1dc4377800d21fe4204032400d8ee21d1404d800d2102432a006c019015601dc03d807f00f211541ac8303110e003411682131cea16243db856b0c7218740588e251a92064416440b18c7249641e78030815f160403d807900fa1f2487f87c108aa0d64443800d04aa34dc70b90bb0322405204dc77100521bbc00e8081a20a205a035c0b10092223400e87f900d620bc08387cd0162198c0578fa30f4101ae00e87f9016201244468663015e1e8400c80ab11323e747d187cc803301ac00c80af01d900660408019013600743e0409b80320204076809b0a4a1f7a04dc01901da020404d807b00f2074408d81890d563f5447792410f890066079801d003204bc0a580d8825f03b40e880f3013601ec03c811b03121aac7ea88ef0a4a45b441f410780f201f486840f381e603b404d807b00f201f40e8811b223606243558fd511de45b4024884081e7026c8b6801d0136) (ReplayFast.packedGroup 6 0x1bec09540778ef61bfc3b886ef072e0e543b5836c80b3016403b8005023a12ac8949225089d01e60168aee80ef01e411180770856046c20084fd011e450a03bc0cf00f226a408e80770b9626941f08c7a80ef033c03c89a9176201da067c079135213f44cc89a9134e172403b832f07f204742a484010c861dc436d8745003a24dc06789a50ada3864194873f057607d412386750d65033e024811c80ef007449b80f300ed01e603c80cf005a2692067c079133213cc02c811d082a033c0c089a707f23c7c2e38323192d033e913811c80f303a408e8079082a007491380cf248246fc5708af109e60fe47b785c700922bba074c05912dd01e603c9241023901e600e8a7f09e6047451c8133162e01246ef8a8d151e171c6fe405980b239a4111805101d202ac01d8213249e01e202cc01d00b1047664283c681e7057c4a5407782ba01da074c0f3023a05740748f07182103a6074811d01e6057457782a706fa225c00285c91831047633280f301d239a44d48c1b023a0ddc1758b3f02360a6413d9158823b04747348a23043a2bcc17c80510c5a23dc1558897000a0c9459f85c70ada0c541fb8e72823b39a48da40e9803a39a4548815d151a0074024893881c700b45fb40d78c56136c32b40d585fa1bc437a87730dce1e347fa828117ed026e197815d1d36026c197815d1b7d02a600e8aa081370cbc0ae862701c6007404d86410ede1dec7c780a92305026e197815d003a038c09282d102b2035c04d824101aa179408e40d5865e05742ff86010cc603a462d80d5180903a661280d58aee383a04dc2f905a2189c06a83270e22179407085ff0136198c47f40d7865e0574071801d024a0b4449d8a9d0bda1f0c33180d71fca3204074800482b30ad4159832705f20b9a092c32f02ba189c87190e1072a1bf43b986e71f16049415d833123de136c5414125890a17ac3ae875309fa173208ec08f090503a637e87731f160cbc0ae89711de1038e19780e30c4e03a487083950bca1bf43b98feb0b9225c400240e9803a0cbc0ae80e5000a172401d821325d6460a072c2d11979038e0ae918e81ab0be4313871104fa47bc2a9867b238903362a2800481370c9c388827d090a17ac0d687350135010e02583950b3e010a060c0e1017306b403440438dfa1b9c8f74005803a010c7348004812f18ac3504005800a02e40214005800a2d8406680c10086025c32f800501aa184c30f8637099e2b3408b8fdf0db21b6c7c786fb023a195a06ac0971f9a010a066c043012e197c7d28005178d03060218005018102e6913809781aa010c0668d8116ae0e8c0218ac501ca025c4c0801d237e02e204bcac50086039400e80b905f2033404b811f0db603a48b3916301c5047e3728e0881d32b1402180e5003a02e407481cb0db61bbc8b489fb06fe13a401c40e981ca2b1402183970dfa1b9c00e80b9250604cc04b40e5958a07648cb8531012d03363248005800a033402183a322560dfc73f40cd819a03568b68042819b00145688a03000a00745378043019a00b407140cda2d21b6437180e51645001600280d5003a033451a400581d20bf406a80050c52010c04b801d138219c409985e5066a496c7b140d5800a010c06a80e9005a038c04b856d05f218a44038e8702661b9433d885d0db61bbc387878d0a6e459c4778d3d09763d8c10c82b9049503a600289d91c1a34ec730804281ab010c44e800501aa010c314916d1caa19c455b85e503fa3d8c5da81cb0f0e251c1bf811281ab228c02140cd808649046dd4005800a010c00e916d146a033417d8aa8819b010c8b6801d051600b40718207146a15b431480d50621001606680e901c615b400e862900860014528916905f2035636f86d90e561d2425a90530409033607480e3003a033489287870f121b6c373916901ca2902066c0cd003a010c07480e30cba18a42f2859f0bfe0b441ca86fb0dfa1b6c373916925be2902066c0430cba0e4c197828b01aa17942ff85990192033478c82610931035607480e30ada01ec00e8629224a43840ea8787051a1bbc7c38a40818329ac9138dba817f0d8462c405b8d8a125c2bb85b2808703a402d811f01d2010c3be897a8087016c05580e901c6021402180bf01da1dbc7c787710db6007406a837f0182025c5de8067022e0494266806f2346148c16188d11745035600e80e300b627044ff87af01a9010e02180e2817f038c021800680b7372c02d8159140205ac071821d164241bc36c8f8f017e2f2435b815b17620d220b5c8551c050566701837f1742148c6dc8bbe8297038405b413f9ef63dfc2848e38827700e44038bfc820b03b43b886db011e41ba06fc4af231d01761bc80df07660ea4172404f803a20f2016c669004600b2023c893009d00b6016865d1be2099c326402d8cba442c3608df1047615d400e8049008e214c082802d19d205c2023c05d0cd2197432386110c0a377c2c885410bfe37c4326825d04d639a48b6848d0092372492f90c3247a011a02ec6690cba191c30882bd0bfe1b043268df104d645b4302804900ba47f46b5813f039d0176334865d0c0a377c32386110b22150488592430d8237c411d864d04d639a48b68575003a18f402485810faa214c082802d19d242741b7805c801b0324006412f8276036204ace9117a202545ff41118f0e)))) (q (q (q (ReplayFast.packedGroup 6 0x3e3c1294093938620045218a7922a217148358cb518b2024c3eb838b043e085c0e681d7095612142f4800500ee02841eb8301014d028e00e815d01da1dc43a280ab0076084c05180170b19028e0ae80ab0076084c07687710db61d142c085891cea182c1888a790c72080c6cc401787aa005a049cc5922c21f5a046c1170119023e77c8e08810326dc7b68beb0a3e0204005408d8fd63f040ad86d90cfa1452044cedd0506024a040cc271866372439b8117153e020436c8fc1169902066038dc91f1e18ac6dc819309e101e67f988cc80bb147c005404580ba2ddc0228b650a4e147c291896d00162dd42608dc9099a045c09383431bbe0f5452a89e9012a01d610e810e80bb00b4022cb7b00ba01145bb405d80ba03b43b886db003a295463d821320de2c2a02ec04500e62dda022c63d008a0172039c66900190176039807516f605940c78343012a3d044f48b0b0b8a0aa2022c16509f62dd400e8a55068627a427e800511060c2c5bb80451f3a2df2022c0ab0b8a0114182809480b31fac01c40558c661d92028c4c118760bb424a802a809b045c03740178a3e3904005400d8026442c0098017001a31ea00bc0131b8215bc24682f10cca012492f80510026012442a80170ade47f400e804d231a37042f2839d18ce147402a852b0546002a026cc7b042615bc0268393009218f406c92e500b22f9c515811b0112005400040598cfe00e2028d0130965004e009863d000a04b406484fd1e2d005e27e80048027001427e84af0026002c4b48013095e3fd400b800b0ede1cb428f88a7179d005e2578cec802712bc009913b002e1dbc8c584af186222b451640179fea1e8a009c013002e12bc002866709fa1304356804306f225642d581e500ba404c0cf815b00a2045c15081a480a3451c3f586e11b9a2d3a021c4c10076114c23e4017a10213b406f40138d5a12bc009890d2305004e06c87cb135d002e03c804300b2002c32f801300f2005c55e8051000a15847d28b8316e63aa4040405980f2004c02c8b830016197c00b8abd00a200145b990d30103113490740799cd2002a028c00b0262002c7348043802e01440098b7316fe2af43dd8b0c802700740098043002e28e2021c043003a004c0058a7f0cba014414882fd1489010e0098393003a03442a480510026007420d81828027004c03c804303b2087495f803d001645b4556407980860144005807905f2241c0714079802e01e400540438016010c00b80790086014400580810cbe023c07f8fde8103002c0168c1080b3489c00540438086002c32f8013043a0144046916d0016377c7fb8af10c2615b426784cd022e0f5490283168087004c028821d061e002c02c8177007204bc17d86d91f1e1b8c82e916d012e2bb201ec2f90db9004e005916d002602044758bf500b2010c1bf805115da0be40998e0910ba1b9433d86e7007a14dc36d878d0dfa3f7c8928395072e045c05881cb02a2134c0e78fa91bed0206028801723960764298919723a901f627c80048087004c02883930016287403e90b9232e45b44e8401380a2010c00989d105f2002c32f82911425010e005865f1f46016200bd16d0015004e920800b80a2004c06780590102002c079828b002e2e0457780a31fd6035460c85c9000a0074546811d0086039460840d5819e002c04080f30516016400b8aef167a0bf48eb827b01aa0db208ec059019e004c04080f30516005c0058b8122322bba079c00b019e01640798343023a304462d8bf6823b442c079c00b00b2005c50f409184260cea005c0cf002602043108059004e0d0c2b9809113d61f6c4ee89c500160c1c51040918122016406780130102009c2b980f314720bf452b8343060e2a3c8a8807720d503ce0488081019e004c01386630c4248cc10e91770b960b2c00283051705024606780130102016401385730cc62ab45868a45011b023c8b4408181e6023400980cf00b202044f58289000e15cc52b4081819e0164079818f011a02ac310801301021f6c4ee8a2118b2002c4e2857300f90206067805901e6063c076877b0dfe1dbc7c787770e9e1dc437780ab065e18840bb8289000e15cc5228a8f18b20e5415b900b0bce41ac0eb8091035a0b4c04040f381e6033c07680a38ee21b6c0098b81003a2cf406b8a8c811b033c076876f1f1e01641bf910b011a2fdc6dc90711821023602c837f1b72028c06780ed0ee21d1408e80cf00b2063c310801317ae00e460988eb0016331483580d1011a001208ec0ed0ede3e3c29190711795028e02c837f002636e48d4408186da0dc4305830105fe058c35390390e6a020405185eb00c216a2085c45b08dd035e17d80770621004e0798013023a304400980f301ae009457740d780b207940798013167a007454680cf00a218841bc81130dca1dc43c3810b0c86035c5fb411d81e64704009c11d019e12bc0798012823b033c25780ab003a014402c87ab101a218c003924f0fba084c6bd40f3838e016436085751c2503a61ea83db070e0012067c0cf00b20dfc6dc91bc812f18b47f8809720d219542048334819f03cc8de8005019e0f541c340cf803a2a440678c1b1446087459f82fb237a0c4436f8749040a03a2079cbdd019e306c1ed801d1522288c10e8b3f237a19ac2e380e9860e0c92067c0492379023e36c86db1f1e) (ReplayFast.packedGroup 6 0x148c046409185f2148c01c8ce10396044c08f407f8112036c06680d100c6035c06f8531240e08a4048807e82bb148c06d415981a2054e29180e28277035c040c52301d9001e00380808263001c18f4099800e0262095c0070649048e0038122824b001c256411d800e088a08dc0071961043e00391bc820b001c4104103800e1f9a07fc007112903ce003892481e3001c59c40ed800e3002073c007150d03960038b1481c7001c5c540df800e2b7206ec007141d036e0038a7a81af001c5e940d1800e2dba066c00717c902fe00389948163001c52e40ab800e2932054c007147d029600385ce813f001c561409d800e28a204dc00713e5024e0038a32811b001c57d4089800e2fca042c00716a901ce0038c0e80e3001c6174065800e2c12031c007165d017600389e280a3001c55a4043800e21ca01dc007154d00d60038964804b001c4df401b800e286a00cc007127d004e00389a0801b171c0024007804a00ec0068051009200740098025000e010c3e8400d80a20034055801d0026012400d82e10cc6009400c84ab229e027c768810304aa08fc2c1824f006a11440a98f0b108a113c2678df3045d003601280190092026c003800d108611fa028c00700a200948c7405180a200946e48d0680a301cc07687710db6084c012801d022e083a009c05d00a231ac00c8025007608d404d80ab002501760288c6b004a00640f68007007608d425082e9082a026c1458e5b1ca209741358e4718ee0acc76a80dd06a90146012803b046a1df40038025007608d43e8404f8a2a002a014ce2d1eaa14247a540278982002a012c0251b720094014800d0156001400380f109fa009c5f680a9169e147c03b8792804f00a40068bb1000a13f41bf864f01da1dbc39687770e2602ac02e802700a20fe47ff800b0982382c2d583651c8235e41ea804f093610fa028c029001a006400e8007171e014454e4027803200740038a83004e285a02ec029001a2ec4002800709fa193c076876f0e5a1ddc38980ab10da2cd45a58fff001613042d583651af2013c24d90531f05013e014800d01da1dbc7c786030bca17c40ee8658804b00a400680ed01b61dbc7c787710dde001c8c58025016230c2020c3091d8500a633480cf008219a40678025010a19a400380cf1de618840384025800e013a00cc05d00c600940328379005203b43b886db003a0064037402980c60094003801d005203b43b886db0a4630c453b8fc1022e02fa014c02900c501960128063000e00a48c74025804a018e00687ad00ca0c2c333805d011207941bc806281130074003803b0fa23b3c170888480cb00343348065000e01740738af7007209245fe4085800e462a038c4c100cf02346e4406591b6001c27d86430ede462c7c7907100cd0176003805d2216236c8408ef10c861dbc7c786e300ca019c838918a80cf001c3b04065800e04ec57b405d803a33f4038405181da1dc436d876f1f1e1bbc055809c8083001c6184027800e2ddc5f48b34803f0b7c0444013800e0a1c58040078082001c260805c800f001c2c0801d00ca004c0429081003d004e032800700a200ec1bf85810026009c5b1806702ea0a141b285ab05be0a92042c051007600740428041000e0dfc6dc852301a10216028803b000e0c2403280cd01da1dc43a280411c32182c30380ab0a3e401403bc117014101960208e0b00b901461098051000602946ca856b0b121d243bb80ed21121902028c007044e08cc032805100cf1604761801280a3084c028406584260574028c0ab01da1dc43a290530b190106032800700ce0dfc0c784ed008221fc5b88b6516da3fac3b887451b722da41ba85e519ee46a4028817d0ad1019e0ae800700ca22fc01d821301562dc4584896b249e294c1bd8db90a4a2da2032c06700ca2cc2033c0650082019c03b810502b901de04287af17e1019e032801d14f901960208feb0ede1dec7c786ff00ca402c295806700ee007425f80d880ef0e5c0e58ba680cf3fac17d8077249d01960208feb0ee2001c0328db906860dec01d8a4304261bda032c039008214944ad8085165a48b401c80070a4a256c42d8067099901062c080030156004c23f8026800f001c257801d00ca009404982c10081024e00384af01da1dc4012801d0cca1b6c0558fa10076335404940d58a26002a05fc51d014101960038065095d02c6466900b02b614ac28180a2814f056c051d09d001502866e4800a813b316405f900b0396193c95a40938072148c0494007800e028a049c9db0e1a290a003c093000e4aa404980a701aa03b43b78f8f01be035c00e8007139602740204093816200142b980d501da02ac06f874501261c3405080d713b633140c789e081af1b6c06b40b1860a15cc06a80ed0ef61bfc06f8093016202846d981cb072d028605089e681ab160406a40df8b021dc407680d58026009c067c6630ca212ac1c38db3229e342c0cc8dc9099e067430b82bf0bb502c636d870d043a45a405585c520de2aca050c0a10b0202c40098db900ba13041b38db2816302ac91989d7031e1ebc4f840a7800e27b2050c01d0127063c053809314a6028452d40a794fa2a94050c0171969024e04980a1070e36cc8a783d5039614ac65a9197147a02ac62c40a18b02001400985cb09fa0f6c0768cb51f361dc43b78a4b0dde)) (q (ReplayFast.packedGroup 6 0x3c403180ab0c560d0c28f805d004e087490486fd0f120e5432a82d10bca24f201ac6b7023e056c3c480ac806318ac37d8787072e195432b80e1039a0ad429a80688033004c00c834302ba056200cc15d01a2054c0ae80d1000e0074058803102ca0062018c0cf002500660ae80e505f6026c10e83110dbe1d24102809e802f057400c80430062005c06880cd006a037a00bc019024a00c404b8013002e0dfc0ae80a90a4602440714031812e004c00b805100ae2ec4184801902ba056400c8031021a0492018c12b07f60ff4009801706fe057400c91dd008602a4030800700e2033403c803f0a3e0f4c056852b022600c40c840519762014204bc0190275014600c81150255006600c80168087005c028804301d603c40958c6b02dd0146009815d002e0dfc064815d025a026407a404380260fd4021857922b5005e00980a907ea001c053821d002e0214078807502de04ac02886390b850146028809924f901d60318043043a147c013807500ee1514095831711361b6402880990dc64a0a00bc0a9014e001c10e906f0dbe1d2404b80ff002e0814095808900e603cc36c86e30026147c01385451136201c0324017802e022207fc0970472048a04bc0a9000e029c10e906f0dbe1d2404b8239025605cc73a409f847204aa04bc0a9000e087483786d920ba1b8c7c782fb02ba004c0bb80dd01fe034428f8523004e151404b8075013e226c09540dda0de1b6c37d86d91f1e1adc1ca815b05a202b406b8523197a03b2056c62b0cae14ac29980a2814f02a402e801b012618ac06e851f00ee3f040be87ea80f3201403c852b0a66029a01fc7870f1a1b6c37786ff20de3f0469e88cd072e086401f8119056206a40a540a9803a004c09880cf01ce036c28f816f025602b406d800702ca057407380c9015204b478781331d9204f46e8412f8126001c10e816a823f009c9044075804e01dc26683d507d601d4003411d8a46022208ac16f0275019e0898114803f0354027811d00ce007a01acdc501ad00c601a8030813b087404e410985f218b4388408d81b2023404e4105813a001c06c8039043a19ac1d38172815b46640828027006a349c4194087810e002a026c51f0111010666b843b18d1000e0018ddf0081000e009804d0082000c28d82388007000c0268041015a0f148cc40ad868a0fca026c041000611241f6844300263b0c12881090b7a17ec2fb82771f4204b2020c015009a02b40924015809a04ac056800307aa047c00a83ed07d60334003801d01b204bc45f80ed01c6004c1bf8041012104be00e80d9013a0874102874d0dc204ba08fc11f009a148c068815d8f96004a08fc04d025602b41ea811f003a00541f683eb02ba148c00180df0082004a0aec0070a46036c06e8075022e043c0504015809a005208fc181003a013426781171d260572026c0ad032e1974643811f009a03e400e80d905f2382464d86e4809b01340cb80ad07aa066c616801d01b245ac515880b2319066e08f804d1cd21974643819707aa06745ca801d14be1d7c4bc8fa3099e066c4fa419d823e19746438197003a133c08b819d1fbe3714527419d8db21b8c2918ea4823f01340cb80ad0a820f5404a8bb70cba39a4022811f003a03648df916b13363e8c50a411f9cd2011419780c90aae3cfc2ce85a1064e0bf4781404d9cd219746438197015a013207cc4ef0a6203e2026c02d003a20f4026804517fa41d4749404d833a0be4489811f0db60134267419d972230a46e28b4e832f45b473480ad032e0674016819f15822c040868ae4833f02b40cb83d5033a19746438949003a3e8c26781170a4628dc03a835c833b1974643802d07aa2bdc56b801d01b2149c4a68fa3099e274c0cdc11700e9065e056916d1ded060628e8026815b12ac056417d82b61b6433e80a2815b150400a81f905363f3431b87d5022e197c6438e69003a000c0248cc723463b246bf880b10a6490c02480ad030205c40be8a3d15fe275410e80c91d3905f6006816f02fa2b620c0c095001a2b92056c0ad008a02540068a8318c63022056c171026637ac0c08c5c802b05cc05683e907e2000c2ba8ce91c36005463d417d9eca11a46ad41738256003400340ad9f5202b40b98ca1030237b478f41739f5202b40b9817d1bda3272056c0ad1f52329479981831bda3c8a056cf2f015a3c8c0c68f32815b02b405d8f2f1e6605d43d48ca4818b121c06240e981b6012407480068323009c06a40a5882a0292002c4410009063e21f8004831b107c0024189883a00120c2c4230009060e213800480db01b40024181885200120bfc433000905f6212800482f710640024175887200120b9c43d000905c6279800482df0fe4002416789fe151a005c5190015047622f800a80cf059c005403588c2002a012c13100330d0c009c0130a4e007406d802501ae18ac08e84c10069004e00e8019023a130401280130c5600d6033803480d70124003821d0cc6482436591d700d61f0a0b5c01d007500960128527011100d60318527006905a67a984dd1bc902360b0808c82cb0f6c00240c78896031c002415582aa0012075c0eb00c5058e04e852301b9016602c80d8825318cc094411b823636e20afc0db043a0372087c4ff021d044e0b4800a810313b403f808109da01fc1bf8131024a024628f800b0122) (ReplayFast.packedGroup 6 0x13342679071002a007c08b807d00dd008619785990bca00c400080510bfe17f41718041006a00842cf85a5007a008c023810725220e441a083388047122471a840d079a176a010c5e500a217fc01a804105c618a4010832f026a3b1408b92910722082a010c0010062179401080510bfe00d4020804d0052179c2f4859b0076086c10a803d0046011417c86290b32015402d86e5008e3b2c3b4806d0a6e12e425d80b6807b0be44b8803f120e011201dc2f906221b643718055008900c601880b305f21b647ea86e31f9618a42f485e70042017c2d1824300764a0c37e8789072e0e547f882d5035a0be42a781431fbe1b6439584df0a02030a01dc2f90dca19ec37386db0ed21e3437e91671fbe03f47f88397072a086c0d682d5015e02dc39984b9097a153c29c403185f217940188fcb0dce1bf41ca8051121100c617c80310de21bbc7ea86e70df623a2018c6290bd2179c010805f0b4600c417c85e502223fc401d8b3500a22424047403b8a560be48348d6f02b61bec3b49285096a013a018c2f9062200f493e92071dde1b640d682d520ba1cac26f81d90186141c8348b34804317940108001010200c2014c001009100862f2802905f2179c2f486290bca000404087e300423822014c0010102285a010c67b0dce1e3437e8657072e03041ca40138b3212ac869802b00ce184402885e5057a177435f8013020d005e7608f531d3a3c0479f85a1002e4b8a00fc00b099e184c0334019805e002e1f280690016104c2a08f0b225201d2005c4cb07da00a4224803300a603bc010800b0032066400f400b8146002c0dd849124aa0d3c01d806b00f22e6430a821080a70994041404184da020a01ac261010500ce1358082805300441f28669005242f407b807f0042028a014c01107ca00a40628450805300441f28669217a03dc001807f00ce008402e804300510046029801d006a3ee4034808d02aa00cc0088040811b01a4051807f02a900d60c59136803300d400c91288083000c09f804103060232002c0a1000a028a045c51d20f1018612282b5064d00262b6809104420384049821d05f218b404b805f0012018450286e50dd21c7c3b4874f05b2022c2d486d10dae1b542c2800d0e321ca42a785010a5242cc085409781c202e40484093890a44943c387890db61b9c0bc8fde81230be47f8885d232e1e1c36d9076811b3d9c7b885091c65016e20880bb0196016a044ca7114fa03e451b40878d8a3aa406a4063810e018c0ba818d1951021e6568f3d03063d32031ccaf030a3cfa009c06320263d14009891f0ac900b624a87848027004c7114001805a0002042c1450001020e3c080008043004c01040818ce20002011c023000101fe00988ca80fb37ec00040799f9a000203ac01324ad01ce643800080e33e94000406b9f9e0002034cddf0001019e7fb800080cb191c00040638cbe000202ec6370001015e31a800080a31974000404580260112026c013111d0126009888a8087004c064403f80262e1a01dc01303d100d600981ec8063004c4f7402f83f20002002c013000900ae8b68000803f37d4000401b800200b4614801b001a377c616401b800200b4614801f0002007406c801b0b6200040098c03005a30a432e8b8d02c204cc51581571f4626ca012d23b0795007e0b28be6803705c403e8c028033004c6f781bb02cd005e38580a4802739a40004007800e004c654817f1e7d004e0bd8189195d001e79c8ca703063cd2002c18b03d90006009800118f600140138001000e0fa400b917f005e35ca003c005014200140138007002f020c043400782420bcc0004005800201240874001800e00640008005002e006c00e851f02be018c06e80da8037004c00b8343021d005e00980170686000400d802502ba3e8c06980050032001c075813b06fe3e8c013862b00f200d41688213054a007c13d852b2259006e1bf802702ba02d46b2812702820c646d28066802f000400980cf02c6000400980cf002e00740984017803200140008007043a037403a400580260134000811d00e2007401d8085000e01cc079802700ee15142668fc107aa1b7c36c87490dc6201c032889b025608146358092800300040928013000a001c000801701da033401c801d0a3e00d406c4017802e007429180630a3a006a00bc523003a005c0b9800102ba2ec403f4005802e05cc00380010032084c00280cd003a14940af80bf25de0202002c0070002004c291851f003a001404e80d8802f0004087801d000203ac0138001002e13341ea8007024a006c29181050119006e00380d701b6057c01a4017802600160138001099a3b246bf851b1a22064416185ef0055000600e801b004a36e41838013003a006c073817101d2036c01d8019002e001c095817321e61d0c3a5874d1f1e1c5437f80ad000a063c1cb8193032a053c23680008037006c044851f000e006c0448165007e004c0bb80270236024c0978042803700fc0098177000e00c406b81650a3e009c08d801b043a010e335806b02e500c601f801302ee007400b862b02e200c40218533026e1392021c007006a046c0af4031807e004c00c807902e2005c003851f068600d410e81030086056c46686ef0061010e31580a3015a14ac3c387890f1a1b6c39786ff1f821d5c275403f8026007400c8007010a))) (q (q (ReplayFast.packedGroup 4 0xc011402982d23d0a011cf430faa05a200dc0730999001e14d80068027004c00d801980d201442b0802d005e031c00c80108037004c02180690272006c00f80250356018c71b87a8803701a4266802700ea0b3c3c281aa802f009c0288069099a00b400b87a900c5005e0348605008202f2009c07d028e01f4021830f002e006c009808b0a6602b47a88e650f0e1b6c0a8806e802701f4028815b0026045c010c073099d006e03e80a30142056c08b8012802f0b3c01c92510a560c3c02180170c56195c3c386db00ee01ba00bc05100362bf43348071185202f40168c2d162e00cc02080530ada04cc094801709aa377200ac14d09de00cc0208053088a005a009cdd900b1003e007832f0b32179402885fd0bfe072401a81071cee004c8fe400f801e007419785e512e203642918088801f0084007859f002a12d48e483d521e61d343708c46802b15b417c862922ea409c36c83d51245003e01082f90bd200547e5800f02121b9437386db0dfa459c1ca8187001100560108015001a15b417c86290b3201140b785a90ea21d543b4867b096a12dc19b84d7010e3dba00ac0210ada0be400a832f0c520ccc37286e90ed21d3c2d4804509c212dc26a8dfd0faa028200ac0210ada0be431483330dca19ec36d87690f1a12d41878599008a) (ReplayFast.packedGroup 3 0x1e09c801901ee001c26987a902d9001e03480250022001a006c00100d200340058013008602548698009005e001c14d800319663d4c0c18f4280130074022803915c6300c06c8d2d17fa484c007804b1ec607f488f80610f1a0404004400d80160074009807d15c60364000806917fa02542b6800d00f6021450a400b8026010c0288071012a002c00d807d00722b8c6018bcd001e00dc0ad851f014638dc00b401b80a2007c00d400b808601440328613099e13343ea800b000611240a4401380860144009802300521f54010402980a2019430984cd0886000c01440238026010c02880650c26015c26684cf004a)) (q (ReplayFast.packedGroup 2 0x9c00a84cc800f00042a48003059e02843ea805100e200b40218045012a05340ec80531cce39742d08e3e800700040218dd900a20194003861300061332004c05100ca015c004815500821812004c05100ca184c26680010a92010c2828003000f03ec7a940018086004c005800d00d2025400380010011) (ReplayFast.packedGroup 1 0x1580010a92000c03a92550a9214740024003800e0024000854900060b3c05087d50086))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26915 : (runProg 6 (evenMask 217) (s26915,get4 s26915 0) p26915).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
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
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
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
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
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
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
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
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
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
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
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
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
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
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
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
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h31 h46 h64 h76 h84 h93 h102 h106 h107 h108 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s26915 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4269 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),Z5256,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,(R Z5800 u107 107),Z1788,Z1788⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z7295,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4434 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1049 u53 53),(R Z5383 u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1995 7),(R Z6809 u31 31),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3352,(R Z7491 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z405 1),Z4650,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1254 57),(R Z5498 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u46 Z2296 46),(R Z6908 u31 31),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3620,(R (R Z7701 u31 31) u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u46 Z659 46),Z4995,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1547 u93 93),Z5626,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2560,Z7068,Z2560,Z2560⟩,⟨Z3875,(R Z7852 u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4308,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z884,Z5287,Z884,Z884⟩,⟨Z1824,(R Z5831 u127 127),Z1824,Z1824⟩,⟨(R u57 Z3019 57),Z7340,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4477 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1114,(R Z5407 u127 127),Z1114,Z1114⟩,⟨(R Z2055 u56 56),(R (R Z6844 u28 28) u108 108),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3437,(R Z7568 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u106 Z473 106),(R Z4708 u127 127),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1328,(R Z5530 u93 93),Z1328,Z1328⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6949 u28 28),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3689,(R Z7751 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R Z702 u110 110),(R Z5027 u107 107),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1640,(R Z5661 u102 102),Z1640,Z1640⟩,⟨Z2623,(R (R Z7133 u28 28) u108 108),Z2623,Z2623⟩,Z4071⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4347,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z917,(R Z5328 u93 93),Z917,Z917⟩,⟨Z1842,Z6733,Z1842,Z1842⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7417,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4528 u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),Z5437,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6866,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3521,(R (R Z7601 u31 31) u108 108),Z3521,Z3521⟩⟩,⟨⟨(R Z545 u107 107),(R Z4951 u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1375,(R (R Z5565 u93 93) u127 127),Z1375,Z1375⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6980 u116 116),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3763,(R Z7779 u31 31),Z3763,Z3763⟩⟩,⟨⟨(R u71 Z746 71),Z5196,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),(R Z5692 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2664 u116 116),Z7209,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4191⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4388 u93 93) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1001 84),(R Z5352 u102 102),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u117 Z1914 117),(R Z6762 u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 Z3303 126),(R Z7456 u31 31),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4614 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1213 84),(R Z5473 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2204,Z6887,Z2204,Z2204⟩,⟨Z3570,(R Z7649 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z615,(R Z4973 u93 93),Z615,Z615⟩,⟨Z1427,Z5593,Z1427,Z1427⟩,⟨(R (R Z2501 u108 108) u110 110),Z7022,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3824,(R (R Z7813 u108 108) u116 116),Z3824,Z3824⟩⟩,⟨⟨Z798,(R Z5230 u93 93),Z798,Z798⟩,⟨(R Z1736 u42 42),(R Z5732 u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z7261 u31 31) u108 108),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z4228⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4279 u107 107),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z851 65),(R Z5261 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1794,(R (R Z5806 u107 107) u127 127),Z1794,Z1794⟩,⟨(R u57 Z2941 57),Z7308,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z267,Z4443,Z267,Z267⟩,⟨(R Z1070 u93 93),(R (R Z5389 u107 107) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2010 71),(R Z6816 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3373,Z7506,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z422 65),Z4656,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),(R (R Z5510 u93 93) u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,Z6919,Z2310,Z2310⟩,⟨Z3642,Z7720,Z3642,Z3642⟩⟩,⟨⟨(R Z673 u30 30),(R Z5001 u127 127),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5633,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7076,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4314 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z892 84),Z5296,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1828,(R Z5842 u127 127),Z1828,Z1828⟩,⟨(R u57 Z3029 57),(R Z7363 u31 31),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4482,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1126 u118 118),(R Z5419 u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u120 Z2064 120),(R Z6849 u31 31),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3449,Z7582,Z3449,Z3449⟩⟩,⟨⟨(R u106 Z486 106),(R Z4926 u102 102),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R Z1338 u122 122),(R (R Z5535 u93 93) u102 102),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u46 (R Z2370 u42 42) 46),Z6959,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3696,(R (R Z7757 u28 28) u116 116),Z3696,Z3696⟩⟩,⟨⟨(R u7 Z707 7),Z5034,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1649,(R Z5674 u107 107),Z1649,Z1649⟩,⟨Z2637,(R Z7154 u108 108),Z2637,Z2637⟩,(R Z4080 u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4364,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z940 u20 20),(R Z5334 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1857,Z6742,Z1857,Z1857⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7425 u31 31),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4535 u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),Z5447,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),(R Z6870 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3528,(R Z7614 u108 108),Z3528,Z3528⟩⟩,⟨⟨(R u12 Z551 12),(R Z4955 u102 102),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1386,(R (R Z5571 u93 93) u127 127),Z1386,Z1386⟩,⟨Z2454,(R Z6995 u28 28),Z2454,Z2454⟩,⟨Z3780,(R Z7784 u31 31),Z3780,Z3780⟩⟩,⟨⟨Z754,Z5206,Z754,Z754⟩,⟨(R u65 Z1698 65),(R Z5707 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2674,Z7221,Z2674,Z2674⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4396 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1008 84),Z5357,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u46 Z1933 46),(R Z6777 u116 116),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z3317,Z7462,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4620 u107 107) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5479 u107 107),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2213,(R Z6891 u28 28),Z2213,Z2213⟩,⟨Z3577,(R (R Z7656 u31 31) u108 108),Z3577,Z3577⟩⟩,⟨⟨Z632,Z4979,Z632,Z632⟩,⟨(R u84 Z1438 84),(R Z5601 u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2506 u108 108) u110 110),Z7037,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3835,(R Z7823 u108 108),Z3835,Z3835⟩⟩,⟨⟨(R Z805 u76 76),(R Z5238 u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u106 Z1746 106),(R Z5738 u102 102),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2843,(R Z7270 u116 116),Z2843,Z2843⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4286,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z859,(R (R Z5267 u102 102) u127 127),Z859,Z859⟩,⟨(R Z1816 u107 107),Z5817,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2955 121),(R Z7322 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z271,Z4452,Z271,Z271⟩,⟨Z1082,Z5395,Z1082,Z1082⟩,⟨(R u71 Z2018 71),(R Z6825 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3382,(R Z7520 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z430 65),Z4668,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5515 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2339,Z6926,Z2339,Z2339⟩,⟨Z3651,(R (R Z7734 u28 28) u31 31),Z3651,Z3651⟩⟩,⟨⟨Z683,(R Z5006 u102 102),Z683,Z683⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5642 u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7097 u28 28),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4320,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z901 84),(R Z5306 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1832,(R Z5856 u127 127),Z1832,Z1832⟩,⟨(R u57 Z3033 57),(R Z7379 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4493,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R Z5425 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 Z2076 120),(R Z6853 u31 31),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3498,(R Z7591 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u12 Z500 12),Z4939,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R (R Z5541 u93 93) u102 102) u127 127),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2407,Z6965,Z2407,Z2407⟩,⟨Z3722,(R (R Z7763 u28 28) u108 108),Z3722,Z3722⟩⟩,⟨⟨(R u7 Z720 7),Z5040,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1654,Z5680,Z1654,Z1654⟩,⟨Z2656,(R (R Z7168 u108 108) u116 116),Z2656,Z2656⟩,Z4095⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4371 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z947 84),Z5340,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z6746 u116 116),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R Z7442 u116 116),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨Z334,(R Z4548 u102 102),Z334,Z334⟩,⟨Z1182,(R Z5453 u127 127),Z1182,Z1182⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6878 u108 108),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3546,(R Z7621 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u12 Z559 12),Z4961,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1390,(R Z5579 u93 93),Z1390,Z1390⟩,⟨Z2459,(R Z7003 u31 31),Z2459,Z2459⟩,⟨Z3786,(R (R Z7791 u31 31) u108 108),Z3786,Z3786⟩⟩,⟨⟨(R u12 Z770 12),Z5214,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u65 Z1704 65),(R (R Z5720 u102 102) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2692 u20 20) u56 56),(R (R Z7248 u28 28) u31 31),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,Z4206⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4415 u93 93),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5364 u102 102) u107 107),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1977,Z6787,Z1977,Z1977⟩,⟨Z3322,(R Z7472 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z366 71),Z4631,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5483,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2250,Z6895,Z2250,Z2250⟩,⟨Z3593,Z7667,Z3593,Z3593⟩⟩,⟨⟨(R Z649 u93 93),Z4984,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z5607 u102 102) u127 127),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7044 u31 31),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3859,(R Z7830 u116 116),Z3859,Z3859⟩⟩,⟨⟨(R Z810 u76 76),Z5242,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u106 Z1758 106),(R (R Z5746 u102 102) u127 127),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7278,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,Z4255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4294,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,(R Z5280 u107 107),Z873,Z873⟩,⟨Z1820,Z5823,Z1820,Z1820⟩,⟨(R u121 Z2962 121),(R Z7334 u31 31),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4467 u127 127),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1103,Z5401,Z1103,Z1103⟩,⟨(R u71 Z2023 71),(R Z6837 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3388,(R Z7532 u31 31),Z3388,Z3388⟩⟩,⟨⟨(R u12 Z443 12),Z4688,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1316,(R (R Z5523 u93 93) u107 107),Z1316,Z1316⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6937 u31 31),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3663,(R (R (R Z7739 u28 28) u31 31) u116 116),Z3663,Z3663⟩⟩,⟨⟨Z690,(R Z5021 u107 107),Z690,Z690⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5655 u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z7119 u31 31),Z2613,Z2613⟩,Z4060⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4340,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z905 84),Z5319,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1836,(R Z6722 u31 31),Z1836,Z1836⟩,⟨(R u121 Z3059 121),(R (R Z7393 u108 108) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4510 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R Z5432 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2097 57),(R Z6859 u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3505,(R (R Z7595 u28 28) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R Z540 u76 76),Z4945,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R Z5557 u93 93) u107 107),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2423,(R Z6973 u31 31),Z2423,Z2423⟩,⟨Z3753,(R (R Z7772 u31 31) u108 108),Z3753,Z3753⟩⟩,⟨⟨(R u71 Z739 71),(R Z5046 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1658,(R Z5686 u127 127),Z1658,Z1658⟩,⟨(R Z2660 u116 116),Z7196,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4104⟩⟩,⟨⟨⟨Z88,(R (R Z4379 u93 93) u102 102),Z88,Z88⟩,⟨Z969,Z5345,Z969,Z969⟩,⟨(R Z1894 u53 53),Z6757,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),(R Z7450 u28 28),(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4594 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5458 u102 102),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2194,(R Z6883 u116 116),Z2194,Z2194⟩,⟨Z3563,Z7637,Z3563,Z3563⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4967 u93 93),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1421,(R Z5589 u107 107),Z1421,Z1421⟩,⟨Z2472,Z7016,Z2472,Z2472⟩,⟨Z3800,(R Z7799 u108 108),Z3800,Z3800⟩⟩,⟨⟨(R u12 Z777 12),(R Z5223 u93 93),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1718,(R Z5726 u102 102),Z1718,Z1718⟩,⟨(R u117 Z2764 117),(R Z7254 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,(R Z4220 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4422,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5368 u102 102),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1987 7),(R Z6797 u31 31),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3337,(R Z7483 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z370 71),(R Z4646 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1239 57),Z5489,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u12 Z2260 12),(R Z6899 u116 116),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3614,(R Z7691 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z653,(R Z4990 u127 127),Z653,Z653⟩,⟨(R u126 Z1542 126),(R Z5620 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2547 121),Z7054,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3863,Z7836,Z3863,Z3863⟩⟩,⟨⟨(R u1 Z819 1),(R Z5249 u107 107),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1773,(R Z5794 u107 107),Z1773,Z1773⟩,⟨(R u120 Z2913 120),(R Z7285 u116 116),(R u120 Z2913 120),(R u120 Z2913 120)⟩,Z4263⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4271 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R Z5257 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,(R (R Z5801 u107 107) u127 127),Z1790,Z1790⟩,⟨(R u120 (R Z2928 u118 118) 120),Z7296,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4436 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1053 117),(R Z5384 u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1996 7),Z6811,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3353,(R Z7492 u31 31),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z415 65),Z4651,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1265 121),(R Z5502 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 Z2299 46),Z6911,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3633,Z7712,Z3633,Z3633⟩⟩,⟨⟨(R u46 Z661 46),Z4996,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1584,Z5627,Z1584,Z1584⟩,⟨Z2564,Z7070,Z2564,Z2564⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4310 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z885 u20 20),Z5290,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1825,(R Z5837 u127 127),Z1825,Z1825⟩,⟨(R u57 Z3020 57),Z7347,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4478 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1116,Z5410,Z1116,Z1116⟩,⟨(R Z2056 u56 56),(R Z6845 u28 28),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3443,(R Z7569 u31 31),Z3443,Z3443⟩⟩,⟨⟨(R u106 Z476 106),(R Z4730 u127 127),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1331,(R (R Z5531 u93 93) u127 127),Z1331,Z1331⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6950 u31 31),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3690,(R (R Z7752 u28 28) u116 116),Z3690,Z3690⟩⟩,⟨⟨(R Z703 u110 110),Z5029,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1643,(R (R Z5662 u102 102) u127 127),Z1643,Z1643⟩,⟨Z2626,(R (R Z7135 u28 28) u116 116),Z2626,Z2626⟩,Z4074⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4348,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z932,(R (R Z5329 u93 93) u102 102),Z932,Z932⟩,⟨Z1845,(R Z6738 u28 28),Z1845,Z1845⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7419 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4531 u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),Z5441,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6867 u116 116),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3522,(R Z7602 u31 31),Z3522,Z3522⟩⟩,⟨⟨(R u12 Z547 12),(R Z4952 u93 93),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1381,(R Z5566 u93 93),Z1381,Z1381⟩,⟨(R Z2451 u127 127),(R Z6983 u31 31),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3775,(R (R Z7780 u31 31) u116 116),Z3775,Z3775⟩⟩,⟨⟨(R u71 Z748 71),(R Z5197 u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),Z5696,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,(R Z7217 u28 28),Z2665,Z2665⟩,Z4192⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4392 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1002 84),(R Z5354 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1919 u102 102),(R Z6770 u31 31),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z7457 u31 31) u108 108),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4616 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5474 u107 107),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2207,Z6888,Z2207,Z2207⟩,⟨Z3572,(R (R Z7650 u28 28) u116 116),Z3572,Z3572⟩⟩,⟨⟨Z621,(R Z4974 u93 93),Z621,Z621⟩,⟨(R u84 Z1429 84),Z5596,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z7023 u108 108),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3825,Z7818,Z3825,Z3825⟩⟩,⟨⟨Z799,(R Z5233 u93 93),Z799,Z799⟩,⟨(R Z1738 u42 42),(R Z5733 u102 102),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7262 u31 31),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z4229⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4280 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R Z5262 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1813 u107 107),(R Z5809 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2946 57),Z7309,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z268,Z4445,Z268,Z268⟩,⟨Z1076,Z5390,Z1076,Z1076⟩,⟨(R u71 Z2012 71),Z6817,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3375,(R Z7510 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z424 65),Z4665,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),(R (R Z5512 u93 93) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2332,Z6920,Z2332,Z2332⟩,⟨Z3644,(R Z7721 u116 116),Z3644,Z3644⟩⟩,⟨⟨Z679,(R (R Z5003 u102 102) u107 107),Z679,Z679⟩,⟨(R (R Z1602 u93 93) u127 127),Z5636,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7078 u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4315 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z894 84),(R Z5297 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1829,Z5845,Z1829,Z1829⟩,⟨(R u57 Z3030 57),(R Z7364 u31 31),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4484,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1127 u118 118),(R (R Z5420 u93 93) u102 102),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u120 Z2073 120),(R Z6850 u31 31),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3454,(R (R Z7588 u28 28) u31 31),Z3454,Z3454⟩⟩,⟨⟨(R Z487 u76 76),Z4929,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1339 u122 122),(R (R Z5536 u93 93) u102 102),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2401,(R Z6961 u28 28),Z2401,Z2401⟩,⟨Z3701,(R Z7758 u28 28),Z3701,Z3701⟩⟩,⟨⟨(R u7 Z710 7),(R Z5035 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1650,(R Z5675 u107 107),Z1650,Z1650⟩,⟨Z2651,(R Z7156 u116 116),Z2651,Z2651⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4366 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z942 u20 20),(R Z5335 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1865 u108 108) u116 116),Z6743,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R (R Z3120 u108 108) u122 122),Z7428,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4536 u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),Z5448,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u106 Z2171 106),(R Z6872 u116 116),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3530,Z7615,Z3530,Z3530⟩⟩,⟨⟨(R u12 Z553 12),Z4958,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1387,(R Z5572 u93 93),Z1387,Z1387⟩,⟨(R u46 Z2455 46),(R (R Z6997 u28 28) u108 108),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3782,(R (R Z7785 u31 31) u116 116),Z3782,Z3782⟩⟩,⟨⟨Z758,(R Z5207 u127 127),Z758,Z758⟩,⟨(R u65 Z1700 65),(R (R Z5717 u102 102) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2680,(R Z7223 u108 108),Z2680,Z2680⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨Z141,(R Z4399 u93 93),Z141,Z141⟩,⟨(R u84 Z1010 84),Z5358,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1937,(R Z6783 u28 28),Z1937,Z1937⟩,⟨Z3318,Z7468,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z363 71),Z4621,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1223 120),(R (R Z5480 u107 107) u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2214,(R Z6892 u31 31),Z2214,Z2214⟩,⟨Z3579,(R Z7657 u31 31),Z3579,Z3579⟩⟩,⟨⟨Z638,(R Z4980 u102 102),Z638,Z638⟩,⟨(R Z1443 u76 76),(R Z5602 u102 102),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2507,Z7038,Z2507,Z2507⟩,⟨Z3841,(R Z7825 u116 116),Z3841,Z3841⟩⟩,⟨⟨(R Z806 u76 76),Z5239,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u106 Z1752 106),(R Z5741 u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7274 u108 108),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4287,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,(R Z5277 u107 107),Z864,Z864⟩,⟨(R Z1817 u107 107),Z5818,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2956 121),(R Z7323 u31 31),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z287,Z4462,Z287,Z287⟩,⟨Z1088,(R Z5396 u127 127),Z1088,Z1088⟩,⟨(R u71 Z2019 71),Z6832,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3384,(R Z7525 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z431 65),(R Z4670 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5516 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6930 u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3656,(R (R Z7735 u28 28) u31 31),Z3656,Z3656⟩⟩,⟨⟨Z684,(R Z5007 u102 102),Z684,Z684⟩,⟨Z1606,Z5645,Z1606,Z1606⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7101,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z4056⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4322,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z902 84),(R Z5312 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1833,(R Z5862 u127 127),Z1833,Z1833⟩,⟨(R u57 Z3034 57),(R Z7381 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4494,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R Z5426 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2078 u102 102),(R (R Z6854 u31 31) u116 116),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3500,(R Z7592 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u12 Z503 12),Z4940,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5552 u93 93) u107 107),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2413,(R Z6969 u116 116),Z2413,Z2413⟩,⟨Z3743,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3743,Z3743⟩⟩,⟨⟨(R u7 Z723 7),(R Z5041 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1655,Z5681,Z1655,Z1655⟩,⟨Z2657,Z7182,Z2657,Z2657⟩,Z4099⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4372 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z948 84),(R Z5341 u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1870 u108 108) u116 116),Z6749,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7444 u28 28) u31 31),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4550 u102 102) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1184,(R (R Z5455 u102 102) u107 107),Z1184,Z1184⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R Z6879 u108 108) u116 116),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3547,(R Z7630 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u12 Z561 12),Z4964,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1391,(R (R Z5580 u93 93) u127 127),Z1391,Z1391⟩,⟨Z2461,(R (R Z7005 u31 31) u108 108),Z2461,Z2461⟩,⟨Z3789,(R (R (R Z7792 u31 31) u108 108) u116 116),Z3789,Z3789⟩⟩,⟨⟨(R u12 Z771 12),Z5215,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1706,(R (R Z5723 u102 102) u107 107),Z1706,Z1706⟩,⟨(R u117 Z2757 117),(R Z7250 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,(R Z4210 u102 102)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4416 u93 93),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5365 u102 102),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1981 7),(R Z6789 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3326,Z7474,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z367 71),Z4632,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5486,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u12 Z2251 12),Z6896,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3594,Z7673,Z3594,Z3594⟩⟩,⟨⟨(R Z650 u93 93),Z4985,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5617 u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),Z7047,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3860,Z7831,Z3860,Z3860⟩⟩,⟨⟨Z811,Z5245,Z811,Z811⟩,⟨(R Z1761 u102 102),(R (R Z5752 u102 102) u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u120 Z2858 120),(R Z7279 u108 108),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4295,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z881,(R Z5283 u107 107),Z881,Z881⟩,⟨Z1821,Z5826,Z1821,Z1821⟩,⟨(R u121 Z2963 121),Z7337,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4468 u127 127),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1107,(R Z5402 u127 127),Z1107,Z1107⟩,⟨Z2030,(R (R Z6839 u28 28) u31 31),Z2030,Z2030⟩,⟨Z3390,(R Z7533 u31 31),Z3390,Z3390⟩⟩,⟨⟨(R u12 Z452 12),(R Z4691 u127 127),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1320,(R Z5525 u93 93),Z1320,Z1320⟩,⟨(R Z2347 u125 125),Z6939,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3665,(R (R Z7744 u28 28) u108 108),Z3665,Z3665⟩⟩,⟨⟨Z692,(R Z5022 u107 107),Z692,Z692⟩,⟨Z1635,(R Z5656 u102 102),Z1635,Z1635⟩,⟨Z2614,Z7122,Z2614,Z2614⟩,Z4064⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4341,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z906 84),Z5320,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1837,Z6725,Z1837,Z1837⟩,⟨(R (R Z3069 u107 107) u127 127),Z7405,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4518 u102 102) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R Z5434 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2099 57),(R Z6861 u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3506,(R Z7596 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4946,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1372,(R Z5559 u93 93),Z1372,Z1372⟩,⟨Z2429,Z6975,Z2429,Z2429⟩,⟨Z3754,(R Z7776 u31 31),Z3754,Z3754⟩⟩,⟨⟨(R u71 Z740 71),Z5049,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1663 1),Z5687,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2661 u116 116),(R Z7198 u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4114⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4380 u93 93) u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z997 84),Z5347,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1897 u53 53),Z6758,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R Z3237 u31 31) u61 61),(R (R Z7451 u28 28) u116 116),(R (R Z3237 u31 31) u61 61),(R (R Z3237 u31 31) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4596 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5459 u102 102),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2196,Z6884,Z2196,Z2196⟩,⟨Z3564,(R Z7641 u116 116),Z3564,Z3564⟩⟩,⟨⟨Z599,(R (R Z4968 u93 93) u102 102),Z599,Z599⟩,⟨(R u84 Z1422 84),Z5590,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2488,(R Z7018 u108 108),Z2488,Z2488⟩,⟨Z3818,(R Z7801 u116 116),Z3818,Z3818⟩⟩,⟨⟨Z787,(R (R Z5224 u93 93) u102 102),Z787,Z787⟩,⟨Z1724,(R Z5727 u102 102),Z1724,Z1724⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z7255 u28 28) u116 116),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z4221⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4426 u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,(R Z5371 u102 102),Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z6800,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3339,(R (R Z7484 u108 108) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z387,(R Z4647 u127 127),Z387,Z387⟩,⟨(R u57 Z1242 57),Z5492,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u12 Z2261 12),Z6900,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3615,(R (R Z7693 u28 28) u108 108),Z3615,Z3615⟩⟩,⟨⟨Z654,(R Z4991 u102 102),Z654,Z654⟩,⟨(R u126 Z1544 126),(R Z5623 u107 107),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2548 121),Z7056,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3864,(R (R Z7838 u108 108) u116 116),Z3864,Z3864⟩⟩,⟨⟨(R u1 Z823 1),Z5251,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1779,(R (R Z5795 u107 107) u127 127),Z1779,Z1779⟩,⟨(R u120 Z2914 120),(R Z7287 u108 108),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z4264⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4272 u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R (R Z5259 u102 102) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1791,(R Z5802 u107 107),Z1791,Z1791⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),(R Z7298 u31 31),(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4440,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1056 117),(R Z5385 u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1997 7),Z6812,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3359,Z7495,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z418 65),Z4653,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),(R Z5508 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2304 46),Z6917,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3635,Z7718,Z3635,Z3635⟩⟩,⟨⟨Z663,Z4997,Z663,Z663⟩,⟨Z1585,(R Z5631 u127 127),Z1585,Z1585⟩,⟨Z2576,(R Z7072 u28 28),Z2576,Z2576⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4311 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z887 u20 20),(R Z5291 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1826,Z5838,Z1826,Z1826⟩,⟨(R u57 Z3021 57),(R Z7356 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4479 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1124 u118 118),(R Z5411 u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2061,(R (R Z6846 u28 28) u116 116),Z2061,Z2061⟩,⟨Z3446,Z7572,Z3446,Z3446⟩⟩,⟨⟨(R u106 Z484 106),(R Z4732 u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1336 u122 122),(R (R (R Z5533 u93 93) u102 102) u107 107),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6953,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3691,(R Z7754 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R Z704 u110 110),Z5030,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1644,(R Z5672 u107 107),Z1644,Z1644⟩,⟨Z2632,(R Z7139 u31 31),Z2632,Z2632⟩,Z4075⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4352,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z935,(R Z5332 u93 93),Z935,Z935⟩,⟨Z1848,(R Z6739 u31 31),Z1848,Z1848⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7420,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4532 u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R Z5443 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6868,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3524,(R (R Z7603 u31 31) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u12 Z548 12),Z4953,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1384,(R Z5567 u93 93),Z1384,Z1384⟩,⟨(R (R Z2452 u107 107) u127 127),Z6986,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3776,(R Z7782 u31 31),Z3776,Z3776⟩⟩,⟨⟨(R u71 Z749 71),Z5200,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),(R Z5697 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2668,(R Z7218 u31 31),Z2668,Z2668⟩,Z4195⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4393 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1004 84),Z5355,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1925,Z6773,Z1925,Z1925⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7458 u31 31),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4618 u107 107) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u120 Z1217 120),(R Z5475 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2210,Z6889,Z2210,Z2210⟩,⟨Z3574,(R Z7653 u31 31),Z3574,Z3574⟩⟩,⟨⟨Z626,(R Z4977 u93 93),Z626,Z626⟩,⟨(R u84 Z1431 84),(R (R Z5599 u102 102) u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z7025 u116 116),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3830,(R Z7819 u108 108),Z3830,Z3830⟩⟩,⟨⟨Z800,Z5235,Z800,Z800⟩,⟨(R u106 Z1740 106),(R Z5736 u102 102),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2825,(R (R Z7263 u31 31) u116 116),Z2825,Z2825⟩,Z4234⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4284,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R Z5263 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1814,(R (R Z5810 u107 107) u127 127),Z1814,Z1814⟩,⟨(R u57 Z2947 57),(R Z7311 u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z269,Z4447,Z269,Z269⟩,⟨Z1077,Z5391,Z1077,Z1077⟩,⟨(R u71 Z2013 71),(R Z6820 u31 31),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3378,(R Z7513 u31 31),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z427 65),Z4666,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1282 u93 93),(R Z5513 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2334,Z6921,Z2334,Z2334⟩,⟨Z3645,Z7722,Z3645,Z3645⟩⟩,⟨⟨Z680,(R Z5004 u102 102),Z680,Z680⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5637 u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7080 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4316 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z895,Z5298,Z895,Z895⟩,⟨Z1830,(R Z5846 u127 127),Z1830,Z1830⟩,⟨(R u57 Z3031 57),(R (R Z7368 u31 31) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4486,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1128 u118 118),(R Z5423 u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2074,(R Z6851 u31 31),Z2074,Z2074⟩,⟨Z3489,(R Z7589 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u12 Z497 12),Z4935,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R Z1340 u122 122),(R (R Z5537 u93 93) u102 102),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2402,(R Z6962 u31 31),Z2402,Z2402⟩,⟨Z3716,(R (R Z7759 u28 28) u108 108),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z714 7),Z5036,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1652,(R Z5678 u107 107),Z1652,Z1652⟩,⟨Z2652,(R Z7159 u108 108),Z2652,Z2652⟩,Z4092⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4367 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z943,(R Z5338 u93 93),Z943,Z943⟩,⟨(R Z1867 u116 116),(R Z6744 u108 108),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),Z7433,(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4546 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),Z5449,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z6874 u108 108),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3531,Z7618,Z3531,Z3531⟩⟩,⟨⟨(R u12 Z555 12),Z4959,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1388,(R Z5575 u93 93),Z1388,Z1388⟩,⟨(R u46 Z2456 46),(R Z6998 u28 28),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3783,(R (R Z7787 u31 31) u108 108),Z3783,Z3783⟩⟩,⟨⟨(R u12 Z764 12),Z5210,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u65 Z1701 65),(R (R Z5718 u102 102) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2689 u20 20) u56 56),Z7232,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z4203⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4400 u93 93),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u84 Z1013 84),Z5361,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u46 Z1939 46),(R Z6784 u31 31),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z3319,(R Z7470 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z364 71),Z4624,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u120 Z1224 120),Z5481,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2248,Z6893,Z2248,Z2248⟩,⟨Z3589,(R (R Z7658 u31 31) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R Z646 u93 93),(R Z4982 u107 107),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5603 u102 102),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u57 Z2509 57),Z7041,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3854,(R Z7827 u108 108),Z3854,Z3854⟩⟩,⟨⟨(R Z807 u76 76),Z5240,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u106 Z1753 106),(R (R Z5742 u102 102) u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7276 u116 116),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,(R Z4251 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4288,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z869,(R Z5278 u107 107),Z869,Z869⟩,⟨Z1818,Z5821,Z1818,Z1818⟩,⟨(R u121 Z2957 121),Z7326,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z290,Z4464,Z290,Z290⟩,⟨(R (R Z1098 u30 30) u54 54),Z5397,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),Z6833,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3385,(R Z7526 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z436,(R Z4671 u127 127),Z436,Z436⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5519 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6931,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3658,(R (R Z7736 u28 28) u31 31),Z3658,Z3658⟩⟩,⟨⟨Z686,(R Z5010 u102 102),Z686,Z686⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z5646 u127 127),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7109 u31 31),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z4057⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4334 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z903 84),Z5315,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1834,(R Z5868 u127 127),Z1834,Z1834⟩,⟨(R u121 Z3046 121),Z7383,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4506,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),(R Z5429 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,Z6856,Z2083,Z2083⟩,⟨Z3501,(R (R Z7593 u28 28) u108 108),Z3501,Z3501⟩⟩,⟨⟨Z519,(R Z4941 u102 102),Z519,Z519⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5553 u93 93) u107 107),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2418,Z6970,Z2418,Z2418⟩,⟨Z3747,(R Z7769 u31 31),Z3747,Z3747⟩⟩,⟨⟨(R u71 Z733 71),Z5042,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1656,Z5682,Z1656,Z1656⟩,⟨Z2658,(R Z7192 u28 28),Z2658,Z2658⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4374 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z952 84),(R Z5343 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1871,(R Z6754 u28 28),Z1871,Z1871⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z7447 u28 28),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4590 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1196,(R Z5456 u102 102),Z1196,Z1196⟩,⟨Z2191,(R Z6880 u108 108),Z2191,Z2191⟩,⟨Z3550,Z7631,Z3550,Z3550⟩⟩,⟨⟨(R u12 Z564 12),(R Z4965 u127 127),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1392,(R (R Z5586 u93 93) u127 127),Z1392,Z1392⟩,⟨Z2463,(R Z7006 u31 31),Z2463,Z2463⟩,⟨Z3792,(R (R Z7794 u31 31) u116 116),Z3792,Z3792⟩⟩,⟨⟨Z774,Z5217,Z774,Z774⟩,⟨Z1712,(R (R (R Z5724 u102 102) u107 107) u127 127),Z1712,Z1712⟩,⟨(R u117 Z2758 117),(R Z7251 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R Z4212 u102 102)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4419 u93 93) u127 127),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5366 u102 102),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1984 7),Z6790,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3327,(R Z7475 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z368 71),Z4642,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u120 Z1228 120),(R Z5487 u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u12 Z2252 12),(R Z6897 u108 108),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3596,(R Z7674 u108 108),Z3596,Z3596⟩⟩,⟨⟨(R Z651 u93 93),Z4986,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u126 Z1539 126),(R Z5618 u107 107),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2542 121),(R Z7049 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3861,(R Z7833 u108 108),Z3861,Z3861⟩⟩,⟨⟨(R u1 Z814 1),(R Z5246 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,(R Z5789 u107 107),Z1765,Z1765⟩,⟨(R u117 Z2863 117),Z7280,(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R Z4259 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4306,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z882,Z5285,Z882,Z882⟩,⟨Z1822,(R Z5827 u127 127),Z1822,Z1822⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7338,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4470 u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1108,Z5403,Z1108,Z1108⟩,⟨Z2052,(R Z6841 u28 28),Z2052,Z2052⟩,⟨Z3430,(R (R Z7535 u31 31) u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u12 Z454 12),Z4704,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1322,(R Z5526 u93 93),Z1322,Z1322⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6940,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3670,(R Z7748 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R Z700 u110 110),(R Z5023 u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1637,(R Z5657 u102 102),Z1637,Z1637⟩,⟨Z2619,(R (R Z7128 u28 28) u31 31),Z2619,Z2619⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4342,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z907,Z5322,Z907,Z907⟩,⟨Z1838,(R Z6727 u108 108),Z1838,Z1838⟩,⟨Z3071,(R Z7413 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4520 u102 102) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),Z5435,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2100 57),Z6864,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3517,(R Z7598 u31 31),Z3517,Z3517⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4947,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1373,(R Z5560 u93 93),Z1373,Z1373⟩,⟨Z2431,Z6976,Z2431,Z2431⟩,⟨Z3756,(R Z7777 u31 31),Z3756,Z3756⟩⟩,⟨⟨(R u71 Z742 71),(R Z5050 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),Z5688,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2662 u116 116),Z7199,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4115⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4386 u93 93) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z998 84),Z5350,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u117 Z1909 117),(R Z6760 u108 108),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7454 u31 31),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4602 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5462 u102 102),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z2198,Z6885,Z2198,Z2198⟩,⟨Z3566,(R Z7646 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z605,(R Z4971 u93 93),Z605,Z605⟩,⟨Z1424,Z5591,Z1424,Z1424⟩,⟨Z2489,(R Z7020 u116 116),Z2489,Z2489⟩,⟨Z3821,(R Z7808 u108 108),Z3821,Z3821⟩⟩,⟨⟨Z788,(R Z5227 u93 93),Z788,Z788⟩,⟨(R Z1734 u42 42),(R Z5730 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7258 u31 31),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z4224⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4427 u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1028,(R (R Z5372 u102 102) u127 127),Z1028,Z1028⟩,⟨(R u7 Z1992 7),(R Z6802 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3341,(R Z7486 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z396 1),(R Z4648 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1248 57),(R Z5493 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u12 Z2262 12),Z6901,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3616,(R (R Z7695 u28 28) u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u46 Z656 46),(R Z4993 u107 107),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u126 Z1545 126),(R (R Z5624 u107 107) u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7057,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3866,(R (R Z7844 u108 108) u116 116),Z3866,Z3866⟩⟩,⟨⟨(R u1 Z825 1),Z5252,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1782,(R Z5796 u107 107),Z1782,Z1782⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R (R Z7288 u108 108) u116 116),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩,Z4266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4278 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z5260 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1792,(R Z5805 u107 107),Z1792,Z1792⟩,⟨(R u57 Z2939 57),Z7301,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4442,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1062 117),(R Z5388 u107 107),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2007 71),(R Z6814 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3372,(R Z7503 u31 31),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z421 65),Z4654,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),(R Z5509 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2308,Z6918,Z2308,Z2308⟩,⟨Z3641,(R Z7719 u108 108),Z3641,Z3641⟩⟩,⟨⟨(R u46 Z665 46),Z5000,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1600 u93 93),Z5632,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7073 u31 31),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4312 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z891 84),Z5292,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1827,Z5841,Z1827,Z1827⟩,⟨(R u57 Z3022 57),(R (R Z7360 u28 28) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4480 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1125 u118 118),(R Z5417 u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u120 Z2062 120),(R Z6848 u31 31),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3447,(R Z7578 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u106 Z485 106),Z4921,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R Z1337 u122 122),(R (R Z5534 u93 93) u102 102),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6957 u116 116),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3694,(R (R Z7755 u28 28) u108 108),Z3694,Z3694⟩⟩,⟨⟨Z705,Z5031,Z705,Z705⟩,⟨Z1646,(R Z5673 u107 107),Z1646,Z1646⟩,⟨Z2634,(R (R Z7141 u31 31) u108 108),Z2634,Z2634⟩,(R Z4079 u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4362,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z938 u20 20),(R Z5333 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1851,Z6741,Z1851,Z1851⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z7421 u116 116),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4534 u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),(R Z5445 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),Z6869,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3527,Z7606,Z3527,Z3527⟩⟩,⟨⟨(R u12 Z550 12),Z4954,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1385,(R Z5570 u93 93),Z1385,Z1385⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6990 u116 116),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3778,(R (R Z7783 u31 31) u108 108),Z3778,Z3778⟩⟩,⟨⟨(R u71 Z751 71),Z5201,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),(R Z5701 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2669,Z7220,Z2669,Z2669⟩,Z4196⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4395 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1007 84),Z5356,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1928,(R Z6775 u108 108),Z1928,Z1928⟩,⟨(R u126 Z3306 126),(R (R Z7459 u31 31) u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4619 u107 107) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1219 84),(R Z5476 u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2212,Z6890,Z2212,Z2212⟩,⟨Z3575,(R Z7654 u31 31),Z3575,Z3575⟩⟩,⟨⟨Z629,(R (R Z4978 u93 93) u127 127),Z629,Z629⟩,⟨(R u84 Z1435 84),(R Z5600 u102 102),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2504 u110 110),(R Z7036 u116 116),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3833,(R Z7821 u116 116),Z3833,Z3833⟩⟩,⟨⟨Z804,(R Z5236 u102 102),Z804,Z804⟩,⟨Z1741,(R (R Z5737 u102 102) u127 127),Z1741,Z1741⟩,⟨Z2842,(R Z7268 u108 108),Z2842,Z2842⟩,Z4245⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4285,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R Z5266 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1815 u107 107),(R (R Z5816 u107 107) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7314,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z270,Z4448,Z270,Z270⟩,⟨Z1079,Z5392,Z1079,Z1079⟩,⟨(R u71 Z2016 71),Z6823,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3380,Z7516,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z428 65),Z4667,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,(R Z5514 u93 93),Z1288,Z1288⟩,⟨Z2336,(R Z6923 u31 31),Z2336,Z2336⟩,⟨Z3649,(R (R Z7733 u28 28) u31 31),Z3649,Z3649⟩⟩,⟨⟨Z681,(R Z5005 u102 102),Z681,Z681⟩,⟨(R Z1604 u127 127),Z5638,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2596,Z7089,Z2596,Z2596⟩,(R Z3971 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4319,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z899,Z5305,Z899,Z899⟩,⟨Z1831,(R Z5852 u127 127),Z1831,Z1831⟩,⟨(R u57 Z3032 57),Z7377,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4490,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,(R Z5424 u93 93),Z1129,Z1129⟩,⟨(R u120 Z2075 120),(R (R Z6852 u31 31) u108 108),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3491,(R Z7590 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u12 Z499 12),(R Z4936 u127 127),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1341,(R (R Z5540 u93 93) u102 102),Z1341,Z1341⟩,⟨Z2404,Z6964,Z2404,Z2404⟩,⟨Z3719,(R (R Z7761 u28 28) u116 116),Z3719,Z3719⟩⟩,⟨⟨(R u7 Z716 7),Z5037,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1653,(R (R Z5679 u107 107) u127 127),Z1653,Z1653⟩,⟨Z2655,(R Z7167 u108 108),Z2655,Z2655⟩,Z4094⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4368 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z945 84),(R (R Z5339 u93 93) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6745,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u126 Z3203 126),Z7438,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4547 u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),Z5452,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z6876 u116 116),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3545,(R Z7619 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u12 Z557 12),Z4960,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1389,(R (R Z5576 u93 93) u127 127),Z1389,Z1389⟩,⟨(R u46 Z2458 46),(R (R Z6999 u28 28) u116 116),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3784,(R Z7788 u31 31),Z3784,Z3784⟩⟩,⟨⟨(R u12 Z769 12),(R Z5211 u102 102),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u65 Z1703 65),(R (R Z5719 u102 102) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2691 u20 20) u56 56),Z7242,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,Z4205⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4403 u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1017 84),(R Z5362 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1947 u54 54),Z6786,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z3321,Z7471,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z365 71),Z4628,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1225 84),Z5482,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u12 Z2249 12),Z6894,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3591,Z7661,Z3591,Z3591⟩⟩,⟨⟨Z647,Z4983,Z647,Z647⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5606 u102 102),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u121 Z2535 121),(R Z7043 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3858,(R (R Z7828 u108 108) u116 116),Z3858,Z3858⟩⟩,⟨⟨(R Z809 u76 76),Z5241,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1754,(R Z5745 u102 102),Z1754,Z1754⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7277,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4291,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z871,(R Z5279 u107 107),Z871,Z871⟩,⟨Z1819,(R Z5822 u127 127),Z1819,Z1819⟩,⟨(R u121 Z2961 121),(R Z7333 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z294,(R Z4466 u127 127),Z294,Z294⟩,⟨(R (R Z1101 u30 30) u54 54),Z5398,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),(R Z6835 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3386,(R Z7528 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z440,Z4687,Z440,Z440⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5521 u93 93) u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6934,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3661,(R (R (R Z7737 u28 28) u31 31) u108 108),Z3661,Z3661⟩⟩,⟨⟨Z689,(R (R Z5011 u102 102) u127 127),Z689,Z689⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R Z5654 u102 102) u107 107),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7112,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z4059⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4336 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z904 84),(R Z5316 u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1835,Z6713,Z1835,Z1835⟩,⟨(R u121 Z3048 121),(R Z7386 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4508,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),Z5431,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),Z6858,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3503,(R Z7594 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z531,Z4944,Z531,Z531⟩,⟨(R Z1365 u28 28),(R (R Z5554 u93 93) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2420,(R Z6972 u28 28),Z2420,Z2420⟩,⟨Z3752,(R Z7770 u31 31),Z3752,Z3752⟩⟩,⟨⟨(R u71 Z736 71),Z5045,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1657,Z5685,Z1657,Z1657⟩,⟨Z2659,(R Z7193 u31 31),Z2659,Z2659⟩,Z4103⟩⟩,⟨⟨⟨Z87,(R Z4375 u93 93),Z87,Z87⟩,⟨Z958,Z5344,Z958,Z958⟩,⟨Z1893,(R Z6755 u31 31),Z1893,Z1893⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R Z7449 u28 28) u108 108),(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4592 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1203 u20 20),(R Z5457 u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2193,(R Z6881 u116 116),Z2193,Z2193⟩,⟨Z3551,(R Z7634 u31 31),Z3551,Z3551⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4966 u93 93),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1393,(R Z5587 u102 102),Z1393,Z1393⟩,⟨(R u46 Z2467 46),Z7010,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3795,Z7798,Z3795,Z3795⟩⟩,⟨⟨(R u12 Z775 12),(R Z5222 u93 93),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1715,(R Z5725 u102 102),Z1715,Z1715⟩,⟨(R u117 Z2761 117),(R (R Z7253 u28 28) u108 108),(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z4218 u107 107)⟩⟩,⟨⟨⟨Z194,(R (R Z4420 u93 93) u127 127),Z194,Z194⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5367 u102 102),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1986 7),(R Z6791 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3333,(R Z7477 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z369 71),Z4644,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1235,Z5488,Z1235,Z1235⟩,⟨Z2259,Z6898,Z2259,Z2259⟩,⟨Z3613,(R Z7676 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z652,Z4989,Z652,Z652⟩,⟨(R u126 Z1541 126),(R Z5619 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7051 u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3862,(R Z7835 u116 116),Z3862,Z3862⟩⟩,⟨⟨(R u1 Z817 1),(R Z5247 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1770,(R Z5790 u107 107),Z1770,Z1770⟩,⟨(R u120 Z2912 120),(R Z7283 u108 108),(R u120 Z2912 120),(R u120 Z2912 120)⟩,(R Z4260 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4307,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,Z5286,Z883,Z883⟩,⟨Z1823,Z5830,Z1823,Z1823⟩,⟨Z3018,(R Z7339 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z298 u102 102),(R Z4472 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1113,Z5406,Z1113,Z1113⟩,⟨(R Z2053 u56 56),(R Z6842 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3433,(R Z7553 u108 108),Z3433,Z3433⟩⟩,⟨⟨Z472,(R Z4706 u127 127),Z472,Z472⟩,⟨Z1326,(R Z5527 u93 93),Z1326,Z1326⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6943,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3672,(R (R Z7750 u28 28) u108 108),Z3672,Z3672⟩⟩,⟨⟨(R Z701 u110 110),(R Z5024 u107 107),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1638,(R Z5658 u102 102),Z1638,Z1638⟩,⟨Z2620,(R Z7131 u28 28),Z2620,Z2620⟩,(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4343,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z915,Z5325,Z915,Z915⟩,⟨Z1839,Z6731,Z1839,Z1839⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7414 u31 31),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4524 u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),Z5436,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2105 u42 42),(R Z6865 u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3519,(R Z7599 u31 31),Z3519,Z3519⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4950,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1374,(R Z5564 u93 93),Z1374,Z1374⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6978 u108 108),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3757,(R (R Z7778 u31 31) u108 108),Z3757,Z3757⟩⟩,⟨⟨(R u71 Z745 71),(R Z5056 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1668 1),Z5691,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2663 u116 116),(R Z7200 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4116⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4387 u93 93) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z999 84),(R Z5351 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u117 Z1911 117),Z6761,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 Z3302 126),(R Z7455 u31 31),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4604 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u120 Z1212 120),(R (R Z5463 u102 102) u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2202,Z6886,Z2202,Z2202⟩,⟨Z3568,(R (R Z7648 u28 28) u108 108),Z3568,Z3568⟩⟩,⟨⟨Z609,(R Z4972 u93 93),Z609,Z609⟩,⟨(R u84 Z1425 84),Z5592,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2500,Z7021,Z2500,Z2500⟩,⟨Z3823,(R Z7810 u116 116),Z3823,Z3823⟩⟩,⟨⟨Z794,(R Z5228 u93 93),Z794,Z794⟩,⟨Z1735,(R (R Z5731 u102 102) u127 127),Z1735,Z1735⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7259 u31 31),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z4227⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4428 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1046 u53 53),(R Z5382 u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1993 7),(R Z6808 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3351,(R Z7488 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z398 1),Z4649,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1253 57),Z5494,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2295,Z6902,Z2295,Z2295⟩,⟨Z3619,(R Z7699 u31 31),Z3619,Z3619⟩⟩,⟨⟨Z657,Z4994,Z657,Z657⟩,⟨(R u126 Z1546 126),Z5625,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7062,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3868,(R (R Z7849 u108 108) u116 116),Z3868,Z3868⟩⟩,⟨⟨(R u65 Z840 65),Z5253,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,(R Z5797 u107 107),Z1787,Z1787⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z7293,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,Z4267⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26915 ok26915)
