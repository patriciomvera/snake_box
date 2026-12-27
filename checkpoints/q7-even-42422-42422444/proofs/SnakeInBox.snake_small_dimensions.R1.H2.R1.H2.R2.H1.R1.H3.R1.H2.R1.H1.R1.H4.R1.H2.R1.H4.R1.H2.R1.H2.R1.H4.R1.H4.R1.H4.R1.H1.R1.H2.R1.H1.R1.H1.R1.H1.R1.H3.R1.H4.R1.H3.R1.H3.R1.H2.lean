import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s38027 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 918828887084204043) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 1080962878158569516) (lf 12013854883) (lf 12013854883)) (node (lf 127008023044291) (lf 1103466580496564236) (lf 127008023044291) (lf 127008023044291)) (node (lf 7449960527) (lf 6124994649384040972300) (lf 7449960527) (lf 7449960527))) (node (node (lf 1269899) (lf 1008918476045942860) (lf 1269899) (lf 1269899)) (node (lf 26941055131661) (lf 8043735278220454035508) (lf 26941055131661) (lf 26941055131661)) (node (lf 936861435992506508) (lf 1103500666028621846) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3195139) (lf 7969741119849947774998) (lf 3195139) (lf 3195139))) (node (node (lf 10403094675) (lf 136350717411356) (lf 10403094675) (lf 10403094675)) (node (lf 7084346957107568115856) (lf 8633995066380284166208) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 122610110881943) (lf 1130512369530224682) (lf 122610110881943) (lf 122610110881943)) (node (lf 3375413) (lf 7453340383171314171946) (lf 3375413) (lf 3375413))) (node (node (lf 120409073885339) (lf 963864889532268588) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094074925) (lf 1080983771698380886) (lf 4094074925) (lf 4094074925)) (node (lf 14967062742) (lf 7305541231908302716936) (lf 14967062742) (lf 14967062742)) (lf 3506539))) (node (node (node (lf 1335431) (lf 864790093561856052) (lf 1335431) (lf 1335431)) (node (lf 99517145063557) (lf 8265060173910305767468) (lf 99517145063557) (lf 99517145063557)) (node (lf 663621) (lf 1130512367516958732) (lf 663621) (lf 663621)) (node (lf 132507124990128) (lf 7231862344203410636812) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 6346382602072256233604) (lf 981902372551442443) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 1117012566435643444) (lf 130304007577741) (lf 130304007577741)) (node (lf 132506252353741) (lf 1130517866014703642) (lf 132506252353741) (lf 132506252353741)) (node (lf 3244301) (lf 8191102050933888303130) (lf 3244301) (lf 3244301))) (node (node (lf 14295408787) (lf 8264952078723155656732) (lf 14295408787) (lf 14295408787)) (node (lf 837768498751226002) (lf 1080983770221985856) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1777753) (lf 1130522265537675312) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 8191246185913173721150) (lf 3547567) (lf 3547567))) (node (node (lf 10478020867438799912972) (lf 1008908582387449914) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1581121) (lf 1117021365078933594) (lf 1581121) (lf 1581121)) (node (lf 123709957996704) (lf 7010456377123196321800) (lf 123709957996704) (lf 123709957996704)) (lf 3416479))) (node (node (node (lf 4630618117) (lf 136351521865739) (lf 4630618117) (lf 4630618117)) (node (lf 97318121824421) (lf 1035951071141036076) (lf 97318121824421) (lf 97318121824421)) (node (lf 99739700883462732043010058) (lf 1103473178103300116) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023603) (lf 7674728317161321299980) (lf 2023603) (lf 2023603))) (node (node (lf 1433739) (lf 1053962168901124186) (lf 1433739) (lf 1433739)) (node (lf 7449600047) (lf 1035933479894253626) (lf 7449600047) (lf 7449600047)) (node (lf 14430150867) (lf 1130525562998865952) (lf 14430150867) (lf 14430150867)) (node (lf 3326235) (lf 8781505950983259668512) (lf 3326235) (lf 3326235))) (node (node (lf 5838659603) (lf 8043645193033766928412) (lf 5838659603) (lf 5838659603)) (node (lf 4228276263) (lf 8265105227498765598796) (lf 4228276263) (lf 4228276263)) (node (lf 52232909840411) (lf 1103496271069052996) (lf 52232909840411) (lf 52232909840411)) (lf 3391829)) (node (node (lf 6375596059) (lf 981901278274338900) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 1130485978969063432) (lf 5033730115) (lf 5033730115)) (node (lf 135805726941383) (lf 7453340364479616499720) (lf 135805726941383) (lf 135805726941383)) (lf 128651921014795))) (node (node (node (lf 581639) (lf 1053944576715079738) (lf 581639) (lf 581639)) (node (lf 90068884532267569981440010) (lf 7527136372163099492404) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1495239061920104516) (lf 1103469879702585366) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 136905708437720) (lf 7231844334202947633172) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 11879456909) (lf 131957099675659) (lf 11879456909) (lf 11879456909)) (node (lf 97318524526761) (lf 1035947773545627706) (lf 97318524526761) (lf 97318524526761)) (node (lf 1098997070630109380) (lf 1103486373450989606) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3326247) (lf 7674728330355460833316) (lf 3326247) (lf 3326247))) (node (node (lf 118757323341960) (lf 1035945572509073436) (lf 118757323341960) (lf 118757323341960)) (node (lf 105015911276715) (lf 1117010369559838804) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826911) (lf 1130517869235929162) (lf 1826911) (lf 1826911)) (lf 3318163)) (node (node (lf 12953329809) (lf 126458870956128) (lf 12953329809) (lf 12953329809)) (node (lf 5704818755) (lf 1103490769484300296) (lf 5704818755) (lf 5704818755)) (node (lf 130307900137643) (lf 5682263784414951669772) (lf 130307900137643) (lf 130307900137643)) (lf 136349911932956)))) (node (node (node (node (lf 548875) (lf 126455380279303) (lf 548875) (lf 548875)) (node (lf 8338730055520019054755) (lf 7896044227642150830124) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035945575395639430) (lf 1103472078054785036) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132507192090799) (lf 7453160222693544607756) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 42333143932933) (lf 136353132675083) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941055082509) (lf 1080980470881746996) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 1130491477735243802) (lf 5436465227) (lf 5436465227)) (node (lf 3285391) (lf 7305766419586253045782) (lf 3285391) (lf 3285391))) (node (node (lf 12013723795) (lf 7527046286976412385308) (lf 12013723795) (lf 12013723795)) (node (lf 8855301943827497287824) (lf 8265096213702441074752) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 122609976631447) (lf 1130525563669954602) (lf 122609976631447) (lf 122609976631447)) (node (lf 3522869) (lf 7969876238833885413418) (lf 3522869) (lf 3522869))) (node (node (lf 981886983818403978) (lf 136350985945132) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4362592315) (lf 1117015867252277334) (lf 4362592315) (lf 4362592315)) (node (lf 53332689952801) (lf 5682263782215928414216) (lf 53332689952801) (lf 53332689952801)) (lf 3342703))) (node (node (node (lf 1597579) (lf 963869285364187188) (lf 1597579) (lf 1597579)) (node (lf 774711505958748292) (lf 1035944474071171116) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 565257) (lf 1130517865075179532) (lf 565257) (lf 565257)) (node (lf 811091) (lf 7969732107153134878732) (lf 811091) (lf 811091))) (node (node (lf 7527046286980775231620) (lf 126458199597142) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062944631225090188) (lf 1117015864970575924) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131956429430988) (lf 1130496975696117792) (lf 131956429430988) (lf 131956429430988)) (node (lf 3260687) (lf 7969849208440028119066) (lf 3260687) (lf 3260687))) (node (node (lf 10537312389) (lf 1116991674103791644) (lf 10537312389) (lf 10537312389)) (node (lf 3557072917) (lf 1117015865775882304) (lf 3557072917) (lf 3557072917)) (node (lf 6510288981) (lf 1103489673596534846) (lf 6510288981) (lf 6510288981)) (node (lf 3195211) (lf 8191327250706466537534) (lf 3195211) (lf 3195211))) (node (node (lf 88521223348365) (lf 954868685393788992) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362592289) (lf 1080992568462622816) (lf 4362592289) (lf 4362592289)) (node (lf 876643) (lf 7305631303900850290696) (lf 876643) (lf 876643)) (lf 3539325))) (node (node (node (lf 11074084997) (lf 954865381221548043) (lf 11074084997) (lf 11074084997)) (node (lf 792726454291169416) (lf 1053968768185483308) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 129206375243971) (lf 1130500273425743892) (lf 129206375243971) (lf 129206375243971)) (node (lf 1859795) (lf 8191264172823892541452) (lf 1859795) (lf 1859795))) (node (node (lf 1140957193) (lf 126458870685792) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 8043699252721969889338) (lf 16040468655) (lf 16040468655)) (node (lf 14698602707) (lf 1130507971080994852) (lf 14698602707) (lf 14698602707)) (node (lf 3178785) (lf 7231871364596804927524) (lf 3178785) (lf 3178785))) (node (node (lf 10134659209) (lf 1080969474154692636) (lf 10134659209) (lf 10134659209)) (node (lf 20938489908) (lf 1035947774753587276) (lf 20938489908) (lf 20938489908)) (node (lf 1558297154224209946) (lf 1103503967650562116) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3539285)) (node (node (lf 1318945) (lf 131955623788628) (lf 1318945) (lf 1318945)) (node (lf 6644392003) (lf 1103472077786349576) (lf 6644392003) (lf 6644392003)) (node (lf 1108016365720846534) (lf 7305793433487435923464) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 837755301926486044))) (node (node (node (lf 1630343) (lf 136351925231674) (lf 1630343) (lf 1630343)) (node (lf 129204227498147) (lf 8265006135112823734324) (lf 129204227498147) (lf 129204227498147)) (node (lf 1495239061920055308) (lf 1130494776001740822) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2056379) (lf 7010510426915794632724) (lf 2056379) (lf 2056379))) (node (node (lf 14026940553) (lf 16644964359) (lf 14026940553) (lf 14026940553)) (node (lf 132503030849705) (lf 1035951072080560186) (lf 132503030849705) (lf 132503030849705)) (node (lf 1098997070629994644) (lf 1130512369261789222) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3260715) (lf 7305766428382346068006) (lf 3260715) (lf 3260715))) (node (node (lf 32437673631771) (lf 1080983767806066716) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004372998078634) (lf 1080983771564163156) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510338127) (lf 1103500669920936016) (lf 6510338127) (lf 6510338127)) (lf 3490145)) (node (node (lf 1008911880453062800) (lf 16108011688) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5704884293) (lf 1103496267042521096) (lf 5704884293) (lf 5704884293)) (node (lf 9224444023324234498218) (lf 6272559594774731063308) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 102265856811066)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053936880133685292) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3557138469) (lf 7527136367765052981292) (lf 3557138469) (lf 3557138469)) (node (lf 4765294601) (lf 1103475376589717516) (lf 4765294601) (lf 4765294601)) (node (lf 131957436268718) (lf 7231817308207136849932) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 81000834017446539126980612) (lf 1008922873824018516) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068316686594672459788) (lf 1035945574119686196) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5302214727) (lf 1130496975293464602) (lf 5302214727) (lf 5302214727)) (node (lf 3383707) (lf 7674728322658879438870) (lf 3383707) (lf 3383707))) (node (node (lf 7748434236364146507923) (lf 8633850931400998748188) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 8043744292016778559552) (lf 3959857203) (lf 3959857203)) (node (lf 135804653068439) (lf 1103489672657010736) (lf 135804653068439) (lf 135804653068439)) (node (lf 3359035) (lf 7674728336952530599984) (lf 3359035) (lf 3359035))) (node (node (lf 18143888236565) (lf 981883686088294452) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228341807) (lf 136355549724758) (lf 4228341807) (lf 4228341807)) (node (lf 1585320401457250336) (lf 7010438362724686807048) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3473779))) (node (node (node (lf 7158066364012550996100) (lf 126455917895732) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1324083581831888902) (lf 8043744281021662281772) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 729097) (lf 1130525561656688652) (lf 729097) (lf 729097)) (node (lf 2023669) (lf 7453250294686092181516) (lf 2023669) (lf 2023669))) (node (node (lf 253963) (lf 136353804279894) (lf 253963) (lf 253963)) (node (lf 3288719399) (lf 1080992565509832756) (lf 3288719399) (lf 3288719399)) (node (lf 131956429430928) (lf 1130507970812559392) (lf 131956429430928) (lf 131956429430928)) (node (lf 3162391) (lf 7010510433512864399392) (lf 3162391) (lf 3162391))) (node (node (lf 14295408773) (lf 8043618171436002656284) (lf 14295408773) (lf 14295408773)) (node (lf 134152566751380) (lf 1080992566315139136) (lf 134152566751380) (lf 134152566751380)) (node (lf 136904298930391) (lf 1130517868430622782) (lf 136904298930391) (lf 136904298930391)) (node (lf 3375437) (lf 7969903274725300846660) (lf 3375437) (lf 3375437))) (node (node (lf 86321998758028) (lf 1053947877196120128) (lf 86321998758028) (lf 86321998758028)) (node (lf 11806208975238779502624) (lf 136355147202666) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15772442819) (lf 7305658325498614562824) (lf 15772442819) (lf 15772442819)) (lf 3441023))) (node (node (node (lf 13221601413) (lf 981886979388424203) (lf 13221601413) (lf 13221601413)) (node (lf 96768366002312) (lf 1117021361991925804) (lf 96768366002312) (lf 96768366002312)) (node (lf 1053954476615417994) (lf 1103490770289606676) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 2040053) (lf 6272568606372032331796) (lf 2040053) (lf 2040053))) (node (node (lf 2214731785) (lf 136354475016203) (lf 2214731785) (lf 2214731785)) (node (lf 12819226791) (lf 8043735281518988918842) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 1130514568150859812) (lf 14698569875) (lf 14698569875)) (node (lf 3178789) (lf 7969759141945038684196) (lf 3178789) (lf 3178789))) (node (node (lf 14563860617) (lf 1035940074950852636) (lf 14563860617) (lf 14563860617)) (node (lf 33539064422427) (lf 136354878554188) (lf 33539064422427) (lf 33539064422427)) (node (lf 122610245066907) (lf 1130514570432561222) (lf 122610245066907) (lf 122610245066907)) (lf 3490135)) (node (node (lf 87046201075363972919820304) (lf 126458199867478) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235326147) (lf 1103475376321282056) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720617126) (lf 7453376393276635529224) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1008892087498440732))) (node (node (node (lf 11342585993) (lf 126456723234880) (lf 11342585993) (lf 11342585993)) (node (lf 129205167022243) (lf 1116998272784269364) (lf 129205167022243) (lf 129205167022243)) (node (lf 130305886871749) (lf 1103486372377247766) (lf 130305886871749) (lf 130305886871749)) (node (lf 16779215084) (lf 8191291198819703324692) (lf 16779215084) (lf 16779215084))) (node (node (lf 7674638256168252833928) (lf 774711505353801756) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030833321) (lf 131956831895610) (lf 132503030833321) (lf 132503030833321)) (node (lf 48934106488855) (lf 1103503965637296166) (lf 48934106488855) (lf 48934106488855)) (node (lf 3457325) (lf 7674728331454972461094) (lf 3457325) (lf 3457325))) (node (node (lf 50031738740763) (lf 1117015863359963164) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227823600260169882) (lf 1117015867118059604) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6376054863) (lf 1103503968992739416) (lf 6376054863) (lf 6376054863)) (lf 3424613)) (node (node (lf 2886000675) (lf 7084360466799689891884) (lf 2886000675) (lf 2886000675)) (node (lf 116561924366530) (lf 1103503963624030216) (lf 116561924366530) (lf 116561924366530)) (node (lf 16175177963) (lf 7305577262904345001996) (lf 16175177963) (lf 16175177963)) (lf 128654135877738)))) (node (node (node (node (lf 1335429) (lf 136350984929291) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 1035933478954729516) (lf 99517145063587) (lf 99517145063587)) (node (lf 729159) (lf 1103486371706159116) (lf 729159) (lf 729159)) (node (lf 132507192107185) (lf 7010483400919983849484) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 95118293049477) (lf 1053958868151468043) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739125925) (lf 8265123228703135580212) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449731143) (lf 1130511268944838682) (lf 7449731143) (lf 7449731143)) (node (lf 3260681) (lf 7010483408616565243930) (lf 3260681) (lf 3260681))) (node (node (lf 46732801187861) (lf 7084360458003596869660) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170915) (lf 1117010368217661504) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061571222) (lf 1130514568956166192) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3522875) (lf 7969876249829001691198) (lf 3522875) (lf 3522875))) (node (node (lf 18143888187405) (lf 131953476304948) (lf 18143888187405) (lf 18143888187405)) (node (lf 12886466746) (lf 1053968771272491098) (lf 12886466746) (lf 12886466746)) (node (lf 123710025113761) (lf 7674521149379438624776) (lf 123710025113761) (lf 123710025113761)) (lf 3187075))) (node (node (node (lf 2483101701) (lf 1053941275965161483) (lf 2483101701) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 8265123224305089069100) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 50032947060803) (lf 1130485979774369812) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007219) (lf 7969786150348663422988) (lf 2007219) (lf 2007219))) (node (node (lf 81605370723245044590002182) (lf 126458467663883) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 7822284280641524072506) (lf 4228243499) (lf 4228243499)) (node (lf 5704933443) (lf 1130514567882424352) (lf 5704933443) (lf 5704933443)) (node (lf 3293463) (lf 7305766425083811184672) (lf 3293463) (lf 3293463))) (node (node (lf 117110136348821) (lf 1116994972638724124) (lf 117110136348821) (lf 117110136348821)) (node (lf 417815) (lf 8634031101774372962380) (lf 417815) (lf 417815)) (node (lf 16711885013) (lf 1130534361105285182) (lf 16711885013) (lf 16711885013)) (node (lf 3490125) (lf 7969930297422576746566) (lf 3490125) (lf 3490125))) (node (node (lf 4228128799) (lf 981896880227827788) (lf 4228128799) (lf 4228128799)) (node (lf 12953567392) (lf 1130480481410842632) (lf 12953567392) (lf 12953567392)) (node (lf 195719646969892) (lf 7305676339897124077576) (lf 195719646969892) (lf 195719646969892)) (lf 85770966892555))) (node (node (node (lf 1105927) (lf 126456319918091) (lf 1105927) (lf 1105927)) (node (lf 58827831894059) (lf 8264979113515059462196) (lf 58827831894059) (lf 58827831894059)) (node (lf 1679437) (lf 1103503964429336596) (lf 1679437) (lf 1679437)) (node (lf 16712130775) (lf 7010456383720266088468) (lf 16712130775) (lf 16712130775))) (node (node (lf 5436088337) (lf 16108011531) (lf 5436088337) (lf 5436088337)) (node (lf 35737416605713) (lf 1117009268303364154) (lf 35737416605713) (lf 35737416605713)) (node (lf 1531272257522515988) (lf 1130534359360454692) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3211559) (lf 7969786163542802956324) (lf 3211559) (lf 3211559))) (node (node (lf 14563942537) (lf 1035944472997429276) (lf 14563942537) (lf 14563942537)) (node (lf 11584834534455804051498) (lf 8265105231896812109908) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1126021967331868826) (lf 1130522267014070342) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3473755)) (node (node (lf 15100813469) (lf 1008926174573494362) (lf 15100813469) (lf 15100813469)) (node (lf 14161633475) (lf 1103486371437723656) (lf 14161633475) (lf 14161633475)) (node (lf 61030076604459) (lf 8191264170624869285896) (lf 61030076604459) (lf 61030076604459)) (lf 1053928083772227612))) (node (node (node (lf 221195) (lf 136352327270407) (lf 221195) (lf 221195)) (node (lf 8633913990596238000266) (lf 1035940076561465396) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724033677) (lf 1130512368188047382) (lf 114912724033677) (lf 114912724033677)) (node (lf 25636356158) (lf 7010483406417541988374) (lf 25636356158) (lf 25636356158))) (node (node (lf 1812127763) (lf 981877088213221404) (lf 1812127763) (lf 1812127763)) (node (lf 106114751733905) (lf 136355549495354) (lf 106114751733905) (lf 106114751733905)) (node (lf 122610110882003) (lf 1130507971483648042) (lf 122610110882003) (lf 122610110882003)) (node (lf 3211569) (lf 7305703380186586021930) (lf 3211569) (lf 3211569))) (node (node (lf 85232590957988797898440714) (lf 1117021360918183964) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4094124061) (lf 1117021364676280404) (lf 4094124061) (lf 4094124061)) (node (lf 123160269373654) (lf 5534653800828964536328) (lf 123160269373654) (lf 123160269373654)) (lf 3359083)) (node (node (lf 11476967587) (lf 8043591158634331406380) (lf 11476967587) (lf 11476967587)) (node (lf 954875284410613892) (lf 1103463281961631756) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16175177901) (lf 8191020978444014092300) (lf 16175177901) (lf 16175177901)) (lf 16644374663))))) (node (node (node (node (node (lf 286725) (lf 954857688062918700) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 1116991675177533484) (lf 15235080355) (lf 15235080355)) (node (lf 117661100425350) (lf 1130488178260787212) (lf 117661100425350) (lf 117661100425350)) (node (lf 7449960495) (lf 6272568601973985820684) (lf 7449960495) (lf 7449960495))) (node (node (lf 1400971) (lf 126457528025099) (lf 1400971) (lf 1400971)) (node (lf 33538124898341) (lf 8265096207105371308084) (lf 33538124898341) (lf 33538124898341)) (node (lf 1062963875027697804) (lf 1130522263792844822) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3219847) (lf 8191102048734865047574) (lf 3219847) (lf 3219847))) (node (node (lf 12013707411) (lf 6641602571436743295004) (lf 12013707411) (lf 12013707411)) (node (lf 8855301943827497320616) (lf 1117004870659440704) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 135804250415303) (lf 1130514568553513002) (lf 135804250415303) (lf 135804250415303)) (node (lf 3424565) (lf 7674701312056231444522) (lf 3424565) (lf 3424565))) (node (node (lf 120409073868947) (lf 981879288041783340) (lf 120409073868947) (lf 120409073868947)) (node (lf 4094074909) (lf 1117012568717344854) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 7453115184498247565320) (lf 1843297) (lf 1843297)) (lf 3539307))) (node (node (node (lf 1597575) (lf 918833285130780683) (lf 1597575) (lf 1597575)) (node (lf 99517413499013) (lf 1035940076024594476) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436383241) (lf 1103492968776024076) (lf 5436383241) (lf 5436383241)) (node (lf 1085498367919390896) (lf 7305649320498383061004) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7526974222789667537028) (lf 981902375839809622) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 792728653582860428) (lf 1035951071677906996) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085556881) (lf 1130525562596212762) (lf 123709085556881) (lf 123709085556881)) (node (lf 3162383) (lf 7010528444612839030810) (lf 3162383) (lf 3162383))) (node (node (lf 99516339626131) (lf 1035926880811122716) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482805) (lf 1117012567240949824) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 1103503966308384816) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227975) (lf 7969903271426765963326) (lf 3227975) (lf 3227975))) (node (node (lf 88521223397525) (lf 1053944578661236794) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362592317) (lf 136355549757530) (lf 4362592317) (lf 4362592317)) (node (lf 1013431976446263456) (lf 7231817306008113594376) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3441021))) (node (node (node (lf 2483200005) (lf 136351522578484) (lf 2483200005) (lf 2483200005)) (node (lf 92919941079177) (lf 8634085127377715462188) (lf 92919941079177) (lf 92919941079177)) (node (lf 99740291233317385855918090) (lf 1130494775867523092) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056419) (lf 7969876222341210996748) (lf 2056419) (lf 2056419))) (node (node (lf 1433735) (lf 136354072682586) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 8633941019886220738618) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 1130534359092019232) (lf 14698586323) (lf 14698586323)) (node (lf 3440925) (lf 7674728328156437577760) (lf 3440925) (lf 3440925))) (node (node (lf 10256777031044682629126) (lf 8265006121918684200988) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4228276247) (lf 1035945575730298956) (lf 4228276247) (lf 4228276247)) (node (lf 50033349713947) (lf 1130517868833275972) (lf 50033349713947) (lf 50033349713947)) (lf 3424597)) (node (node (lf 4228112407) (lf 1008922876038611028) (lf 4228112407) (lf 4228112407)) (node (lf 5570601027) (lf 1130488177992351752) (lf 5570601027) (lf 5570601027)) (node (lf 135805726941351) (lf 7674701293364533772296) (lf 135805726941351) (lf 135805726941351)) (lf 810733703893778460))) (node (node (node (lf 1122439) (lf 131953878720570) (lf 1122439) (lf 1122439)) (node (lf 96218878664867) (lf 7822284277342989189172) (lf 96218878664867) (lf 96218878664867)) (node (lf 12248998395249496195084) (lf 1130491477466808342) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16712106200) (lf 7305631310497920057364) (lf 16712106200) (lf 16712106200))) (node (node (lf 14026940557) (lf 136355146424426) (lf 14026940557) (lf 14026940557)) (node (lf 106114751783085) (lf 8634058113476532584506) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098997070630109332) (lf 1130507971215212582) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3162411) (lf 7969903257133114802212) (lf 3162411) (lf 3162411))) (node (node (lf 118757994446984) (lf 1117010365801742364) (lf 118757994446984) (lf 118757994446984)) (node (lf 105015911276699) (lf 8265123246295321624660) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034775) (lf 1130522267282505802) (lf 53332690034775) (lf 53332690034775)) (lf 3342687)) (node (node (lf 15100813457) (lf 1053965469382164576) (lf 15100813457) (lf 15100813457)) (node (lf 5704884293) (lf 1130512367248523272) (lf 5704884293) (lf 5704884293)) (node (lf 131407411962027) (lf 5903624713299868942348) (lf 131407411962027) (lf 131407411962027)) (lf 136349911056395)))) (node (node (node (node (lf 286739) (lf 126455380279307) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 8043618180232095678508) (lf 1351717) (lf 1351717)) (node (lf 5436399685) (lf 1130493675819008012) (lf 5436399685) (lf 5436399685)) (node (lf 132507192058031) (lf 6125012663782550487052) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 42334217805837) (lf 136353133191244) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538124849165) (lf 1117009267900710964) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436465223) (lf 1130493676758532122) (lf 5436465223) (lf 5436465223)) (node (lf 3293443) (lf 7969849206241004863510) (lf 3293443) (lf 3293443))) (node (node (lf 14161207443) (lf 7822194192156302082076) (lf 14161207443) (lf 14161207443)) (node (lf 8855301943827363070096) (lf 1035944475413348416) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 118211661586583) (lf 1130534359763107882) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211577) (lf 8191264189316566958122) (lf 3211577) (lf 3211577))) (node (node (lf 8043618171440365453450) (lf 837768498012176436) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362592315) (lf 131956832125014) (lf 4362592315) (lf 4362592315)) (node (lf 53332287299617) (lf 5903624711100845686792) (lf 53332287299617) (lf 53332287299617)) (lf 3482023))) (node (node (node (lf 1335443) (lf 963869282075574283) (lf 1335443) (lf 1335443)) (node (lf 810740302977712260) (lf 8634031084182186917932) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 729169) (lf 1103500665357533196) (lf 729169) (lf 729169)) (node (lf 811059) (lf 7010510422517748121612) (lf 811059) (lf 811059))) (node (node (lf 253969) (lf 126458199195659) (lf 253969) (lf 253969)) (node (lf 1062946280693858444) (lf 1053968768722354228) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123159329734800) (lf 1103478676466827296) (lf 123159329734800) (lf 123159329734800)) (node (lf 3293455) (lf 8191210137324945391642) (lf 3293455) (lf 3293455))) (node (node (lf 12147990677) (lf 7084387479601361141788) (lf 12147990677) (lf 12147990677)) (node (lf 11363464594523139899412) (lf 1053968769527660608) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 123709622509781) (lf 1130511271360757822) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244363) (lf 8781623061066245931070) (lf 3244363) (lf 3244363))) (node (node (lf 720662262378037388) (lf 981890283158061120) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356162593) (lf 1117021365481586784) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772475619) (lf 7010501413119470108680) (lf 15772475619) (lf 15772475619)) (lf 3359103))) (node (node (node (lf 13221568645) (lf 954865384912748602) (lf 13221568645) (lf 13221568645)) (node (lf 96768366002340) (lf 131956831780908) (lf 96768366002340) (lf 96768366002340)) (node (lf 129207314784459) (lf 1103486372243030036) (lf 129207314784459) (lf 129207314784459)) (node (lf 1859763) (lf 5682272796012252938260) (lf 1859763) (lf 1859763))) (node (node (lf 2214731789) (lf 126458870366219) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 8633995063081749282874) (lf 11745452199) (lf 11745452199)) (node (lf 14430134467) (lf 1103489671851704356) (lf 14430134467) (lf 14430134467)) (node (lf 3244321) (lf 7010528450110397169700) (lf 3244321) (lf 3244321))) (node (node (lf 14563860629) (lf 1116998271173656604) (lf 14563860629) (lf 14563860629)) (node (lf 1531963) (lf 8634058123372137234508) (lf 1531963) (lf 1531963)) (node (lf 1558295504352788506) (lf 1130525565414785092) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3359063)) (node (node (lf 53330676293661) (lf 136353670299732) (lf 53330676293661) (lf 53330676293661)) (node (lf 13356277955) (lf 1130493675550572552) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720846502) (lf 7674728314962298044424) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 864776899422322716))) (node (node (node (lf 1122313) (lf 963875882702389312) (lf 1122313) (lf 1122313)) (node (lf 129205167038635) (lf 1035933479491600436) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724082885) (lf 1130496975025029142) (lf 114912724082885) (lf 114912724082885)) (node (lf 3113020) (lf 7231979442191768993812) (lf 3113020) (lf 3113020))) (node (node (lf 11879587985) (lf 16644964487) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607919) (lf 8634085135074296856634) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761367) (lf 1130514568285077542) (lf 1761367) (lf 1761367)) (node (lf 3309867) (lf 7969849215037097885734) (lf 3309867) (lf 3309867))) (node (node (lf 32437539397651) (lf 1117012564825030684) (lf 32437539397651) (lf 32437539397651)) (node (lf 1126004372998078618) (lf 1117012568583127124) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510338079) (lf 1130525566220091472) (lf 6510338079) (lf 6510338079)) (lf 3514795)) (node (node (lf 1335331) (lf 16644882600) (lf 1335331) (lf 1335331)) (node (lf 5704818693) (lf 1130517864806744072) (lf 5704818693) (lf 5704818693)) (node (lf 9224444023324234301610) (lf 6493920523659648335884) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 105564391694400)))) (node (node (node (node (lf 1106053) (lf 131952938418187) (lf 1106053) (lf 1106053)) (node (lf 3557072901) (lf 7822284272944942678060) (lf 3557072901) (lf 3557072901)) (node (lf 5973352519) (lf 1130496974353940492) (lf 5973352519) (lf 5973352519)) (node (lf 131957436235950) (lf 7305604284502109274124) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 95118293082253) (lf 126458065379412) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292645) (lf 8634040095779488186420) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 1103478676064174106) (lf 6375989323) (lf 6375989323)) (node (lf 3178761) (lf 7969876227838769135638) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 1080958479038251036) (lf 1220629) (lf 1220629)) (node (lf 483379) (lf 1035945574924992576) (lf 483379) (lf 483379)) (node (lf 135804116066455) (lf 1103490772168654896) (lf 135804116066455) (lf 135804116066455)) (node (lf 3391803) (lf 7305793463174249873470) (lf 3391803) (lf 3391803))) (node (node (lf 18143888236557) (lf 1008905283852566580) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228341791) (lf 8634085152666482901082) (lf 4228341791) (lf 4228341791)) (node (lf 1585320401054597152) (lf 7231799291609604079624) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3506547))) (node (node (node (lf 1089541) (lf 126455917215755) (lf 1089541) (lf 1089541)) (node (lf 127004935774371) (lf 8265105209906579554348) (lf 127004935774371) (lf 127004935774371)) (node (lf 1663051) (lf 1103512759985618956) (lf 1663051) (lf 1663051)) (node (lf 2056437) (lf 7969759128750899150860) (lf 2056437) (lf 2056437))) (node (node (lf 385055) (lf 1008926169741606923) (lf 385055) (lf 385055)) (node (lf 4228259887) (lf 1117021362528796724) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 1103489671583268896) (lf 1728595) (lf 1728595)) (node (lf 3211543) (lf 7010555469509138186272) (lf 3211543) (lf 3211543))) (node (node (lf 14295670933) (lf 8264979100320919928860) (lf 14295670933) (lf 14295670933)) (node (lf 1098977826827436180) (lf 1117021363334103104) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101272279) (lf 1103500668712976446) (lf 15101272279) (lf 15101272279)) (node (lf 3391821) (lf 7969930296323065118788) (lf 3391821) (lf 3391821))) (node (node (lf 87971467526284) (lf 131954281611328) (lf 87971467526284) (lf 87971467526284)) (node (lf 106115691323553) (lf 16644964582) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772442787) (lf 7453232278088559411208) (lf 15772442787) (lf 15772442787)) (lf 3473791))) (node (node (node (lf 11074183301) (lf 981886982677020730) (lf 11074183301) (lf 11074183301)) (node (lf 96768365985928) (lf 136355549380652) (lf 96768365985928) (lf 96768365985928)) (node (lf 1053962173263995018) (lf 1103496267847827476) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 2007253) (lf 6493929535256949604372) (lf 2007253) (lf 2007253))) (node (node (lf 3288473609) (lf 136354475368544) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 8265096210403906191418) (lf 16040452263) (lf 16040452263)) (node (lf 46734814781461) (lf 1103496268921569316) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195173) (lf 7010555471708161441828) (lf 3195173) (lf 3195173))) (node (node (lf 10805747849) (lf 8633995046589074866204) (lf 10805747849) (lf 10805747849)) (node (lf 34638576115739) (lf 1117021364139409484) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610245001371) (lf 1103496271203270726) (lf 122610245001371) (lf 122610245001371)) (lf 3359067)) (node (node (lf 10625756967207516225552) (lf 1053959971824025686) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13624729795) (lf 1130496974085505032) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 7674737322161552801800) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 126454307282972))) (node (node (node (lf 756683911430455428) (lf 1053947873035026439) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 6862972516324592599178) (lf 7822338320538517733428) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713566560397) (lf 1130507970141470742) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449862207) (lf 5903651740395191353366) (lf 7449862207) (lf 7449862207))) (node (node (lf 1204243) (lf 810740302372831260) (lf 1204243) (lf 1204243)) (node (lf 106114751766673) (lf 136354878406714) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641372183) (lf 1130525563401519142) (lf 52232641372183) (lf 52232641372183)) (node (lf 3506477) (lf 7969876236634862157862) (lf 3506477) (lf 3506477))) (node (node (lf 85231410240267290920763402) (lf 1053968767111741468) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362575931) (lf 131956832108628) (lf 4362575931) (lf 4362575931)) (node (lf 6376054815) (lf 1130534362850115672) (lf 6376054815) (lf 6376054815)) (lf 3457381)) (node (node (lf 3422904355) (lf 7527082324569524437036) (lf 3422904355) (lf 3422904355)) (node (lf 954875284410613892) (lf 1130525561388253192) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906726093) (lf 7453151215494289850380) (lf 15906726093) (lf 15906726093)) (lf 16107503623)))) (node (node (node (node (lf 1597573) (lf 136350985707564) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 8633941012189639344172) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973270537) (lf 1130507969470382092) (lf 5973270537) (lf 5973270537)) (node (lf 132507191877809) (lf 7231844329804901122060) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 112710479093893) (lf 136353670029396) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739125901) (lf 1035947773142974516) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449862223) (lf 1130512368456482842) (lf 7449862223) (lf 7449862223)) (node (lf 3293449) (lf 7231844337501482516506) (lf 3293449) (lf 3293449))) (node (node (lf 10182836931262867980292) (lf 7527082315773431414812) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12148170899) (lf 8265123235300205346880) (lf 12148170899) (lf 12148170899)) (node (lf 9076770979996205891734) (lf 1103496269726875696) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3350935) (lf 8191237178713918963774) (lf 3350935) (lf 3350935))) (node (node (lf 10478020867438799962132) (lf 136351522816052) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 105565935583406) (lf 131956832157786) (lf 105565935583406) (lf 105565935583406)) (node (lf 123709622460577) (lf 7969669054559328321544) (lf 123709622460577) (lf 123709622460577)) (lf 3219847))) (node (node (node (lf 4630585349) (lf 131953475354635) (lf 4630585349) (lf 4630585349)) (node (lf 1035920284480454790) (lf 1035947772606103596) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 58829979623499) (lf 1130488178797658132) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056439) (lf 7231979437793722482700) (lf 2056439) (lf 2056439))) (node (node (lf 1187979) (lf 126458468065370) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 7896071256936496496698) (lf 7449468971) (lf 7449468971)) (node (lf 5704933395) (lf 1103496268653133856) (lf 5704933395) (lf 5704933395)) (node (lf 3195163) (lf 7674701306558673305632) (lf 3195163) (lf 3195163))) (node (node (lf 117110136283269) (lf 7527136358968959959068) (lf 117110136283269) (lf 117110136283269)) (node (lf 516135) (lf 1080980472492359756) (lf 516135) (lf 516135)) (node (lf 16711950553) (lf 1103490773510832196) (lf 16711950553) (lf 16711950553)) (node (lf 3539277) (lf 7969930299621600002122) (lf 3539277) (lf 3539277))) (node (node (lf 6375612447) (lf 131955086917708) (lf 6375612447) (lf 6375612447)) (node (lf 106115624206496) (lf 1103463281693196296) (lf 106115624206496) (lf 106115624206496)) (node (lf 131407143526599) (lf 7010555456314998652936) (lf 131407143526599) (lf 131407143526599)) (lf 98965106622475))) (node (node (node (lf 73735) (lf 126456320581690) (lf 73735) (lf 73735)) (node (lf 90067113590792198824411146) (lf 8633913994989921583156) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 1103512760522489876) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577781975) (lf 7231817312605183361044) (lf 16577781975) (lf 16577781975))) (node (node (lf 5436219409) (lf 16644882443) (lf 5436219409) (lf 5436219409)) (node (lf 11215908654132681342992) (lf 8043744288718243676218) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1531270608053633044) (lf 1130496976098770982) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227943) (lf 7231979450987862016036) (lf 3227943) (lf 3227943))) (node (node (lf 87970997764232) (lf 8634031075386093895708) (lf 87970997764232) (lf 87970997764232)) (node (lf 11584834534455804051482) (lf 1035945576267169876) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1126021967331803290) (lf 1103503967784779846) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3490139)) (node (node (lf 106113677893777) (lf 126458468302938) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235375299) (lf 1130507969201946632) (lf 15235375299) (lf 15235375299)) (node (lf 58830516477995) (lf 7969930263337716285448) (lf 58830516477995) (lf 58830516477995)) (lf 1053928081825431563))) (node (node (node (lf 352267) (lf 136352327270411) (lf 352267) (lf 352267)) (node (lf 8633913991695749628042) (lf 8633995059783214399540) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130306155323533) (lf 1103492969447112726) (lf 130306155323533) (lf 130306155323533)) (node (lf 210014103650366) (lf 7231862349700968775702) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 3422773267) (lf 1008898685977493532) (lf 3422773267) (lf 3422773267)) (node (lf 132504104607913) (lf 7822338327135587500096) (lf 132504104607913) (lf 132504104607913)) (node (lf 119311441748167) (lf 1103489672254357546) (lf 119311441748167) (lf 119311441748167)) (node (lf 3244337) (lf 7969786166841337839658) (lf 3244337) (lf 3244337))) (node (node (lf 85232590957989897410068490) (lf 136355549249564) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362575925) (lf 136355549708372) (lf 4362575925) (lf 4362575925)) (node (lf 123160269373654) (lf 5682227753418909384712) (lf 123160269373654) (lf 123160269373654)) (lf 3391851)) (node (node (lf 12013838499) (lf 8264952087519248678956) (lf 12013838499) (lf 12013838499)) (node (lf 116561924366468) (lf 1130484879725854732) (lf 116561924366468) (lf 116561924366468)) (node (lf 15906480301) (lf 8781316788803793485836) (lf 15906480301) (lf 15906480301)) (lf 16644374539))))) (node (node (node (node (node (lf 548871) (lf 981879282806915079) (lf 548871) (lf 548871)) (node (lf 12013887651) (lf 7084387488397454164012) (lf 12013887651) (lf 12013887651)) (node (lf 126457193447558) (lf 1103469879031496716) (lf 126457193447558) (lf 126457193447558)) (node (lf 1648378493627121710) (lf 7010438364923710062604) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 1663115) (lf 1053954470104891403) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 1035944474608042036) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062962225558880396) (lf 1130525562327777302) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3252619) (lf 7010528442413815775254) (lf 3252619) (lf 3252619))) (node (node (lf 14161191059) (lf 6862963500321660567580) (lf 14161191059) (lf 14161191059)) (node (lf 8855234388183685070992) (lf 7896161332227578953792) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 119311441649815) (lf 1130517867088445482) (lf 119311441649815) (lf 119311441649815)) (node (lf 3473717) (lf 7969849217236121141290) (lf 3473717) (lf 3473717))) (node (node (lf 837755303000948874) (lf 1008900885806055468) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 4094009373) (lf 8634085150467459645526) (lf 4094009373) (lf 4094009373)) (node (lf 53332690018385) (lf 8190984947447971807240) (lf 53332690018385) (lf 53332690018385)) (lf 3285391))) (node (node (node (lf 1204363) (lf 954862086109429812) (lf 1204363) (lf 1204363)) (node (lf 6641602578041397330052) (lf 8633995055385167888428) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 729157) (lf 1130514566540247052) (lf 729157) (lf 729157)) (node (lf 132507124760752) (lf 7453223273088327909388) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 7527046280383705464964) (lf 1008923970718318603) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062946280693907620) (lf 8634085131775761973300) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132505178579089) (lf 1130534358689366042) (lf 132505178579089) (lf 132505178579089)) (node (lf 3211535) (lf 8191120065332397817882) (lf 3211535) (lf 3211535))) (node (node (lf 117108525670547) (lf 8633886960198017777692) (lf 117108525670547) (lf 117108525670547)) (node (lf 33538661834789) (lf 1035951072483213376) (lf 33538661834789) (lf 33538661834789)) (node (lf 5973401685) (lf 1130525564072607792) (lf 5973401685) (lf 5973401685)) (node (lf 3293511) (lf 7969930293024530235454) (lf 3293511) (lf 3293511))) (node (node (lf 88521223397517) (lf 131953878958138) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356260897) (lf 131956832206944) (lf 35738356260897) (lf 35738356260897)) (node (lf 123709555343520) (lf 7305604282303086018568) (lf 123709555343520) (lf 123709555343520)) (lf 3473789))) (node (node (node (lf 9463472261) (lf 864793387331960839) (lf 9463472261) (lf 9463472261)) (node (lf 97318121824393) (lf 1080987067414741036) (lf 97318121824393) (lf 97318121824393)) (node (lf 99740291233317385788735498) (lf 1103475377126588436) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056403) (lf 7674737324360576057356) (lf 2056403) (lf 2056403))) (node (node (lf 95667176423558) (lf 136354072313867) (lf 95667176423558) (lf 95667176423558)) (node (lf 11879702695) (lf 1080969476167958586) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 1130496975964553252) (lf 14295916739) (lf 14295916739)) (node (lf 3490077) (lf 7969876233336327274528) (lf 3490077) (lf 3490077))) (node (node (lf 117657878806662) (lf 1035933477880987676) (lf 117657878806662) (lf 117657878806662)) (node (lf 4228177943) (lf 8634040108973627719756) (lf 4228177943) (lf 4228177943)) (node (lf 1558297154224275530) (lf 1103500669115629636) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3473749)) (node (node (lf 6375596055) (lf 126458065649748) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 1103469878763061256) (lf 5033746499) (lf 5033746499)) (node (lf 131407143297191) (lf 7969849198544423469064) (lf 131407143297191) (lf 131407143297191)) (lf 810733698323546123))) (node (node (node (lf 1237127) (lf 136351925198906) (lf 1237127) (lf 1237127)) (node (lf 102816082665643) (lf 7896071253637961613364) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495239061920104460) (lf 1130493676490096662) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2056427) (lf 7674566191972782178324) (lf 2056427) (lf 2056427))) (node (node (lf 10805715081) (lf 136355146186763) (lf 10805715081) (lf 10805715081)) (node (lf 132503030849709) (lf 1080983769819332666) (lf 132503030849709) (lf 132503030849709)) (node (lf 9002984002601856041108) (lf 1103489671985922086) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195179) (lf 7010528451209908797478) (lf 3195179) (lf 3195179))) (node (node (lf 118757994430600) (lf 1035947771532361756) (lf 118757994430600) (lf 118757994430600)) (node (lf 105015911211163) (lf 1035947775290458196) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338139) (lf 1130525565817438282) (lf 6510338139) (lf 6510338139)) (lf 3375457)) (node (node (lf 15101075617) (lf 131956429095008) (lf 15101075617) (lf 15101075617)) (node (lf 630853) (lf 1103492968507588616) (lf 630853) (lf 630853)) (node (lf 131407411765419) (lf 6051198665889813790732) (lf 131407411765419) (lf 131407411765419)) (lf 136349911965724)))) (node (node (node (node (lf 548883) (lf 126455381057580) (lf 548883) (lf 548883)) (node (lf 3020202019) (lf 8633913990591875072044) (lf 3020202019) (lf 3020202019)) (node (lf 5973270597) (lf 1103473177566429196) (lf 5973270597) (lf 5973270597)) (node (lf 131407411994799) (lf 6272586616372495335436) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 80999653353768227677749252) (lf 963886874261880843) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068316686594672508964) (lf 8043744285419708792884) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 6376005711) (lf 1130494776270176282) (lf 6376005711) (lf 6376005711)) (node (lf 3318163) (lf 8191210135125922136086) (lf 3318163) (lf 3318163))) (node (node (lf 12013756563) (lf 8043555121041219354652) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 8634031095177303195712) (lf 1466419) (lf 1466419)) (node (lf 135804653068487) (lf 1103486374122078256) (lf 135804653068487) (lf 135804653068487)) (node (lf 3277113) (lf 7231979457584931782704) (lf 3277113) (lf 3277113))) (node (node (lf 981886983751221386) (lf 864790095776448564) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 532543) (lf 136354878636118) (lf 532543) (lf 532543)) (node (lf 1585320401457315920) (lf 5682272789415183171592) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359091))) (node (node (node (lf 1597587) (lf 981883680853491723) (lf 1597587) (lf 1597587)) (node (lf 810742502000967812) (lf 1080980470344876076) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5973352457) (lf 1130522263121756172) (lf 5973352457) (lf 5973352457)) (node (lf 679987) (lf 7010528436916257636364) (lf 679987) (lf 679987))) (node (node (lf 385041) (lf 1053959969877868630) (lf 385041) (lf 385041)) (node (lf 1433647) (lf 131956831846452) (lf 1433647) (lf 1433647)) (node (lf 131955422757008) (lf 1130500274231050272) (lf 131955422757008) (lf 131955422757008)) (node (lf 3195157) (lf 8191264180520473935898) (lf 3195157) (lf 3195157))) (node (node (lf 14295474325) (lf 7527109337371195686940) (lf 14295474325) (lf 14295474325)) (node (lf 99517816152213) (lf 131956831944768) (lf 99517816152213) (lf 99517816152213)) (node (lf 136903762043093) (lf 1130512370872401982) (lf 136903762043093) (lf 136903762043093)) (node (lf 3260747) (lf 7674737355146901635140) (lf 3260747) (lf 3260747))) (node (node (lf 87971467575444) (lf 1008911880922333248) (lf 87971467575444) (lf 87971467575444)) (node (lf 4362575905) (lf 136355549806688) (lf 4362575905) (lf 4362575905)) (node (lf 15504007363) (lf 8191093033839028895752) (lf 15504007363) (lf 15504007363)) (lf 3383707))) (node (node (node (lf 10000375941) (lf 963872584167505978) (lf 10000375941) (lf 10000375941)) (node (lf 792726454291169416) (lf 136354878292012) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 129207314768067) (lf 1130507970007253012) (lf 129207314768067) (lf 129207314768067)) (node (lf 1728691) (lf 5903633724897170210836) (lf 1728691) (lf 1728691))) (node (node (lf 3288473613) (lf 1053965465221333003) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 1117004870256787514) (lf 12819226795) (lf 12819226795)) (node (lf 14430134419) (lf 1103490771363348516) (lf 14430134419) (lf 14430134419)) (node (lf 3277089) (lf 7305676355290286866468) (lf 3277089) (lf 3277089))) (node (node (lf 10805764233) (lf 7896125283639350624284) (lf 10805764233) (lf 10805764233)) (node (lf 34638710399003) (lf 1117012568046256204) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765570287405265141786) (lf 1103512763743715396) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3408215)) (node (node (lf 10625612834976808796176) (lf 981902377785966678) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13624713411) (lf 1103473177297993736) (lf 13624713411) (lf 13624713411)) (node (lf 1071983720075411622) (lf 7969876220142187741192) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 954848891969896476))) (node (node (node (lf 1188959098322862084) (lf 981890281211904064) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 102816082649251) (lf 8633941016587685855284) (lf 102816082649251) (lf 102816082649251)) (node (lf 130306155323595) (lf 1103478675795738646) (lf 130306155323595) (lf 130306155323595)) (node (lf 2056429) (lf 7969849205141493235732) (lf 2056429) (lf 2056429))) (node (node (lf 14027071633) (lf 16644964363) (lf 14027071633) (lf 14027071633)) (node (lf 106114751766697) (lf 1117015865373229114) (lf 106114751766697) (lf 106114751766697)) (node (lf 52232775721031) (lf 1130517866820010022) (lf 52232775721031) (lf 52232775721031)) (node (lf 3375405) (lf 8191210143922015158310) (lf 3375405) (lf 3375405))) (node (node (lf 50029725442067) (lf 1035951070067294236) (lf 50029725442067) (lf 50029725442067)) (node (lf 1126004372998013082) (lf 8634085149367948017748) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6376087639) (lf 1103512764549021776) (lf 6376087639) (lf 6376087639)) (lf 3375461)) (node (node (lf 2617548835) (lf 136355146694762) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 1103500665089097736) (lf 117111747289283) (lf 117111747289283)) (node (lf 9224435015574619766954) (lf 7010429357724455305228) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 117659019599958)))) (node (node (node (node (lf 1138821) (lf 136350984929287) (lf 1138821) (lf 1138821)) (node (lf 10773132750418740527108) (lf 7896071249239915102252) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 663623) (lf 1103478675124649996) (lf 663623) (lf 663623)) (node (lf 131407344877742) (lf 8191048000041778364428) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 112710479126669) (lf 126458064961547) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292621) (lf 1080981570393391156) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 1130500273828397082) (lf 7449731147) (lf 7449731147)) (node (lf 3211529) (lf 7674737329858134196246) (lf 3211529) (lf 3211529))) (node (node (lf 46731190509587) (lf 1116987276057215004) (lf 46731190509587) (lf 46731190509587)) (node (lf 417827) (lf 8634040102376557953088) (lf 417827) (lf 417827)) (node (lf 9076798002144061571270) (lf 1130512369932877872) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3473723) (lf 7453367415764194721854) (lf 3473723) (lf 3473723))) (node (node (lf 15944730714125) (lf 126455918166068) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405487) (lf 1080987070501748826) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025179345) (lf 7305586267904576503816) (lf 123710025179345) (lf 123710025179345)) (lf 3252619))) (node (node (node (lf 872488965) (lf 126455917928500) (lf 872488965) (lf 872488965)) (node (lf 127005338443943) (lf 8634040091381441675308) (lf 127005338443943) (lf 127005338443943)) (node (lf 50033081294923) (lf 1130534357749841932) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007267) (lf 7010555458514021908492) (lf 2007267) (lf 2007267))) (node (node (lf 647199) (lf 1008926172627337306) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 136355549446196) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 1103490771094913056) (lf 5839167571) (lf 5839167571)) (node (lf 3227927) (lf 7969786161343779700768) (lf 3227927) (lf 3227927))) (node (node (lf 99516339626117) (lf 8633913981795782049820) (lf 99516339626117) (lf 99516339626117)) (node (lf 134152566636692) (lf 136355549544512) (lf 134152566636692) (lf 134152566636692)) (node (lf 16711885015) (lf 1130522266477199422) (lf 16711885015) (lf 16711885015)) (node (lf 3440973) (lf 8191291225207982391364) (lf 3440973) (lf 3440973))) (node (node (lf 2214846491) (lf 136352328122432) (lf 2214846491) (lf 2214846491)) (node (lf 106115624206496) (lf 136355549888618) (lf 106115624206496) (lf 106115624206496)) (node (lf 811045) (lf 7674593206973476683784) (lf 811045) (lf 811045)) (lf 3506559))) (node (node (node (lf 13221666949) (lf 1008908577555300359) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 7822257255745224917044) (lf 1400875) (lf 1400875)) (node (lf 8634058123378647646346) (lf 1130517865612050452) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2007221) (lf 7010438369321756573716) (lf 2007221) (lf 2007221))) (node (node (lf 5435957257) (lf 128658296356875) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 8634031091878768312378) (lf 16040583343) (lf 16040583343)) (node (lf 48933972254741) (lf 1103500666968145956) (lf 48933972254741) (lf 48933972254741)) (node (lf 3309861) (lf 7305703376888051138596) (lf 3309861) (lf 3309861))) (node (node (lf 14563942549) (lf 1117004868243521564) (lf 14563942549) (lf 14563942549)) (node (lf 34638576050203) (lf 136355549642828) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410684874907) (lf 1130517868967493702) (lf 120410684874907) (lf 120410684874907)) (lf 3391835)) (node (node (lf 10805813393) (lf 131955758006358) (lf 10805813393) (lf 10805813393)) (node (lf 14161600707) (lf 1103478674856214536) (lf 14161600707) (lf 14161600707)) (node (lf 1925227) (lf 7969885227341442498568) (lf 1925227) (lf 1925227)) (lf 126454306406411))) (node (node (node (lf 1138699) (lf 1053947873035026443) (lf 1138699) (lf 1138699)) (node (lf 8633859947400709554314) (lf 8043699249423435006004) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871693) (lf 1103489670912180246) (lf 130305886871693) (lf 130305886871693)) (node (lf 25636487262) (lf 7010456384819777716246) (lf 25636487262) (lf 25636487262))) (node (node (lf 1543675923) (lf 864783497901375516) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607917) (lf 1080992565912485946) (lf 132504104607917) (lf 132504104607917)) (node (lf 12617996333166656897094) (lf 1130534359494672422) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3522861) (lf 7674737338654227218470) (lf 3522861) (lf 3522861))) (node (node (lf 85232590831888008332066826) (lf 131956831649820) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094124085) (lf 136354878619732) (lf 4094124085) (lf 4094124085)) (node (lf 105784551419033653416149022) (lf 1130534363252768862) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3506533)) (node (node (lf 6644129827) (lf 7822230229749414133804) (lf 6644129827) (lf 6644129827)) (node (lf 112163408068740) (lf 1103512759717183496) (lf 112163408068740) (lf 112163408068740)) (node (lf 15906726061) (lf 7674512144379207122956) (lf 15906726061) (lf 15906726061)) (lf 16107503627)))) (node (node (node (node (lf 1138823) (lf 837768490630152203) (lf 1138823) (lf 1138823)) (node (lf 99517413531813) (lf 1080969475228434476) (lf 99517413531813) (lf 99517413531813)) (node (lf 581641) (lf 1103489670241091596) (lf 581641) (lf 581641)) (node (lf 132507057660081) (lf 7305631306099873546252) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 112711552835717) (lf 136353669611531) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 8634058110177997701172) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 1103492969715548186) (lf 1712209) (lf 1712209)) (node (lf 3178765) (lf 7305631313796454940698) (lf 3178765) (lf 3178765))) (node (node (lf 10182981059645083369476) (lf 7822230220953321111580) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12550824099) (lf 1035947773948280896) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061472918) (lf 1130517867491098672) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3408193) (lf 7674737351848366751806) (lf 3408193) (lf 3408193))) (node (node (lf 10478020867438799962124) (lf 864793394311331898) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12886466734) (lf 136354878668890) (lf 12886466734) (lf 12886466734)) (node (lf 123709958062288) (lf 8191029983444245594120) (lf 123709958062288) (lf 123709958062288)) (lf 3375485))) (node (node (node (lf 1409392645) (lf 136351521865735) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583082487942) (lf 8634058105779951190060) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 58829979639883) (lf 1103469879568367636) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023651) (lf 7969849200743446724620) (lf 2023651) (lf 2023651))) (node (node (lf 1187975) (lf 1053962166686400519) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 8043645209526441345082) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 1130517866417356832) (lf 6107619411) (lf 6107619411)) (node (lf 3244315) (lf 7969849211738563002400) (lf 3244315) (lf 3244315))) (node (node (lf 7822230220957683957892) (lf 7822284264148849655836) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516119) (lf 1117009269511323724) (lf 516119) (lf 516119)) (node (lf 1117015867454570708) (lf 1130512371275055172) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3227987) (lf 8191327260602071187536) (lf 3227987) (lf 3227987))) (node (node (lf 2080595991) (lf 136353133428812) (lf 2080595991) (lf 2080595991)) (node (lf 12953452704) (lf 1130484879457419272) (lf 12953452704) (lf 12953452704)) (node (lf 131407143526567) (lf 7231979435594699227144) (lf 131407143526567) (lf 131407143526567)) (lf 102263909990407))) (node (node (node (lf 188423) (lf 1053944574500093959) (lf 188423) (lf 188423)) (node (lf 90068884478223274941366282) (lf 1080966177230372916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 1130534358286712852) (lf 42336231399437) (lf 42336231399437)) (node (lf 136356019618006) (lf 7305604288900155785236) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 9731940489) (lf 16644882571) (lf 9731940489) (lf 9731940489)) (node (lf 1369121227842879504) (lf 8265105217603160948794) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1531272257522401300) (lf 1103478676869480486) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3260711) (lf 7969849213937586257956) (lf 3260711) (lf 3260711))) (node (node (lf 972865490509791368) (lf 1080980469271134236) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11584834534455803985946) (lf 8634040113371674230868) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1126020317460381850) (lf 1130525565549002822) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3539291)) (node (node (lf 123705863938193) (lf 1053962170847281242) (lf 123705863938193) (lf 123705863938193)) (node (lf 8338874188302428700867) (lf 1103489669972656136) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630363545429098570) (lf 8191291192222633558024) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1053928084040663068))) (node (node (node (lf 614411) (lf 136352327884864) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 1117004869854134324) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 1130514567211335702) (lf 130305886822541) (lf 130305886822541)) (node (lf 3162371) (lf 7010510428015306260502) (lf 3162371) (lf 3162371))) (node (node (lf 5570256915) (lf 1053934682251280412) (lf 5570256915) (lf 5570256915)) (node (lf 132503030800529) (lf 7896125303430559924288) (lf 132503030800529) (lf 132503030800529)) (node (lf 122610110881991) (lf 1130511270018580522) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260721) (lf 7231979454286396899370) (lf 3260721) (lf 3260721))) (node (node (lf 102814874558611) (lf 810742502201393196) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362575917) (lf 8265123247394833252438) (lf 4362575917) (lf 4362575917)) (node (lf 15034212570) (lf 5903588682303826657288) (lf 15034212570) (lf 15034212570)) (lf 3441003)) (node (node (lf 15235063971) (lf 1035926881884864556) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 1103464381473275916) (lf 1630279) (lf 1630279)) (node (lf 1080994218401956012) (lf 5682272791614206427148) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 16644374667))))) (node (node (node (node (node (lf 286731) (lf 981879286095626284) (lf 286731) (lf 286731)) (node (lf 15235113123) (lf 7527109346167288709164) (lf 15235113123) (lf 15235113123)) (node (lf 126458200121478) (lf 1130491476795719692) (lf 126458200121478) (lf 126458200121478)) (node (lf 132507192090855) (lf 7305586270103599759372) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1155085) (lf 131955086163979) (lf 1155085) (lf 1155085)) (node (lf 33538124898317) (lf 8634031088580233429044) (lf 33538124898317) (lf 33538124898317)) (node (lf 1062963875027648652) (lf 1130534358420930582) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3260675) (lf 7231979443291280621590) (lf 3260675) (lf 3260675))) (node (node (lf 10403111059) (lf 7084324429206577840156) (lf 10403111059) (lf 10403111059)) (node (lf 8855301943827497320592) (lf 8043735284817523802176) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122609976631495) (lf 1130522265135022122) (lf 122609976631495) (lf 122609976631495)) (node (lf 3506485) (lf 7674728333653995716650) (lf 3506485) (lf 3506485))) (node (node (lf 981870491076804746) (lf 1053936882079842348) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1564735) (lf 1080987070233313366) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 5534689829625983565832) (lf 53332690018337) (lf 53332690018337)) (lf 3309935))) (node (node (node (lf 1335435) (lf 954862082686615563) (lf 1335435) (lf 1335435)) (node (lf 810742502202319010) (lf 1117004869317263404) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5973254153) (lf 1103496267310956556) (lf 5973254153) (lf 5973254153)) (node (lf 132506990543024) (lf 7674584201973245181964) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 7527046286980976582794) (lf 1008923973604081750) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062946280693907596) (lf 1080987067951611956) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132506252353681) (lf 1130494776672829472) (lf 132506252353681) (lf 132506252353681)) (node (lf 3244303) (lf 7231979445490303877146) (lf 3244303) (lf 3244303))) (node (node (lf 117110136283283) (lf 1080962877084827676) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094074917) (lf 8634085138372831739968) (lf 4094074917) (lf 4094074917)) (node (lf 6510288983) (lf 1130534360165761072) (lf 6510288983) (lf 6510288983)) (node (lf 3342663) (lf 8191291221909447508030) (lf 3342663) (lf 3342663))) (node (node (lf 86322065875085) (lf 136351925469242) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592305) (lf 136354878718048) (lf 4362592305) (lf 4362592305)) (node (lf 1859683) (lf 7010483398720960593928) (lf 1859683) (lf 1859683)) (lf 3506557))) (node (node (node (lf 10000343173) (lf 864793392365174842) (lf 10000343173) (lf 10000343173)) (node (lf 97318121808009) (lf 1117015864433705004) (lf 97318121808009) (lf 97318121808009)) (node (lf 120410282221763) (lf 1103478675661520916) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056371) (lf 7969903243938975268876) (lf 2056371) (lf 2056371))) (node (node (lf 1187857) (lf 136354072715354) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 1116998273186922554) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 1130500274499485732) (lf 14295916691) (lf 14295916691)) (node (lf 3522845) (lf 8191237162221244547104) (lf 3522845) (lf 3522845))) (node (node (lf 10805764245) (lf 8633941003393546321948) (lf 10805764245) (lf 10805764245)) (node (lf 532533) (lf 1117010369022967884) (lf 532533) (lf 532533)) (node (lf 1558297154224275482) (lf 1130522266879852612) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3490133)) (node (node (lf 6375858207) (lf 1053958872312397908) (lf 6375858207) (lf 6375858207)) (node (lf 5570650179) (lf 1130491476527284232) (lf 5570650179) (lf 5570650179)) (node (lf 135805189808295) (lf 8781505937789120135176) (lf 135805189808295) (lf 135805189808295)) (lf 837755296490422283))) (node (node (node (lf 1368199) (lf 136351924568075) (lf 1368199) (lf 1368199)) (node (lf 102815948431523) (lf 8043645206227906461748) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495237412451287052) (lf 1103473178237517846) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056411) (lf 8191075026037589147668) (lf 2056411) (lf 2056411))) (node (node (lf 11879456905) (lf 136355146457194) (lf 11879456905) (lf 11879456905)) (node (lf 106114751783081) (lf 1117012566838296634) (lf 106114751783081) (lf 106114751783081)) (node (lf 1098995421161226388) (lf 1130511269750145062) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3244331) (lf 7231979452087373643814) (lf 3244331) (lf 3244331))) (node (node (lf 1269787) (lf 8634058096983858167836) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 8634058127770183745620) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510338135) (lf 1130534361910591562) (lf 6510338135) (lf 6510338135)) (lf 3408225)) (node (node (lf 123708011454609) (lf 136354475606112) (lf 123708011454609) (lf 123708011454609)) (node (lf 696389) (lf 1130514566271811592) (lf 696389) (lf 696389)) (node (lf 9224444023324234498250) (lf 6124985642184786214924) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 94569275416620)))) (node (node (node (node (lf 548899) (lf 1053936877918584843) (lf 548899) (lf 548899)) (node (lf 3557072931) (lf 1116994973712465964) (lf 3557072931) (lf 3557072931)) (node (lf 581701) (lf 1130494775330652172) (lf 581701) (lf 581701)) (node (lf 131957436268774) (lf 7010456379322219577356) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 81000833945388945089052676) (lf 981901273039798283) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068316684945203691532) (lf 8265105214304626065460) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7449747535) (lf 1103475377529241626) (lf 7449747535) (lf 7449747535)) (node (lf 3416479) (lf 7305793441184017317910) (lf 3416479) (lf 3416479))) (node (node (lf 14161240211) (lf 1035922482764546076) (lf 14161240211) (lf 14161240211)) (node (lf 434227) (lf 1117009268706017344) (lf 434227) (lf 434227)) (node (lf 122609976533143) (lf 1130507971886301232) (lf 122609976533143) (lf 122609976533143)) (node (lf 3309881) (lf 7969849220534656024624) (lf 3309881) (lf 3309881))) (node (node (lf 1286173) (lf 918833291304992820) (lf 1286173) (lf 1286173)) (node (lf 516155) (lf 1117021364810498134) (lf 516155) (lf 516155)) (node (lf 1585320401457315872) (lf 6124994647185017716744) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3424627))) (node (node (node (lf 1597603) (lf 1008905281637974068) (lf 1597603) (lf 1597603)) (node (lf 810742502202318980) (lf 1117009267363840044) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 663561) (lf 1103503963892465676) (lf 663561) (lf 663561)) (node (lf 203416228479026) (lf 7305676342096147333132) (lf 203416228479026) (lf 203416228479026))) (node (node (lf 647185) (lf 136353804247126) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 136354878357556) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069898653840) (lf 1103486373048336416) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3277077) (lf 8781650062872800903194) (lf 3277077) (lf 3277077))) (node (node (lf 12147925125) (lf 7822257242551085383708) (lf 12147925125) (lf 12147925125)) (node (lf 134152566751396) (lf 136354878455872) (lf 134152566751396) (lf 134152566751396)) (node (lf 14564384981) (lf 1130514569895690302) (lf 14564384981) (lf 14564384981)) (node (lf 3342667) (lf 7969885260326791331908) (lf 3342667) (lf 3342667))) (node (node (lf 87971467575436) (lf 126456723472448) (lf 87971467575436) (lf 87971467575436)) (node (lf 4362477601) (lf 131957100691562) (lf 4362477601) (lf 4362477601)) (node (lf 15504007331) (lf 7010510420318724866056) (lf 15504007331) (lf 15504007331)) (lf 3408255))) (node (node (node (lf 11074117765) (lf 981886982408585274) (lf 11074117765) (lf 11074117765)) (node (lf 92919873962120) (lf 1080992564972961836) (lf 92919873962120) (lf 92919873962120)) (node (lf 981896882577490058) (lf 1103489670777962516) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9224480056518695862450) (lf 6124994653782087483412) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5435957261) (lf 136354475335776) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 7896161328929044070458) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 1130512369127571492) (lf 14698569923) (lf 14698569923)) (node (lf 3293473) (lf 7453250307880231714852) (lf 3293473) (lf 3293473))) (node (node (lf 14563942551) (lf 8265060165114212745244) (lf 14563942551) (lf 14563942551)) (node (lf 33539064487963) (lf 1117015866581188684) (lf 33539064487963) (lf 33539064487963)) (node (lf 122610245066955) (lf 1130534361507938372) (lf 122610245066955) (lf 122610245066955)) (lf 3424599)) (node (node (lf 10625756950164884652048) (lf 1008923975550238806) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161584323) (lf 1130494775062216712) (lf 14161584323) (lf 14161584323)) (node (lf 1108012517094375590) (lf 8191237149027105013768) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 963856091493089308))) (node (node (node (lf 11342520453) (lf 126456723202112) (lf 11342520453) (lf 11342520453)) (node (lf 129205167055019) (lf 1080969475765305396) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912724082829) (lf 1130500273559961622) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007277) (lf 8191210134026410508308) (lf 2007277) (lf 2007277))) (node (node (lf 14027202705) (lf 16644964491) (lf 14027202705) (lf 14027202705)) (node (lf 97318390276241) (lf 1053968769125007418) (lf 97318390276241) (lf 97318390276241)) (node (lf 52232775720983) (lf 1103500667102363686) (lf 52232775720983) (lf 52232775720983)) (node (lf 3440941) (lf 7305793449980110340134) (lf 3440941) (lf 3440941))) (node (node (lf 50031738724379) (lf 1080987066340999196) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126002723126591642) (lf 1080987070099095636) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6376087631) (lf 1130534362313244752) (lf 6376087631) (lf 6376087631)) (lf 3391845)) (node (node (lf 2885984291) (lf 16644964520) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 1130522262853320712) (lf 117111747289221) (lf 117111747289221)) (node (lf 9224444022773874507946) (lf 7231790286609372577804) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 119858042855514)))) (node (node (node (node (lf 1204357) (lf 136350985674796) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 8043645201829859950636) (lf 95119098552483) (lf 95119098552483)) (node (lf 5436399625) (lf 1130500272888872972) (lf 5436399625) (lf 5436399625)) (node (lf 132507192107217) (lf 8781343810401557757964) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 112711552868493) (lf 1053958870097805396) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 1117010367412355124) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 1130507970409906202) (lf 6375989319) (lf 6375989319)) (node (lf 3227913) (lf 6125039693076896153626) (lf 3227913) (lf 3227913))) (node (node (lf 46731190509573) (lf 6862999529118679597084) (lf 46731190509573) (lf 46731190509573)) (node (lf 12550840499) (lf 1080981571198697536) (lf 12550840499) (lf 12550840499)) (node (lf 8191327264458147414166) (lf 1103492971191943216) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3506491) (lf 7674728344649111994430) (lf 3506491) (lf 3506491))) (node (node (lf 33537051025429) (lf 1053941280126353460) (lf 33537051025429) (lf 33537051025429)) (node (lf 105565935583406) (lf 1117015867520712794) (lf 105565935583406) (lf 105565935583406)) (node (lf 123710025179297) (lf 7453160220494521352200) (lf 123710025179297) (lf 123710025179297)) (lf 3449251))) (node (node (node (lf 1409359877) (lf 1053941277911760948) (lf 1409359877) (lf 1409359877)) (node (lf 783718705347707014) (lf 1117010366875484204) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 58829174317131) (lf 1103464382010146836) (lf 58829174317131) (lf 58829174317131)) (node (lf 2007251) (lf 7305703363693911605260) (lf 2007251) (lf 2007251))) (node (node (lf 647215) (lf 126458468032602) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 7527136375461634375738) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 1130512368859136032) (lf 6107603027) (lf 6107603027)) (node (lf 3277079) (lf 7231979448788838760480) (lf 3277079) (lf 3277079))) (node (node (lf 117108525670533) (lf 1080966175619760156) (lf 117108525670533) (lf 117108525670533)) (node (lf 516147) (lf 1035944476218654796) (lf 516147) (lf 516147)) (node (lf 15101272277) (lf 1130525565012131902) (lf 15101272277) (lf 15101272277)) (node (lf 3457357) (lf 8191327254005001420868) (lf 3457357) (lf 3457357))) (node (node (lf 2214846487) (lf 954875282463555660) (lf 2214846487) (lf 2214846487)) (node (lf 12953567408) (lf 1103458883646619656) (lf 12953567408) (lf 12953567408)) (node (lf 565285) (lf 7010528434717234380808) (lf 565285) (lf 565285)) (lf 3539327))) (node (node (node (lf 13221798021) (lf 1008908580441292858) (lf 13221798021) (lf 13221798021)) (node (lf 58827831877675) (lf 8043618184630142189620) (lf 58827831877675) (lf 58827831877675)) (node (lf 1053962173196812426) (lf 1103500665894404116) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712130791) (lf 6125012668180596998164) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288604689) (lf 128658296627306) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 1080980471284400186) (lf 1450033) (lf 1450033)) (node (lf 1531272257522516036) (lf 1103503965503078436) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3162407) (lf 7453277329477995986980) (lf 3162407) (lf 3162407))) (node (node (lf 14563844233) (lf 8265096193911231774748) (lf 14563844233) (lf 14563844233)) (node (lf 32439015923739) (lf 8043744303011894837332) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126021967331868874) (lf 1103500669249847366) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3440987)) (node (node (lf 12953329821) (lf 136353804517462) (lf 12953329821) (lf 12953329821)) (node (lf 15235342531) (lf 1130500272620437512) (lf 15235342531) (lf 15235342531)) (node (lf 61030076801099) (lf 8191246156226359771144) (lf 61030076801099) (lf 61030076801099)) (lf 126454307315740))) (node (node (node (lf 106507) (lf 131954280759303) (lf 106507) (lf 106507)) (node (lf 8633913991695816810634) (lf 8265060178308352278580) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 130306155323589) (lf 1103490770423824406) (lf 130306155323589) (lf 130306155323589)) (node (lf 25636487230) (lf 8191048005539336503318) (lf 25636487230) (lf 25636487230))) (node (node (lf 1812111379) (lf 954855490448949276) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833297) (lf 1117021362931449914) (lf 132503030833297) (lf 132503030833297)) (node (lf 12617996333166656897046) (lf 1130500274902138922) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3178801) (lf 7010555475006696325162) (lf 3178801) (lf 3178801))) (node (node (lf 85232590957989897477251082) (lf 136354878160924) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4094124077) (lf 1080992567657316436) (lf 4094124077) (lf 4094124077)) (node (lf 123710025195735) (lf 5460866824533992112136) (lf 123710025195735) (lf 123710025195735)) (lf 3539301)) (node (node (lf 11208532131) (lf 7896017206044386557996) (lf 11208532131) (lf 11208532131)) (node (lf 116561454579844) (lf 1130534357481406472) (lf 116561454579844) (lf 116561454579844)) (node (lf 16175177933) (lf 7969660049559096819724) (lf 16175177933) (lf 16175177933)) (lf 16107503755)))) (node (node (node (node (lf 1204359) (lf 837768496066019380) (lf 1204359) (lf 1204359)) (node (lf 95119098552453) (lf 1116998272247398444) (lf 95119098552453) (lf 95119098552453)) (node (lf 5973352517) (lf 1103490769752735756) (lf 5973352517) (lf 5973352517)) (node (lf 132507124990160) (lf 7010501415318493364236) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 112711552966797) (lf 136353670062164) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577765) (lf 1080983769416679476) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510223437) (lf 1130514567479771162) (lf 6510223437) (lf 6510223437)) (node (lf 3195149) (lf 6272640667264605274138) (lf 3195149) (lf 3195149))) (node (node (lf 12147925139) (lf 8043591149838238384156) (lf 12147925139) (lf 12147925139)) (node (lf 12550824083) (lf 8634058116775067467840) (lf 12550824083) (lf 12550824083)) (node (lf 9076798001593970114710) (lf 1103500667773452336) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3522881) (lf 7969885257028256448574) (lf 3522881) (lf 3522881))) (node (node (lf 10478020865789331144716) (lf 981886984623177786) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819316910) (lf 1080992568059969626) (lf 12819316910) (lf 12819316910)) (node (lf 123709958062240) (lf 5903651732698609958920) (lf 123709958062240) (lf 123709958062240)) (lf 3391869))) (node (node (node (lf 2483134469) (lf 136351522545716) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583015338118) (lf 1117012565898772524) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979607107) (lf 1130491477332590612) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023635) (lf 8191210129628363997196) (lf 2023635) (lf 2023635))) (node (node (lf 1433745) (lf 1053962168632688730) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 8265006138411358617658) (lf 7449468967) (lf 7449468967)) (node (lf 102157552558725185994768402) (lf 1103500666699710496) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3277083) (lf 8191210140623480274976) (lf 3277083) (lf 3277083))) (node (node (lf 1237015) (lf 7896071240443822080028) (lf 1237015) (lf 1237015)) (node (lf 319511) (lf 8043744298613848326220) (lf 319511) (lf 319511)) (node (lf 1794139) (lf 1103492972534120516) (lf 1794139) (lf 1794139)) (lf 3375445)) (node (node (lf 4228112411) (lf 963886879764824148) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 1103464381204840456) (lf 1597507) (lf 1597507)) (node (lf 127008828350631) (lf 7305766411889671651336) (lf 127008828350631) (lf 127008828350631)) (lf 15436144651))) (node (node (node (lf 319495) (lf 1053944576446644282) (lf 319495) (lf 319495)) (node (lf 90068884532267570048622602) (lf 1116994974249336884) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388872717) (lf 1130488178931875862) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712122612) (lf 7010483405318030360596) (lf 16712122612) (lf 16712122612))) (node (node (lf 10805715085) (lf 131957099913322) (lf 10805715085) (lf 10805715085)) (node (lf 1369129474381430800) (lf 8265123232001670463546) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 119311307415701) (lf 1130500274633703462) (lf 119311307415701) (lf 119311307415701)) (node (lf 3309863) (lf 8191210142822503530532) (lf 3309863) (lf 3309863))) (node (node (lf 118757994446996) (lf 1117009266290098204) (lf 118757994446996) (lf 118757994446996)) (node (lf 11584825526706189451290) (lf 1080981572540874836) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 9224371956382669815962) (lf 1130534361642156102) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3277151)) (node (node (lf 123708011454621) (lf 136354072952922) (lf 123708011454621) (lf 123708011454621)) (node (lf 1613893) (lf 1130511267736879112) (lf 1613893) (lf 1613893)) (node (lf 1630361895557480490) (lf 5534689831825006821388) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 131951865421852))) (node (node (node (lf 1155211) (lf 981896878281670732) (lf 1155211) (lf 1155211)) (node (lf 26941055131685) (lf 7896161325630509187124) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062963875027697860) (lf 1130517865746268182) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3187075) (lf 7305658333195195957270) (lf 3187075) (lf 3187075))) (node (node (lf 10134659219) (lf 131952670900252) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607889) (lf 8043699256020504772672) (lf 132504104607889) (lf 132504104607889)) (node (lf 135804653084887) (lf 1103490771766001706) (lf 135804653084887) (lf 135804653084887)) (node (lf 3309873) (lf 7305766430581369323562) (lf 3309873) (lf 3309873))) (node (node (lf 120407060603027) (lf 864785697729937452) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362575901) (lf 8634058128869695373398) (lf 4362575901) (lf 4362575901)) (node (lf 15034212566) (lf 7010393326728413020168) (lf 15034212566) (lf 15034212566)) (lf 3457387)) (node (node (lf 11476983971) (lf 8633886968994110799916) (lf 11476983971) (lf 11476983971)) (node (lf 12027664488512300269574) (lf 1130485979237498892) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1957999) (lf 5903633720499123699724) (lf 1957999) (lf 1957999)) (lf 837764098019508268))))))
set_option maxRecDepth 524288 in
private def p38027 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8bc371c2c71fd91a260558683804203121e0c79b0d7508be33686690cca0a9c1558083059a08ba055c0050cda19a433280bb017e0e6c17980ab054e0aac117c1f904f502ae0028669017e0e6c17980df077900163718d0b01561a448158d27050230d406f86e31a161a448158d2701560a0461a807f04fe336402780a1034a32940c79025203602ac3718d0b0d2240ac6938281186a01fc13f8cd9009e02840528667000a08bc6b385411aea3db46b783c10a0235cc209850f1abd0f063338580845f199c3328f9f08e611bc6af8d4f081635ba002cd27050230d40d48c5d01ee0abc03d86670cca00146b38f9f08de357c6b78061091608bc6ba81c102ea05e605c86bb0f361a92002cd27050230d40d48c5d01ee1164157807f00f619b43338665078235bc3118489000a40546ba86830e5a1a2435f817904ae2e7a341c07b0cce11041e28d5f03b23e5a002c1750d761afc34186890d4a1cb405c800508810f0622c86671eda11e46ba8d4f200e07041e0501b8d2240ac80d9021190d40ae33482c707660e6a810d0211a4d406e334901a87830f040ba84410d7e1e143965029839a02e480686c8a01705240d64807808a01ca402c6690cce02040c446918cd20e641cf82c7077907463cd86ac815719a41cc83a10dc6342c33386690d22282c3328a3d04b2201c40280ab00f640947f680bf058e349c80581d11ade330c7b68d75200e40848085027818e0312812c669190e406e80d839ea03b03b4062501b85a20cfc67a46918dc61a4468546e38cd2199404186e28d2328241d080ab0cce01ec3488d751fda02fc06082ad05a20b1c67a8d2700be406a348c07b14120e8434880ab0cd240741cf502380fe0312810c0d3029a2fda80ed0070cce199406082ad05a20b1c8098cf51a4e329402f90110a82402c066901d1acd407e2378452a03b114c6b7846f18691a4650486911aea321c02e80ab0cce0e847f680bf01820ab416382cd1a4e342c03d901b83a2402c6618f6d1add405e04284568d23321c02e8669200e1a4403e8541194a28241d0839f0102199c3348189015602fc15682c71a4e07448088cc3019a069461a4a098cd20e623cec68d0dbd1a462b685610cd2199c33286450c76359c0428f9f202e147c6858a09146a16a42ee87790d221e7480d8ca5031a00b422b501b86a219aa3bdc7a10ef5406636f80b90d1a1aaa809c6690cce404a80bc6690cca1b8e1668276845f199c113c1d90af902ae33480ab073d05a61138019045d02c60409012815719a433380c105a20b1c166901519ea349c6858d7503e215f41cc80b3016202ac33383a1202e0b6c65286f7036a19fc66186e303be096c0b881691219405e3348667031206340ef8107198606dc64350158cd2199c0e281c1190e3294809c1070319404616d900f81721bdc806c7990d45402e333866501b60b6c37b867f0d4602e4244848b20090746334866701ae0b6c37b86fd0cfe1a2435186cd0172401c6ba857d0b0607440c7900b03123292805c18f0322064c62e8c352013013405050078cce199424b8493200b357c7cf8d66930719a4061839e9303199c322863b130615b42b28981130a14cc28c5003817e0e7a800c06705a23ffe0fb82369ffb15942c64ffb80963dc27fcc0dd00e53fde33486671feb02040c64ff38c7618cc3304ff18f5e19da7f7c6430c76172a7f6c669073d3fae0f283bc9fd30b5430a452d8ca614b43304fe78402080c3274fe58a723f127f1c6530ce13f8607681e89fbf194432f4fdd8d223f463ce866a8f3f3f642c645918cd616447e8879e9fb7163c7ecc7670d1f1a3c3cf866a9faf3e2c0184fd58256194418b83309fa716343a08fd18f421d9a7e7c1d51f9b04b40d64f8d8ca61304297812d09c51c0e3358f8d0e053f2e24e861e9f93194c18b813306613f1e32c85351f8b1944330478f8f1e18ba7e1c4a50c451b0e36187438f2e1d0a7e0c6510cae197a7dfc73f0ea71eb43a94fbd83be16923a5c7ad0e953eee334836b06da0c7413a4fb98f2e1c0a7dbc2ff05d603127dac09503ba06ba7d9c1db012a06ba7d8c6430c6a19c27d7c2cd04e53eb616582749f5714947d4c4b509ad3e9e02a83fa9f4b0dac1b7808303f20b3413a4fa38a1e141c0884fa187a6113a7cfc08507a6115a7cec655065d3e6e7cd8ddb082a37527cdc42b0832374a7ccc2dd0dae1e6437b436f8cd20dba7cbc50f0af53e5603484050cb6100a7c9c7850d6d3e4618b832e9f1f19ac3b88f8d8f2e1e8a7c5c1fb03fa193a28bc65b0a2e3e2603484049f0f01a42014f858cb215e27c1c61f0c4e3e0616480c49eff15942c84f7d8a7e3db47ba4f7b817a07a2331c6510cc53de603180e7048e01ca7bbc11f043600c2227c085089d147628e863f0a2d3dd65f3854117e53da604283cd1ed13dce03483cb08093dc60318f6f81d201ca7b6c5990af93dae03184049ed311ac2274f678c6e19c27b2c43b1ec715147b0c66b0ea63d7e3d6879c9ebb0b3c13b4f5b83fe09ca3b7c7a10edd3d661468f578cd61bc43c587a49eab191431b8f538bf619c27a8c43b0a953d3e2e28f429e9b1eb43d54f4b8c7e18dc29d86609e93043c0c3494986fe0e1450e491392920df448944c7898a131c0184f4786263d161c4837306b13d0e0ff82cb047d3d062b184bd0a893cfe58c85271651) (ReplayFast.packedGroup 6 0xcc4089822f1021198635580b8845f051c4e94225992e404c63941898646204433286690d5a268c3f886670cc2317c80d818d031200ac00b810118720ca4632822503ae26c41c58c73205608ba330c8110d5a18cc31d8665029e19844f648118cca19a435689a311fa0e1c1c5881093a7317c8408c388e831e843a048fd8cca19a435689a30c66191c4e987af0f421c4c85c837906ea23f44cb812b066142e633286690d5a42dc4d149d38cce19944ee86790ac215942b689e313a63fb6299859e90230ee44d846ad8d5a0cbc7f690b92026432c63990d9196206dc02e8d0f1022199c3328669031a0624015801f005a04040d990e519f2438c8748d3921d61254876c4571a5d43ae157807b206d43a63368665018a1844873c0e30c4d438e6878cf9055e2044333866508ae34bc87182d30db2338a871cd0f19f20abc03d90e31a7143968098c73036e017433386650cd2430413d809f055a0b3c2298d391a5e01f4871c495206d436640890cb21b2343c33386650cd206340c4901b005604040c78c1b189a01dc066803d011a1a7c3cd86f921c609ec15682dca1c718cc323866d0cca0a9c50d8331068e27fa86ccd0f0cce199433483a1077606340c4901b005604040c78c1b189a01dc066803d011a1a7c3cd86f905b60ab4157827b19f1432e1c683b70cca19a41c78ac2a1730cbc7f683b7217120463368665010601fc1538810a1730cbc64a8fed192e199433490e31fda0e3c64b4fed865e3fb48548c949fdb42e4333866901023fb2197c6ad21a60cbc64b838f21c90cbe80980810cce19a486590e50cca4364178832f143543663328b3121ca0cbe1c58c730c66191c31d8665067e0d1c6718241065e4362872c6330c8e19943348a0d05da2b0c50490e520260e34639833f068e338c52d8241065d43961c68c968d5b1ab4319863b0cca19a432f8af6a1c70e9c56150e183be0eea86bc4a10c451a1613086850dcd3fb67f68188a1ab159c33c46ad871e435480990d318e6438486b86aca1c3434c86fd01321b70cfc63950d19a5e125469c50c18102199433490d08d5b404c8698c7300ba020413e86330c7619943348ce321b6332412181f704822f6c13c865f1a1e42fc67c80d3050201b460d8695217a1e6c62686ad01ea430486ec3471665436e7fb86470c66082c19790d30c7619940808c4d0652436632f8ab2a1af434c040827d0cca19a419f83b9076e338c1738241203609dc6648c1b050a33e2869c66921a543561c78669192e434e85c839ea1a309e4867c02b1fed431e1c790c6a19b0cec64650cb877243260eb8188a18f0ddc862c31306b5430e13f8c8aa18302043338669217a313408d818f031142f604086670cd242f285fc0810cce19a401a80371836313485ec101034e062a85dc1d7036542e616a82c7209942de189838f06b5402606f9008a16b1c64390875d0a8d3f761ad87119fba1c42859c6ad0f361a52858cc910bb2327a857c669214d3dd67ba8bc2a15b199c33686651eda42ae3138610a1530b5c334904d214f0b541cf50a58c8618ec33290a38b9e1852850c2af0562336a84fc41d1a01423624b84932119427606e9066a10304047fb4c3f987e42045fd8191180542060cc8193187530fe61f8c89032a301a662ccc52102304a84dc6670cca340c7cf8d00a133017c15a909781721a9c342c6850db64152817c083059a19a4332827704fa40ba84ac6670cca114c8428459006a023a849c7950db53316144828119891b2e36586978f2a1a5a848c6670cca2f9c7cf8be2a05b017c816508f8cce199424a8499211b33ac7cf8ce8a117199c27584f30b0233ca33fc6a30cfe1bdc16f50898f5a1c42843c3cd090d42163338665010a3e7c2298c2108de3552841c6e520760b72840c27f181541fe81e8090a0fb1e6c34f507ba01e0b727afc62f0cd63d7c3c650798cf21eae3358f5f0f5541de6aa904f1ad51e8e3d1866aa0eb013c05046d980f6017c0f8905504ba1b643cd86e4a0e7077c1de507180be4152837cf6d077941b60da81930172023c835c6a30f321a72834c0cd05120b72833c07f008a0282832c90f0422248a805c14d2015418e02280470361418624a84991aa1417e03280c4a0bb1a1482dc6a7017141663ca8722a0af017c0308ce8a0ab07c4118501f80fe199c332901ea09f199c8275053805609ea828d01b1959413e2878580a09b02ac336863b0c663fbc32f904b8c422eca824c6670cca125424c90479a323e7c68a50138102404a822c03501924032821cf9f1ab9410664d8f9f193d40fe0248072a07b1a7c81dc79b0df140e604280c4a06f035c1d79010a06b0ebc65b503380ce01ca818c6b50f2a1a9a346c68d0dfd405603c807b1921402603f81a92011403603680b9201a1a4a35fc7850d7d3fb61cd8f9783ae0ef2055c2d11fd900167cb807f0156001469382c70d13260c0624005a02a001433682d7054a19a416686651f2e01fc344827aa05f0ac402f866920220e841cc502585a20e7a80dc1a5100940567cb8005053a349c80d8bf701a6405466182971a160abc13e866907320e7c1d082d119ea0b6c37d86850d2e0cfc8128c86a05b00dc036502580b6051c810c06d006e317280dd0151986406c67a814d067e321a80dcf97009e018c055824300e540560e486908daf1e6436b4f97800a)) (q (ReplayFast.packedGroup 6 0x184401183cd231e03128b0d1610a8245d46b084171aa244648d3c34519d54696042802308ad45862a091470cda1994334806522c2184430d9181232a340c68c91a1018a468e03f8c25054e0a043ff51a19a32340c1c3866d0cd203b40718cb90776467e61282a7232f0a0489c51958cce1994042918308a5460633686650cd2020c13b827b018a07e48ca516180ca199c336866522c20ae48c0808508a6115c0628611079a463e24380e10c4d46062a081c100f2016c6b080d5091a02e435387950db6105c6a8911920aa33aa8b0c541038201e48b0919120db426c8c0906ca2c319943348d030106432413d81eb231d451e0b8914722c2030c16a91971a6d4586334916123370e7c69b51618cca19a41aa91971a12008400e827aa28f05bc0b8807900b6451c8b0849d23360ab416482d5059e44f467c912f1a1e032401a828120d602328cdd1610cce1994308919b010a114c22b84a5233b008c062519ba28e15043349199873e34ba8b0d1470cce19b43329161010a114c22b83cd090e021c8cc82d5227a105c8b151998cda19948b080850cce43a62298457079a121c01180c501c243a28b0d1470a8246628a3c5410cce1994334835522c2008400e8023018609ec8a3519780f219b4332866906aa342404190c9059e09dc8c8827b19e635940f581f9057a466c8cb8d6aa337016c06a84890791466633490a71a5d460e25280c4a2c315040b880790cda199433483552306458404190c9059e09dc13d81eb03f246448c791978c22031430d919581c60aaa8c8c66901061994167827b005e199c22b518f80b6358467580d5091a0af41e4518386aa15040b7817100f2016c333866507fa125c8369181093a03b48c98d032306021422980c9006a031422c808f055a41aa8c0c5410cce19b4332918f010a114c22b83cd090e037c20b80c5059e3412836c49707fa150403c805b0cce19948c8849d2326340c6549183010a114c068803508b241b415682b3230218428c9c6430c76199404190c9059e428a8c8c5410cce19b43328669231e02142298457005e0f342438087082e460c167827aa31f105c6b0518d89d6050a8c5c6cb22f1462633286112232345430d8d54a30f35d42798c86a30b30d480f8d6ea2ef45dc6b3513d9a6e34c460d85412279460e6848c131a0a150480f8d02a30333dc30d8d04a2ff357c65b9061091e064c842517d98e631f48bdc43f22a142f633990bca2f3453467c51778ce635928aac3550bb2150c12f8261070a45528bacc850a8231f28b9cd750a8240128b8cd5f0ce635728b7cc87092a31f28b6c6cb1a0244648b4516ba2d60ae415d8d2d223234e28b5c6cb19f2340488c9114880713ac2015169a1361254685515fa22a457a885d10b18d5459e33286112232186c6ae848d1aa9401633386652009459633286112232186c2178d54a2c7199c3328d2d1a6e3e7c2a08d2ea2c3426c2a08d08a2bf33e415d8d38a2bb10441e68d2aa2b713cc0a1514da29a342a8acc45908a5455e02d8142a2ab07d40f98f5ea2a706248588ca4a2a31764222514f8ce6359a8a6c6731a11445615c911499fb104467e514b89d6452607c8142a28f115c6815145870a3d7a88cc665223110fe15c8355001a003c0bd843f04c1450e3398d24a2833e7c6b25061a0c2357c2488d66a27f1a8c05c513da03e34ba89dc41d1a5944e61d58355140944de88d82b319f144d605c907b0d461e6437b911119f209fc664513381721a8c3cc86f7075e0b7a820c6670cca124c24b9040a2630d5456f512f8cce199424984971a5e44b67cf8d2ca25744ac15f82c119c544ae67a82bd1a71353e2088d4ea087410c6b2512988223262893c67319f1449620b8d2c878f1764571844506af0d441ab83c6a033176457143c9a03208c21e3c3c707923d7a884c6670cca125424c9108a247176467c51218cce19a41c78abca23f016c01c806ca23b342c3508cd8a2370ae41578d0e9a973e7c22b8d5d079a10446a551198b8a185285ec5d91ac9310e01a8037181e42f4621508d8cce19948465117885234f288ac2c11a15444e365866d0c4217146808d15196e34b415c80d322230eac16f510f867a34ba886c12b0365442e19e8cf8a00f126c803510999723e7c65b51078ce6342a882cd0f068a31ba881c2c7073d44061c68ac2a1ff0b2430a50fda1fa3292350c1f90d4143f61aa8d0aa1f707e415347278e361c9a87cc07f0cca19a414a8276a0d741ac05c50f78d4a02e2859d0b3023543d667b83551a1d1b2e04190c88d4319943348083052609e20e6c6cb03991a5e34b86a0a1e70d5412d50f1897a158c2a347f180ce1fc2877c07b04b543ae7fb810103654396161827aa193199433490c8a1c71ebc389c7a10e2541d603f80e1053a41d286cc1d70359432e0f285a4a19307fc165827aa17318cc323833093a707241dc46eb8dd600443b0868a93630b1411b49a38a3e053c28a4997802e01140d9818a91fb0e1c1dc48118c3618423f8c2c51ffd1d562a386ad8f5e08be3d08754831318cc33386470cca19a435687f1031226c4117818d02020d1c1988996845f19943568669134606244d8838b0732325a0c4c1890cd208bc4088c97073e0cfc1688c8c9023204433386650d5a1fc433490c8845f199433486ad071e268a0c4c6650d5a06244cb86470c66) (q (ReplayFast.packedGroup 6 0x46a61ff84eb0b014666056915d1a16020c8648cf52332468e6af904f068a321a8ccc6670836105c6b98d6f0b2a15f288ec6a30f321a4c88f911ca2bb457484fc6cb05a6446484f515d9a96463c8ae9199233b45648c98d00a2b30ff42489158a31f0acc15e8cdea2bb352c0df807900b602e435387950e461b6c8ae918f2333413c67391818cda199416786112302189a8c7c05b0cca19a46748d0101060b3c13d918583d608c28aec6670b0213ac02d915d22c30f141ff4d079a0a1654683515d87fa45668c98d029a97199c2c0857d0c8618ec33282c90c22185430d85cf00d2413c27e85a501d603140418ce799b611561a28c6a815b1154056856f8cca199c6a540ad8ade11546ba80790cca19a46b28ce7018e034406980c919823494618902b00fe34dc87c8d090bb20d5442f80ad0dcf0b1406240ad81a634940648c3121f234240568cf303e2098437387950db602b402d9054a2ab174c57750f9858643e2673c4551aca339c69b856f0dc64132673c56f08aa35d424a807900b606fc16080b90d4a1e6c35d86e519ce1b2c68485d906aa4554130800b02e5339e2b784551aea125403c81bf00b60b0405c86a50f361b946798ce71a1217641aa81f104c1339e22a8cf30ade35d424a8079037e016c16080b919ce44f469245d78bae3d7a89ec083058241b6332866920bb41ec13e827903d60f22673c0830d4a1e6c34086a30f321a7422a807900b6199433482c321f209dc13d8c3104fa07ac01a8439a1d2023421c898382da004222ac56f20da260c22a8ce720ba032406a80ab227941764c1856f20da11546738d390576021480381c100f2016c333866501721a8c3cc869d20ba02ac6879163082e445c89e505d8ade401c03c81c1130641b422a8ce71a720aec02d80b90d461e643648669058a451c8d4919c99cf070403c8ce7058a463c67382c522b1339e673905d22b319cc80382b900b602e435187990d3a19943338f9f1abe349c20b80850cce19948c2911785024564874505d8ce6457222ad06d0ade115488b905d01a6032406a913d058e458282ec56f20da260c22a9117010a199c3328457079a0ab47cf9007038201e48cc82c720ba46ba8ccd19922c5445e04286670cca115c1e68f9f222d339e06480d50ce6461222ad06d08aa339c06880d30192035489e9161228e40ac65e4ce7930615bc22a8d3905761994333906d1f3e401c0e0807900b602e43538795235a46bc15d8667082e468c7b48ce6a35f34e467490991a2946b62b7900700f207044c184551a720aec02d80b90d461e64364906d228e468c8d4c6650cce3e7c3348565082e34b41cd902b0742074c65b5147810a199c3329146a34719a48cec39f1a6111562b7906d1306070403c83550ce611528cdc3cd232b0384243445588aa032406a918488ab33d40f882b90cca199c7cf8085200e016c05c86a50f361b9412d915d1a4e353c14083cd186a11cc22a515d8cca199c7cf8d5f010a105c6b7914781de467422b4983a28e41b404286670cca260c8ca82cd08ae45748b15199882234aa8cac98320da021433386650cd209ec01784569a73001469c4983a0da0214333866508ae0f344c1518f81a603548b0ccfd203e34728a3c56f0cca199c8368f9f010a115c1e691178ce6353e6a78d5ea1d300d4048506d8a8215bc80381c100f2359c88b906d1a06458469782d1058e451c87451618a8215bc8a7506da22e15bc2a0906ca28f0344069918f1971445e2b785410cd2453c8cc50e999d6426468c506d9ace0b343398d2e8d0b0cec675456f8cce19942b786851a9702146a546ab810a199c33284570046465430846858ade451c03c805b1aca1aac15682c905a60b541678d2519e634dc68480d303e206fc37f843d0d091bfe02d83c88d571aac2b78d65228e01e433286690c22186c69291811a1241b415780d300b610746ae911919e607c482a83c90db610f43ca86e704c11aae2b78d6500f2016c6b580d509121aac15682d305aa0b3c6798d371a1207c40df83c88d5715bc6b586690d56342437f906d837e466a37fc56f1aca122406a807900b6105c6ae911919e60adc84b46ab8cca18443368669010609dc13d8021018a0bdc313456f8dfe1aac0608541038201e433386650ade3e7c229846b083a445a82ec05b092e41746734cfd81a6032460b4ce780b61b6c208905519cd260e2a08cfd213515be16782d305920ab402d8d031a3233ac06981f10ade0f2237fc6ab05aa1bfc8b184171a611bfe35582d3055a03042a081c100f2199c33286ff13063e7c22b83cd20da105c2118d3ca0db46a46aa498380b6358467580d5091a425a37fc6ab059e030c2a0906c8d5715040e0807900b6199433491611306184430d918121d234bc6818d190736034c15783a105be1bec37f87950ec21b6c3559055017233ac24b91191aa143a633386652345260e333866d0cca260c04290e8a35310446a149838cca18448a391610a8219a46978d61073646a481589830b4232e48d5c58910ad46a633686269307260c7db518fa05634628b0c541228e199c33291610c22186c8c0918f2342468e0428457004646528d0c6650c22186c8c091a12346031403380692149468e68c866d0cd2468a8c7c541083a426a8c0c6650cd2020c13d802123014586333866d0cca4584042845308ae) (ReplayFast.packedGroup 6 0x2b40b68261018e034406980c901aa469c6af9095058e1a4603f868884c30984055869104c21b2c20e816d0cce19946968d0f1f3e2b2c89b90d123691a461308669058a0e7c16b841d04c210bc16291891a8605b486891ba84c310bc20e8667015a158413086e920de40bc7b68690a1431b240e9509981f2455a817c0790cce19946768d1d1aaa31fc7cf81bd1ac2125484c902f1a0941be37186e984c217fc20e816d0cce199469691b71f3e4342130c42f0cce02b42be858102da34e48de8261236634e416a86690736199c8374261815a05b433385810afa10bc8de841d0b0613ac03c866519c634b468791a71f3e413c8c090a1036a34bc6398cf9236a10f407c81f122ae1ac435b87990f0a1b2437481cf02de09828dec66504be0b248c284fd0c22186c2d251bba2d646d28dcc5330a3546de89591b5883a02b4333858109d605b403c805b1a5a413c63980f9037a40c605c9031028546ce336866505aa42aa8d3c6671a623db465851998cd206d41cf8cb0a32b14cc2d251858cce3db48158d30a233199c2be9119077e0f140fa91698cce199480b51198932199c2c084eb22d12bc63348af082db02b4333816d018e034406980c901aa357c84a807f083a1b9c88c8f6d196e329c8bfd04f068a318a88cc56118fe0d1467646e780ce1b9a84ac66718523db46034d5f8cce32b47b68d1c99a3199c42f8f6d195243e4603485f985243e468242dd9a1643e461a425f8c8618ec3328cd083e71aec37281f282db02b4333866505ba0d5412f8433010a3e7c229857d02da357c84a8d432226217c8b286012009444e3368665093a123c80290c985a642aa84ac0850cce19940568457079a3e7c69e857d004609540b3866d0cd242548648d15084642146aa808705023db41538cb7035e064c48250958cca021433384531f3e10cc0b38669200a123c8428d55010e3db4250917f035e24da6afc16d015a097c24586bd810a199c3328457079a1af42be4c258b2a106c2088d4682db199c056825f0afa02143328457079a114c22c8f9f05ba0ae40df807900b602e435186a70f321e5434e86b5184a34f401d816d19d2350c68a8423210a0a040484d43810a199c3328457079a008c229866d058a451c8ca80c482db097c04286670cca02b422b83cd1f3e15f41df858105ba0ae403c81bf00b602e43518799184a34f401d86a50f361a0434e81f1068a004463c816d0a0242542168d58984b105c35ec41b0822351c2ca8d4284bf0b741aa81bf015a01e402d86671abe16042be84eb0b06428c12f8d5100d2413c63e80f902861ac435a87990f2a1b2435e8173086a2b2c6b3848f1ac23db465c81d303260eac6128d1900fe0b146054acb85a6446221ad1a718f9097e05682dd1abe428c333857d06aa19943348495091210d421e8acb04be217c6b784a115e9217e169918905ae444a12fc6650cd2218442f86670afa4614864825f23230d1467a5185870e1994334838d158607941dd5165870e199c33286691aaa34547b68cb70776452e1d58ac2a22719b433286110942189a864c6430c76199416486151816173a851c6670afa12440fa4d5f85ba0ae40df80ad00f2016c33380b90d4a1a9c3cd87950d761b9435a841d1abe07cc6a8904f229631f26afc41d05ba0ae403c81bf00b602e435387950d6a1a8c3cc86f7070e02b483b8d5f20ff199416986110c2a35cc8569112a0ef199c2c084eb00b6452412f4d73858a45926afc0ad05ba0ae403c81bf00b602e435387950d6a33a46a7c1f10dfd31fe83b8c7e84bf357c8278c8683eb106c20b8d630b2a35820f9c355057206fc03c85430bb2098412f800b03ea07cc8a2817299a30b2485144398b2a106c6b942dd837e02b403c86670cca19a421c8433010a3e7c229845708b200bc1e68cd11306464413d8279058609f46a790051a2a34f4247803b210a41fc16e4d4f8cca199c7cf84991a9d3346333858109d602143328457079a0efc0178f9f070e016c33489832192464413d912b058602e435387950e46353c668916980b60ffa4c1c4331306426a21cc0ad22ba466421c849920c245a48278083219245bc683c345211d10e68cc82c1037e02b403c805b0cce02e435387950d6a10e43658d071a02413c8a58c6a9a0f1b2c4c1c6670afa106c20b8d068873466416081bf015a46b421c8983230946c61a28c7ca30b02b40df82c100f2016c05c86a70f2a1ad48c28ce980b6199c674904f18d2452e8a58580a30b020c160805b01721a8c3cc86f7070e19943348cd1209e44148c291af84f209f41c682daa30b1a9c3ca86db00b64612668c0830d461e6437b86930cca19a468a82dd04fa09e40fc911f199d0b7616082dc93070b0403c81bf00b602e435387950db61a8c3cc8693130633ac118800300d9260e03c83c500b602e435387950e46199c8d44439810601e402d80b9015a199433482c30d4243e413b827b04fa00840f58983181610e46a84c0b8cce16042be80c509fa03bc07585a488731a943cd86810d461e6434e807900b6333c61080390871260e03c805b01721a943cd86810d461e6434e8c0b00721bfc6758c0f078a260a605c6a50f361a0435187990d3a01e402d8cd118160f1401a8983930602328d6c2c100f206fc02d80b90d4e1e543918d0319b646b4680904f08a946b602d8667078a)))) (q (q (ReplayFast.packedGroup 6 0x3084565913a98430b4c03380fd015a01e4333866906aa214c0bd800b04b60a0462480c501c62b2c20e8c208db710bc130807900b6353c89580b90d461a9435387990f361e5434986bb0db633a483b842f04c201e4056835502f6000469ec05b00d933a6217826100f2016c6a7912b01f633a46718cf9010641b2674d019085e098403c805b1a9e44ac05c86a70f2a1ad469e8cf519d2356269ec42f04c201e402d8d4f225603ec82e90191a9e02b4685909b086646b469e505d810602e435187990dee199433483c903d646ba80cc42f04c201e402d8d4f225602e435387950db60ff480c905d06aa41de82a8ce2a0bb18ec32185d3015a199c3348ae0a08f038c05050199a9e44ac217826101f601e402d86650cd240646718cf90106417280cc0ad1a9e18ec32183fd0ba6199c334838f15c1353e217826101fa01e480c911b208e353c671504780f203ec7b4c05b1ed1406607e9019205f460467c5019885e098407d807900b640161598f6981721a8c3cc86f71a430e3416f4261837e06d48d383c681f703f407d904d215e03ee07e80ad00f2016c68781bf01f6349c16080b90d4a1e6c35d86e50e52098468a8d731a421b2c8bd8cf69a43343c6938d2119bd098607e8d0f037e01e402d80fb1a4e0b0405c86a70f2a1c8c69391191a0d03ee21780fb05a610748c440fb81fa343c0df80ad00f2016c33386650cd2463c66f80b90d4a1e6c35d86e504c235cc8c08cf721ea03ea130c0fd1a1e06fc056807907fa464c87a817b083603dc07c82609ae7199c33290469ab319cc6794d43871a4042690d1430cce160428791049a0f343c8a18d26989319b433290c8984b199c5cd426198de34840a58c4881fb02b4333866505ae03f403386cb058a09846128d0722da46246a18d39092a333c07780c50c0223026a1d007015a199c3348adb06aa176c4298c0a9a0f309416283fd0922333c8a381cf20c1333e6a18d60984b122c2478489200a2b2c6a18d5084c303f41628261184a06fc8cc902b230a0f1a612c0fd058a19a41cf841d04c203f416286cb00ce0b5c056807900b646248b580b90d4e1e5435a8ccf184a341c6ac4ccf9a6234e40779147199e0312683c6670cd2341a6acd1271a1534f63398ada9a0f0d544298673018a03bc6b7426181fa0b143338261037e06f48cc902b078e31cc2c0850f2249098607e82c50cd20e7c13043578b1222d2130c0fd058a019c056807900b6199c332841722d602e435186a70f321e5437b86b504c20d5c6128d391a6e34b47cf8c0b199f1ba46974c25858a1b2c03380ad0cce19943348adb0b0241dc6a18c2506aa2b8c42985d918163542612c4eb00b63404287914918d52b6e33386650cd235746848d751f3e0d5480c8d6486af2b2c83f8d5c84c301e402d80fd058a105c8b580b90d4a1e6c39486cb015a199c332866915b6098467c8d391a5a3e7c1ab8d2e95b735cc07e456f815a01e46ba8d090ade22ec6b2426181fa0b143658067015a059c333866904c203ac06288530ce643f2130c5610ce6098243fc45b10fd22ee1e291509023199c3348adf0ace2b6a1abc5d9205e0d5c57143c7837e070469b4259893a07242c485a104b10e4665882b91951096633386650cd22b7c5c98259072233e207ec669220602b43338665085e03f469880ef078e073c868843f22590f1e21780fd1a6203bc056807900b6199c1e38d37234e06d40e78581225610fc27580b91a5a1a9c827879518e61ad484c43c7885e03f469880ef015a01e402d86670cca19a40e081cf225634e405c86a50f361ca421f8d2d00d23e7c69786e9018a0b0c1e38cf88dd3199c33280832246230221fc6670c8618ec332866907fa174c45b88bb17322b8406282c3173633e417282571475073e33282c9102103f621780ad0cce19940df80fd039e15f48da8583087e176c7cf904f22de0e3468386671ade41dc7b686b119861e6485045db8cce15f48308d551ed2165469e84271ab110fe333857d07fa12648308d6f08733da461241cf8cce19940e790071aea126424a914122e1073e333866504be0b243088f9f0c3635ac2498d6081fb06fc21780ad00f2016c07e91b5225602e435387950e461ad421c911919d203f421781bf00f2016c05691b5225602e435387950e461ad421c91190d461e6436486930cce15f42c18561068a31fc7b681cf209e318c1c681d2839f32dc0e7911f031e064c6679075184110e6333857d1ade10e483b40fd837e10bc03c80fd0dd206fc03c805b085e03f489580b9015a199c33286690bb60ff47cf843f228a0d5485e8ae2a28b01a4898c6731ad6342488ec0ef237510fe0df807900b602e4352879b0e521b9435d80ad0cce19a46b7911d200a03bc1aa81f1087e1104429817704b61164045818f04fa029c61a45db815a199c321863b0cd2174c2ed88b715c20d543398d0922622e6a2edc0ad0cce19a488e835515c103f6332825f05921844034861b212a33b468282bd1a9d03ee0f88ae302ee05ec12d85db01fa03ec8a251bd8f361ca28ddc083058603128dbc08508a546d6333866904be0b240348c0b1a9646ce1aa8852a2630b0c84ac6650cd2020c13b906f85ee0312817d151088233e422d90f918351ba6679867319e9098624e85a1015a199c3348d75198644742c4913082db306c87c8cf8815b) (ReplayFast.packedGroup 6 0x31fa0b6c0fd083a22fc0409013100a115c3338669031a007c080899f059e03cc8c7805b15921604275845519b631a4675807b02861ac435b87990f0a1a4c354816d017111563338ac901fa107445f80812026201422b8669031a007c080899f059e463c02d845520aa01ec0f886df0dfe1d8434d91b102db03f405681890cce122421e8ae502d92b2607e841d117e020440284570cce19a40c6801f0202267c167918f00b62b2466d8c4319e601ec846900c959303f420e88bf0102404c40284570cce19a40c6801f0202267c167918f08aa46c40f8807b0dfe124c1a28c84933f19b43328611018a21fc31348bfa31e02b43338c9f1936323445f85810a1e260e1a28c5e917f02b403e8c9501a603ec65190411ed121fe07680e303651a2605686670c7619140e181b901f6318c2c0857d0bb7165c28d445781a2034c8288cfc88a731a4845814285bb16048dc857c82ef446c89b8cf682db05dc676902d18a903f605681890cce199433482dd02da325c69c8081031a00b407e85d921d903f60b680fd058633e20b6c2dd0cce19b433285db0d960b140b6887f116e1274042845308ae466c37345db815a199c33286690d12176c0428f9f08ae326c016818c8bb71a2416e80ad0312176c809816d0586213c45f85d9086922fe6818691a02602b40c485d919cd176e0568c9b194a22dc03480830586302c2ed4689815a199c3328689010a115c01683cd1fee44a2344c6670d121604275857d07fa0b74895863b0c8a1a4480991b88d230ff483080ad00b6323464f88b7078a1a841ff8c8b0e4a07b43b086df04611a2616e80ad0cce1994348808508ae00b47fb86888d230b7405681890d2205b4161914d217a404c427416d8cce19a40b648b7815a454a43fc0ad0312328465291472161217e3398982909f464464346bd8386321c63e86ab8bb231aa348c0ad0d1332942edc6731945110e333866d010201fc0428c03090621fc64f4437857a336a16ec1cf059202b43338669085e32840b6c081100a063400f810102da03120bbc0ad01a2032406a8cbd1852406c650416d81c203ac0d940fd815a199c3328669192e33e40409053031903ee0e181c7190a404c65140ad81f6031c05680fd19fa01fc82682d50d1103f605680fb0192034406382c720561a4460340ad81f6035406980d101fa0b740b680ad01f6034c06480d501fa05dc06386670cca10dc60d8d3900fe407c69785d9117e03144ee82e9173d10e633386430c7619942e98b98886f199c07d80c70cd202b40b6835510a6213c0628439133d05b607d80d301aa03f4068816d05bb357c683416d81f6032406a80fd01a233440b6918b01f6032406880d519a203f416e80ad086e45148b8443985ce2b6a21bc6670c8618ec1fe85d3116e44c20bbc6670c8618ec33286691a3a34c46b7885f06aa2b8c2ec8d6115c23e7c66785d281fb03f40e780fb01a602b42b78d0e81fb03ec06a80c901a602b431986670c7619a468e8d3110be0d5432f8ae681f703f407d904d215e03ee07d80fd015a199c332866902ee10dc8038261088610e41aa8ae30c0235d47b683bb19860eac55e443981f610dc803842f0cce19948688d391a6e3e7c24c85da886f05dc07d8c210872019c56582d30d5610dc69684911a5d10de33286110d5602b4333866906aa46845718853086e03142528ac8887305dc07d80b5016e016c33384390d7a44bc6718d371a5a160428784eb18e603e48ab86b70f0a1b7482a46bd815a03f42b7c3b715b510e6610856f02ee03ec3338491092e1af469b8d2f087215f235ec0fb092e124421780fd015a0d5462e86bd2145317612a86670cda19a46b2901f054e30c41408a0a984303ec21780fd0cce19946988c4919da30846aa8f9f1ac2124c1a28c7e984303ec2178491092e358435e8d6a8adf03f4687842f1a3a03ec05686670ade35cc2498d2515cb3db41dd8adb871a44822b7c0fb085e03f424884971a321af4692417781f610bc07e80ad0cce19940bb900704c2110c36d8499092a260c7b685db077644247cf856f1a5d260e333866520851b6e3338d391aea3db41dd8cc30adf0eac890444381f6401c21786670cca35bc6b58499092a176c7cf8d6084c34124693417781f603f48c08cf902ee426c219849322ba34220bbc49722b2260c68440fb81fa03ec82690af01f703ec21780fd015a01e402d86670cca098436d86cb226e02e4352879b0d761b943948c2119d215bc0bb8d311a7234b47cf8d2f0dd217648a88443001a003c22c817504ba063c13e82811836038c0534177a26e098403c86670cca19a41aa8ae310a605ec0bb8ae5001603dc07c818f04b609f4140827f210a31748be86730bb22b6c8278d508adf33a4610842f04c201e402d80fb01fa1b6c365913701721a943cd87290d461e6434e80ad0cce19942b78d311a7222ec6978085203e445c60d456f99d23084217826100f2016c07d80fd0db61b2c89b80b90d4e1e5439186a50f361ca437286bb015a199c334835510a605ec0bb800d001603dc0c7825b04fa0a0413f8ae518ba19cc8d4856e98bb317461a8cd900a6411a572c6690cce19b43118ae499d310bc130807900b603ec07e86db0d9644dc05c86a30f321bdc67c91371a413086217826100f2016c07d80fd0db61b2c89b80b90d4a1e6c37286bb213e)) (q (ReplayFast.packedGroup 6 0x10dc0b880fd1fde10fc42f8d66887f19b430f8353184905c6056817117cd03f607d80830cd21994161827b0042097c605814d077203f20b8c0ad17ee12545e7805f02e1097e03c81bf069a418482b866901f6199404182c304f6008413b827d21f21a8421b825f0873039c062443781de031221ac67317e50d3607d86690cca020c161827b00424254308425f815a2f9c0b8c0ad179e2fac5e58bb9057a00fc22d80cf02db41ac04840fb8c8618ec332866902da03ec8a981bf037a0f1c6978cf91a7231cc82785d90ba610e40b88aee81f70d3464b81c301f6097c62f434d837e06f41e38c7304bf413c12f416d82da0b741a64403815a2f6c1fe80690cce19948b18073008e01148318c3f12cd0b7619d82dc86a715048ba834519e50d3686d8ce285bb0cf463441f386a60d342a185d682db0b7421a9153086e053416e843522a610fc82783fd086e039c032816d0cce19940f98d2f1962458c69c86e90bb20314805840312ce064c60d41f3a09e0ff48a9901508aa217c1aa904f01ce019433386650cd212542ec885d15c621842a081f3018a33043cd86a50172032c2018c3088ab0d5482783fd01ce01943338669198645cc42980c52016100c49881931869110e2218d74887f18ec32185d3086e039c332866908ae34bc6968d39087e176422a44578c76190c2e980650cd20d54578885b1f6e0e3456044438b42110c6b7445595de05bc80589728887199c33483550ce62b7c2c48cc2886f02b433386430c7619943348bdb17ce2fdc1aa85d915c63dd48279154886b0b7403280ad059210d4075825f018a413c0a68bc3015a199c3348f7523662f6a21ac1cf05920194056866d086a062464f8bc319423224073825f018a413c03f84430b42328c241843b0b12220221ac1cf05ba05b480a825f209e10d46798d65198235ac02f81f1091203641e44435839e413c2d083fd059201940568669086a3dd48b1854101ce0d546b08cb92356031221ac1cf209e16841648065015a199c21a835517b634c465880e70b1222d40624435839e0b2403280ad0cce19a44298adf1022031428280e717de16145f543579a62036465842dd815a2f4c0a68d0305ba342c24a8cdb00be02b45e980e700ca05b480a8ca906ae02e40658c1300fe0314201c04501ce0194805807305c2419a1abcd0b092a336c02f86670d4e1e543919179209e160468084eb22c10b760568bd3029a073c68282c9015a2f4c0738c911a0633e403286671952352c06285a11a1215041ab416d82da0ae415b8ce282db10dc67c40fd95b61a142a0833b19e502b607e80ad02da41320fac7850d5d05b685780ac81fb1b8c056c0ad0cce1994334816d192e02040c6802d21da02b40b68225192e199c07e8457217e062403e81f519c61b2c67c81770bb234e41138261038a06dc69b8cb11eda3122130c05b2019089e2488acb1a5907d603e80ad02da089464b86670cd202040c68101189a20140c780fd08ae42fc81686950f361a7c0fa81c5036e34dc65891a72036306c22d808e83eb03f40b68d0f015a089464b86670cd202040c68101189a115c81686930f321ac435182b100fa03cc02d80b90286124c27585811a6d05b60b686650cce3e7c0569169005a0f347fb8c990822326a0b6c0ad031205b411386cb116e404c35e816d044e1b2c45b86670cd202040c6810101e600b407e8457202644540fa805b00d609846a88c7d1a0601ec16e80b92226401c6b084031ac90b76033805b0d4e1e5435a82dc84c305b411386cb116e199c3348081031a0404079802d01fa115c809911503ea016c035807d04c202e48308493092a12246ba8d6f080716047b684fd02b9098605681890d961a24033805b0d4e1e5435a82610bb2340416ec4030285098635187990d26016c810422783ea05b407e80ad0cce44ac16e9013100a09840e181b901f6089c631426181fa05b40fa912b05ba404c21a816d225603f40fa82dd015a062422a869104c2124c24a843d09121b6c6b74691a182115c809869100fa016c13e8d428d2331bc1a28cde88ab404c348884e85bb02b465288b7192a327c64d8c8d00fa125416e81c301f6413c62f42dd81a602b402d80b90d461e64349898301a602b416e80ff205a30ea16ec069010602b402d911f00da322c019803b03f200c41e58c9883eb05b407e80ad03120b7436588b72026115c35e88b70cce44541fe906108aa1aac0fa857c8d57199c3348081031a03cc8099115015a062402d807d0d1202e435387950d6a46342c04455916e199c3348081031a03cc80983fd20c202b40c4805b08aa01f405c86a70f2a1ad434486ab0bb2461c0a146ab80b6456c68446898d56321a22ac05b1a0631f46b2807b09e640c2229cd1919ee176469342dd87fa1154809868908aa199c31d901307fa191416e816d225603f422a80812026115c3338669031a03cc1fe906100b621fc05c86a70f2a1ad4229816d01fa44ac22a901310fe115c1fe90610d6e4414860827d0dfd21fe322863b07fa147c32185d300fa31f46b284f311551bfe02d907a8d6f115422b83fd20c2016c8a6807b212d115605690cc82db03f405686670cd210740b6806718920b4c5658c9b010220140c680c5020221fa0b6c41d01fa02b433388bf202605b40e181c7037203ec3448c630b0213f47b68c83085a) (q (ReplayFast.packedGroup 6 0x10f48b244398cd2018442290351a290f1e07486670c76191403f9067014a06b480584a102ae0f1a05cc0b90d461e6434e8439195a331c60b8193007e0a140464439998a41ea201c6670cda19943348047008a418c0258c3f090a24c449a843b12590e4667b8ca9233a340406b806101721a8c3cc86f722210d5e16980e907761b2c033902308ad08e607d8171189105ce36580ad0cce19943348bd317ae2f1c35083550d620eac5658ac3157a31245f1843b156e11e42078bde82e303ec03380ad0c8618ec162817102e60d5c5ed824504720d5c69780fb0d9633e40b98d390bb202b45ed80e7048a32c40338807087d0d5e0b9817101f60b1403380ad0c8618ec1ab8be7048a0e4411cc4030b9208e400c8f7087230d5c0568be701f605cc1c843c78a3615e21abc0fb02e205cc1ab8245058a019c20180e7048a0b141e3440381ce01cc00a8c0a878f019c321863b0b9210e411c43918cda187c0738245058a0ee41844357815a2fdc05686cb17a60ee41a6417381f62b2c0e7817304b3039c0f9c24500ce10e44d84173815a2fac20a8be282e303ec365901500ce02b43338665078e05c45ed8d2f19f232c469b824501ce124c2a081731a72457c2ec88bd080634b445d87290f361a9405c80cb100e306a0b9cd37092602b45ed8cb10d96073c5658d3106ae34b412c858900c202e435487850ebe15d427984ed18e6054469a417181f61b2c0b88d651a060d548a780ad17ce359465c86670c7619a432281cf159616846b0858915be15b456e851502a2147a0b8c0fb0d9605c41dc8173198234241aa83a908a905ce88383550ce611541d48cc282e30f1c07d82c50d96405431986670c7619a40e7817101ce2b2c0b981f3072209141dc830104fa197c353867f01b232a466083550a822b9a353c6670cd232f46b58d050a820d541d48abc8cff02e4352879b0dca1aec33f84151ab919fe2a0867f082a340233fc35521e6002c0bd439185720e446848d050a8209620f9c2c50922459a0b9c5a10cd201846808d5d1aaa32dc1aa858910a905c60568bd306aa05c207dc0fb219a325a07dc17301f6338c0568bdb067e053463940fb82e6338c07d8d0f0562017c69780790cce32c40da80d703e6434405c86a30f321b2433f83af0db519fe6978d370a82190c31d866d0c42172c61241f39a1e32c406b81b50776338c158805f00f20ebc3538d370cfe02e42488d2d03e607c481741f3856207ca33fc0d7056219fa353c0790cce199433484930a8240444368abd163e09f412b8f5d19f11a16167861483e706d402f86670b02413c11884eb18e61b7c07c87610d72050a0b9c17301f619b433381f30d0a3db431183b70d6a0e9c334838f15890d36332866906aa0d322a1c5431ebd1a7e05686650cd22f4c1aa85d915e91a160b9868522ed10d6056843488ab199c3328669157a2b0c2a085d91ae907ce07d8173231e06fc33381f31a3232e41d580d7229e35942be869f0d9a1e1437e911083e703ec1dd81730d561ad422a86a7074e329c8bf8cc30cce190c31d86650cd2174c58e8ac103e62caa353d18f037e01e433383ab01ae1a9c67a908f0afa1a7c36687850d5202e402e9057209e31a2353c0d7075606fc03c866700be1af424a86a701711b6e34f857c8d7b017c06b83ab037e01e4333857d0d3e1b343c286a9017212448d1469f8b06074a22ac0fb02e61af434f845501ae125402f81bf00f244f222ac4551ae91af622a8cc08d6f064c4a0892b03e6251a35ac33b19bd1ac605686650cd22fdc5e98bc70bb20d548a544538cca19a422990f522011abe06f80c482e703ec8c081728d4319b415380ad17a61a845eb468581f60cec34f417382e61a122b7c6670cd22af46b2856d0aca2aec7f68abe86a7340c68c866d0cd2467a0b9c0fb02e61aac357856f0cce3db40a683528d5f199c7b680fb015a3dd42b746ab81f6463c0df80790cce199433483bb0676336c66f8ca706aa0eac06b884515862af421e8541017233cc353c6a30afa1e642c190a08d4302b43348bc7232e2ee2348c6a90171115e3368669054e06bc22b83550d221a842a08cc1232e30c2350c6670cd22af450583ab0502301a348c6670cd232b460b8d250326150449844578cce33dc6098ca91a12064c1d58541128105ce07d918f037e01e4333866902e60cec6768cdb19be122406d83550d221a7c2be86a108ae09f41db83a7108a4042350ccdf19b633b43368669054e120c607845b0502281a34fc45519e51a4619d8cdb06aa03ec66f86670cd20eec65383ab157a15042218cf288af03940ec906688ab15042b744438afa46542c0425b8b42199c67b8ca91a1234141d585410b122c6a0b9d18f037e01e40568bcf17d62f4c5eb805f01b612241aa81f101721a943cd86bb0dca096c13e828104fe2ee45e5807f009e110c80480df177a028407b818f02e5110e1aa80ad0cce05c42be85810b4a0d142808bc0887f34c4697866d0cca306c24181af08b6064c4a94439803201ca1a6c5d92201097e2a08673088505c62d080ad0cce19a47ba8bf317d62f1c2c48ade81fb0cfc67140fb81f6020c3348665058609ec01080ad01fa10e45e140fd8cd203ec3328083058609ec01080ad01fa10e45ed40fd80f20d3433480fb0cca020c161827b004209dc13e90f90d4206fc12f83fd1816) (ReplayFast.packedGroup 6 0x1eb434546b98f5a1de235bc71b0f111ad638d87628d631d843c346ab8ec21c3a354c7610da91a9e3c2870c8d4b1e1436646818f361a02351c79b0da519ae3d4866a8d431e9c335469f8f4a19aa317c7930c5d1a763c8862e8d171e3431744bf8e7a12fa008c68b00211a1e34380108d031a04008467d8cfa0042036c0d100b601b2344c067136114b632c852c8cff020c7d6465f81063eba2f7c0e9096102a603f80a8814b01fc05243338caa0cca2f6c0671e9d08de033823688a3021422845e98cca17a211fc067047d08ee033823a847b019c11e427b810609ea139c08304e509d6041827484ef020c13b45eb81063d6a13cc08304f10dae334836a89c7194c27145598cce15622f3c6650bd9156e333855a8abb199c2ae45578cce155a0a2c0650289028e03f80a2814301fc05040a780fe029a274c65309d1139632984e489c3194c27044e78ca6139a2b7c6650bd5157e33285ee892719942f343318caa0cc219ac65506690dc6334837086db19a41b643698cd20da222bc0811e91061e0408186830b02040c2418b8102062a22ac6670abd101e034840681fb10cc07e42dd81060b72056c0ad2121114e32b8fc4888719547c8443f87a63e1a21ec0671e8510e60568bea886b02b45f34409815a2f8a202c0ad17bd100e0568bd6878f02b45e94393815a2f6a0e6c2d5018901b60e6806c872316c401843578be619c21a9c78b0de10cbe069902c857317ec15242278566035c1d582da844b40ec37241cf805e08b20c6c01f005a10120c4c069081105de2be857f099215720b9c0ed095905c62b38a3081fb1b8c01e40b98e361cba01ec0b9202610e405c81670312020405686670cd2073c0c6801f007a2f6c07280fd0d9633e42ec82251a7103f605c80fd007b02e48098171076e073c80d88050346059c0c48adb087a10ec0b986cb02ee0cf401e422585a6031201ec66d0d960a9c03e866918de30e45ff8c6b074e00f40668281057228141c9816c839f01f405c8167031205c41a981cf065e08946588d0f00ba06dc86f8ce30d96090c0bb8cf91992176413f8d39044e40da197c1cf017205c41a9816703120edc56d843d02e61b2c1218177067a01f48098c6318de0cbc1d582b8839f02e41a980b9039e018c04086670cd220140c681011ff206ca1a9d013015a2f6c19e8bc0865f404c6318c6f18ca06e406b83ab202209f413f90c118d50ae6365866500c221cc63c8acb0d1105c605c816705720d4c197824502e10d4e15c8067017202043338669031a00ac4d8417185721b2c0568be717a605c42ec8bf6869b00b400b83f685bb199433490e4857302e40b980fd82ce03f4112407380c601ca11cc1010061073e02380810cce19a44cb41738172404c16e40fb80923de205cc0fb0d9602e464f91531596326c2488173039e02b45e18c97029a0cf462f41cf992a2b2c64d8061192e1b2c64882b9015a2f0c80a8c890372035c1d581cf0486430c80841cf992e322464a83ab07760b4c0338fff192a1b2c648866d19160a9413f897e82e702e407d86cb22a62b2c64d81cf082a328205cc0fb0d9602b431986670c7619b405c834d17b634bc67c81731a1e0d5c121865f19920a9413f8a3f0a8234dc1a98d390bb208e21abc34d01f602e40b98d0f0d9633e469780ad17b619b4332814d06ae34e42ec839119920a9413f8986872302b45ed80e500ce40fa1abcd0f0d9633e4033866d05a608dc0fb8cc9054a42b413f89811a6d05ce056817317b50d4e16990ac869b0e441ab80b901f60f1c201814d06a610d41a68439a21e31f221ac33d190d0d4e1698adb215a0d4a201c357076d0f1e1c8835506ae02e407d86cb015a199c3348bd7078e0edc20183a71579100e0568f7d18910f1e0568be70cce19b45fb84351eda188c34f435781f602e41ab839102e60d541628067015a199c321863b0cda19943348be717ee10d42ec8f6d10c2302c30f85c915e10e4605c80fb0d9602b45e9814d22150d5e07d80b902e605c21a9c33d22e905ce122806702e600644d84173848a03ac8194171959602b45f181cf082a2faa065c12b217102e607d86cb202a019c056866d0cca05c405c8bdb1a5e343c67c80cb1a7217640b980e9047201cc0238049008a418c1528cc5187e244211cc6cb19f2343c0568bdb0cda1994121862119920a9413f8a4e82e702e469780fb0d9633e480a8171019634e42ec8cb11a1e0eec33686650c460ebc59840cb9a1e32c406b81b5015a2f6c36581771596089c69680611892103c695804b1ee2090c89a40b982e20eec07d86cb015a19b433480b917ce346465c8d0306a60eac1aa856f0196188456240cb808a1b2c033866d0cca0b4c5658c490c220f1c7b78243054902e60b883bb01f61b2c033866d0cd205cc05c80cb01d208e41aa840300e6090c1528453069a330c66c827f2271097e0a4851a84b707dc114423981d206fc1dd86cb02ee4054033866d19ee342c654849501ae0eac11c804500e6090c3108877226908e665486670cca19a40d786b71825032e07d817107761b2c05c80cb0cce110a065c25b04be0d546928cc10756115205cc0fb02e20eec0b981bf0d9605dc80a80670cda19941698acb04721274308835707220d542018f6f04862b6c1528439087e0f1c05c80cb195a033460340cb81ae032c60b443f8922))))) (q (q (q (ReplayFast.packedGroup 6 0x1bfc3be47d580f201f46588ae088e305cc08983df07f611c444a87d510660e0439888cb11b632e47d584db115612dc5e388b88fab05cc1fd8471112a2b9c1c2812b0fa92b9e1ef88db0f7f1efc2928cac8f7f05cc08986ee8e6314a4377ccb909b911c602a83df02261efc03a83ed08e21bbc419812700620c6446a86ed0e621ae43328bc291ab01dc03d828f04163e72398c8db0ca21bb435c8c6e8ddf01dc03d8211051e1bbc7dc86ff065618ac2dc43fb82e6220c1fd83df11b6194403e807708ce1cc439d86b90d8e1b7c5e088d50cca2b9c231c11300f201dc03d8471033e0a3c3ea821108c530b602a83f488e30e141c087d508c704e441943fb9f4e05ce653846308e205cc2fd83f187e2006c1fd417388e2329c44a8173119614a446d865100ee317465b8c2c98bb329c44a8173119614a463e4471994e22541f38ca7112a05cc46584630a52236c328807700f6351c7218f09053619c2231cca7112a05cc465852911b6194403e807700f60f9c2388d471e62390c784867100fa01dc23a85e11106235424f846318ba2f02238cca7112a05cc465852900fa01dc6508cc100ae0fec238847d1c8d3286653889502e6232c4058529198608446504cc380fa01dc7148cb71dc53306653889502e6232c29488db0ca201dc02b8cc118fa11cc616cc2d0ce131f646d865100fa31f2660cca7112a05cc465852900fa01dc44183f3093e0f347238f3b197b038c0524cb780a211cc1e683f282e7329c44a88db0ca201e403e8cb715c222e433381730ce132e636686a0978f19642648577132e14542238f8882e7329c44a807d00f232dc57088b900ee2f1c44183e308ce1cd439887430d723eac57a88ab0aee16740b9859e978f17ec5e3885990161b2442c869e996f329c44a8cb187ce1d5c3a188db1f5632b64558ca98cb23f12653c4e30c7e3f1446d4ca58aca163a651c4c309c5328619a8832993f0c5c1b74c9b912a0fa4233454d8ada153264cc4c309cd325e1c5835c992b199c3384c918cca19c2646c3170665309604f8c2490b30e041bb883310b2322e18b833099130bec3104c8789821392642cf57051d320e34f8c7f8d92177a63ecd630ce131e626084e298e71ae43764c6f978e19c2618c385070230c2635c6550ce131a6135836e98cb14842ce4c6383be0ee262fc44b0aad317635c873098ab1d042b38c4d8ece1632624c1810ab115262b28548982701e403e84b30986304a621c4b70eae30fe3a184d898770bec1de4c39859a0e6a61ac6c70cd530c63ea812b106530a635c8fd0984b06cc24381c9093a164a610c4c30aad306e172906e982f18c43384c138a9622e2607c1dd0189302e09c8332980f04b42714c038be63f8a5ffc119033d2fde39d8bf38dbe0a3a5f7c2f507792fae17a83ba97cf09ac2f44be39fa20c44844835e97bf09ac1b44bdb893e11925ebc6bd0eb12f4e18b8368979f0c441af4bcb83f209d25e3c5f3178723545e0c07d00f62bc25dec13906692ee617683b6973f0dfc5ccc1cb03392cc62b190f1045e2cae3b389d30b1d2c7625380c495eb01f403d85f111aa2bc62d485de95df08444194ae790162b962fa867095c312dc2a54adf859a0d941cf472580be1c9482c879d20b62b76003823095b701f424a86f08d5f01fc3574acb80a2028a564d1b7210e405a42fc0ed10bd2b0e15a82c11c692afe32a822a957716ac2494ab7808a028a527c1070309282e2fd8484940f154422b49b1817e1dfc2d58610933f043418b8184932f13242bb8556930f05142808164930704040d18184930305a411483190661097613f81ef04b90e462d983908b7716ec2e0864e92cf0f5c1ea864e9293130427049418e1a24b63ab854492270c4c7ee48bf8e060caa047c697011d22f62f985e69177032401a8d3c916f0e8403648818576416a43fc4ad10ef1874338485f8b3207a242ec5f9055110de163843690ab0b1c427c0e700c60312422c6130c2220462d585e6900f17dc338480581fe05123d6c06503991ea602480728f4f1d1c1fb47a58e220d623d0c3cb1f0d1e6e15886048f3316ac2e747978be2179a3cac34b073d1e4e18883588f23143c7c3478f879613f47c3478d87960fca3c5c02f07e91e267c582288f0f1944338478585623e64118477f85aa184a0fac1f50d0d137e26f83f68ef3143c0a247739f1608b23b8c6e90cd50976157908304b91dae16a839c8ed33e3c2dc476381ba01ca3b0cd3d0e9f1d3c34d475f87960fd23adc0e308f202923a8c3cb07ed1d3e34682de8e8f0f441e7864e8e7b1eac33a4739806a01b239bc6db0b191cce07684aa8e5f118436586a0839f006c0e7416d80ee05b21e4c05f0791145e28b85188e5304bc7bb472385664442390c07d11751c7e3348fa48e3701a421b471980ee43a236cc2b70db1024603b809084bb01ec12e417580f205d20bdc07902f5023603b808c87ff01841ff423180be08c20a1c05d0285110603e8440811f01dc047444580fa1112387c94912251c363cb878e8e131e5c3a746ff8f2e1dc237ac7a10e6512fe3ca84be8de31e6489f467d8f3219f2374c7210e3d1b9639087188dc71c8438446df8e421bd2363c7210d8d1b6e3b587688dab1dac3ad46d38ed61d42366c76b0e8d1b2e3b587388d8b1dac36246c98f161dfa35ec78b0e6d1aee3c587728d17) (ReplayFast.packedGroup 6 0x39da355ce031c02381c70481f1078a004435583488f9f01fc0408dff1c150fce1f987cf0fba14ec7e2865710191f7680d8f371a4a030404188ad1cae1f7412b839f071e37f2456d01b1ff234940608081118214fc0b7853b1f8a392c1cf85811cee390412b856d1159390604180811d3e0cec75148c1871e390412b88c11caf3ffc725c0c1010a020c31e86571f312306042808111823d2c2ae4e41a03634940608083073e37f6772833f1d091f3e1f98f3710361f943e78c039e9223ba3e7cd25018201fc040888b01161f3c6fe88c68f9f222c060807f00520054763889f07f20e7c1f4838f1c750fce3e78f4306260fcc6018ec7118e206c03f80811c823dbc3f24e4191163494060807f0102022c6fec16f1bfa0cf41cf8e0e9807390460188e69c83206c12b8ec7118e0ddc03f80810d3e391c7408353070e05bc3f281b1076e04e416b884304220a321f9c7cf11de1f3c1f9881b0ffa17dc6448f9111ce181c46e48a7908604643f243f38f9e206c692888b113e234c06080bb00fe00a400a8083004e0fcc255849f07c6229c7838e41046e0a041428f1104823b82453c49f07c63bc419f8e90914739ec19f8ec88f9f408480a88a31f8e1f3a451c8a7202a406c6928e4b1f8e0204451857b1d41392e7e39012914f021404085610ab640548118fc7114d382e040807f1c16395c19f8ed31c95408e7e388a2914f1594453502181820e7c6a5501b8182009c7e0823ea02b13ac69280c1004e40542bd8fdf0cae08fc1cf88b5071e4066746833f1dd93a860b78e779cee0cfc75048b58ace15b445a501589d6404e8038fdea0171a8436d9009893e1632803c085010218fc2bf84549fff14ec7e24ff98a6232a27f9c21106553fc617d8fea9fdf07941dc4fed871e3d3433b4f6d810a01fc01480150be63db2705cdfd067e382a7eec3e91f5f18bc7d6c6cd09ad3e9e21d8f409f4b0bec3134d4f80fe02046a74f998bce157c2f886129f230c4c1c78e469f1f17fc33b4f7d873e0eda7bcc6070c413dde1f384d69eeb03040f28f71873e0ee27b7c12d0361359e1bc816f1ace19aa7a4c5f71e913db61fb84849c9b1aec3824dff9c9a06440ca8dfe9ed301fc04182f51cbd3cde03f80811e6d3d7608981b09eb714ac63c4f578d6219827a7c66b0d8e067a769c1991ce538d6142827f1c69387e70f82811da53d26042807f0942120a7a1c0c1010a3cee1cf803c9e6f077c0d74f0988761512771c4b709b13b1e04280811c3139367258ddf03263932762c43b0bbd3a5e37187489c33130c2ae4d6f8ac2151a692cd6f1a72349401281451f8e1f941bc83131d2e1b941ad816f118e1eac70c4e9786f219aa70cc0850102386272bc07f01023a5c72b81991c153a06388835e9cbf17e41534e59908a15ba723c3771a29386626484551aeb158433c4d73843a0aa2697c07f0102349e6938d2e9adf0e3c6924d6b9cda065471e4d279a4e397c0ca8e189a5f34bc74c4d678dca42da6b2c0c9216634f26b1c0fb0779358625884829abf009400a86550ca604f26aec5650a8d35667548ebd032638f26aac08501023546264855c9a9f075c0d74d4b83ae0ee26a3c07f0102350e0ec81ae9a7301fc0408d39028e06c269cc07f1a6f02040d74d358e1a1ec261fcc3f0f4534c665c84d69a5f39640cc8e0e9a4f06440c98dec9a4b00940a28fc710d1348602880a4936f0f944db4d1d8c5213d268cc68f1fe1345612b87a4840b0814103864e9a1f193c103836e9a1701ec15786609a13165c2bf4d0780be07b433e4d0581f23312681ceb703263a9a680c2bd038e416a67ec1ed042933e6097833499ef33dc2c2858b1d8d33de79b85891d8933d60708295014933ce1b2818499db03ac0624ceb85860a4c0fc827299d3132c28683d70c9d339e2648c4899c716a42dc4cdf999e0314040836e99b7157c2f9844e99b303b406f8df499a3171411f408d8d2e0232667c083059a0312664cf9f1f42331e2f985e8998b01748184cc383de0a148774cc185e617ec16dc097054d089615782db044a43ba658c01900e532b60838144994f13f42034ca186ca197a64dc38704aa0da2185c0e101490c0e18580bf060531f604f81b2986330c41de4c6fa1aa1ed436d85270b1d0eb61d68af493a70e1c4e94c5d8a72198a573c1e515cd30c621b85a4965723542918567178e0e1c3a08b2a98270cf47404bc7896a148c26c4bc38a76198a46ac4b511a92bd62918aef8ace435446dc58f11b31b6c3da48d58a46435426c87430f61232e29d859e917304ac19848ab8c822256099833091071904198485989921562405c1010309118e1c390d482e705cc23188b911b6202c29d88ca9017148446d807900fa15942a48757045e1d0c38487670b1a14e429a8895115612dc7d5840b09e91f56166839c88c7118c46c47bf89861382231c7bf0cce118a3dfc66711b6194446c86710bf2216457a446391b6194403e80770ce217e457a85f710161e0c3c088830d8e1b7c3658463193511c62f8867087f70f4c7c4417387f6236c23881731016236c32887d51172199c46a41738f7e30c40b94ae78b4a0ef421b83b891ab19c42fc88d88f7f0fec46d88d5112a0f9c3df48d580ee01ec270864d18261d641a988d515de0a3a238c89509c218fc7e243fb87f611c440585fb11b619447f986709067)) (q (ReplayFast.packedGroup 6 0x7a462d8c4118b2314c6258c47187a126c02f81c701b60eac808505599e60eda52cca59124242b45524cf784ca0312448c82f0fa23d3c4484937852a021c67b9055126d42c61c790b721c619da49bc255086624dc857492f86ea0e0c4974937810a33cc0b38255076e399c313866b126e2f8c3638b99157133ce1668cf3003e0312857c91d14aa2a1c856c5a906f2320a82ac255010a10cc0c1826700621f3644b87cd104a38d61c1902a99ef0a54043816704aa10cc71a8cf7003e060c66783b71cce415249bcbe3126d428e1ba8be299ef04f467b50559e9e2f8c49a902b8b52320a733c37507060dec4954cf78cce19c47338cf703093d3e1c181191e9d33de0428cf69ce30b3c3084e6799e60eda67bc65104ce00c40f4902b19ee41546b44e358cce39c267bc5211c6a16142c58cf709aa399a71ace351e6a161c7614e71852a39c48514c97992e296a855c523152d428e33886230ca22ad284bc37f06e6245a82accbf0b1235c2738c295059e42aa732ca5b06f2249271ac4d51ce2161c7324abf8cde2afa70fce351c3d40de06d82de9a03017c680501b8c960daa7b7c07f20a93d0e2fa9036812300fc0484f3b80be406a6cfc41d1b3d395e20e8f6e99fb070472b48cb83b2232a676c03919f933461638cec8a9b12f42a6472381ae1c8a390c4910e412fce1698cd091c30e3433c471981921c62443c6690cca030c0118667202e3cea411c37511c11d8e02287628bd70b2c2f548138cd23d0a407c887212d200640785f11046200403b807d00f617d45f98812a14346dc22884c3079a139a84fd1b708a200bc1ec8c4904f1426e1fa84e0a13306042ad5097814a425600d8450a1230604614c5590c9a0dba470c07900f62f3a443c0bf04ea00bc228480f9046200403e807700f623846148887101d420e16780c49853208c4708c29178123861c0880f100201f403b9082901f23842fc880ea11f0e1c33c508d8a6e1672845c1e50b3d421e1c0908584220a3a5f9c381110f0844147907f0de522160ef85a090770604827480180ee01ec41d88010bee17cc4708813178208441c08bf30f05200641d807700f6221c40085f104220e04442828f18e62f0241dc5f90bf6221a411c07d00ee20ec2f885f71072208c841cbc10f0241fe365907787ca119a838c1f7047541be32585ce99b7336c2f4506d862e0daa3f8c2410fe141ae4028164a0cf038c053422784fe089a830c3e919c541761c18385140535ae6b58ea89f37210c3f2888b02320fa46274e139f361074709505b8232235282bcb7507d22d42046c035011915460878550a0ab018c06e81cc956f037455b505392120fa4485505183f208a2827c4c30ab141362d78030a0930dbc1cf467f83fe19fa046c0c9011a34f2823c0d11a79410e2a9857c91e717cc2d88449092523c6478821111e50c2618085f90611410601b80d31a7940fe2e4865b028940ee0fb823ea06f09ac152503580a20282819c01b1f0d40c61bd902f861e3d7a816c6370c62147a7ecc4b709ad164e7ec8592a05701a403286370ca618c428f853ca05307142798142a04710a42178f2ca04310a469d501b80f607c434050159b3e37242108dd2a02701a4033865b0b9d367e20a8d9ea00f007c00985370279024614480909fa7095c7a34f85871a19da7bac419084a37227b7c42908623cba7abc1f107913d2e15b90709dcb17e43384ed3836e074a74ec0230026194c1fb4e1d81fa10d2709c42f08623ce26cfc40f1b951746324863d0a3517362e8863d0b99362e6c58e9d032a38726c5c1990322384a6c4c62d09e935f62fd809f090d20c601188309a0b06f4682486f90de362c6bb81931b1121be4378d7d032a367a437c199032235ea418c5f70be211423e9c7d31fbe20c44374ec987ee364a449c1c91fb521be0348063082a10bc6eb48318cb215fa3e9c6631f8214d42bf80c300ce01943e9839d20320e3443747d38a6a14e42908fdf0c82195c76488a91192224c2c6876707721d040eb8155178e1f4c198811910613b261c388c91d4719e439b87b49d433f4c26b4abf957e0aa274fc2b107913a4615f82309d0b16ac2af4e81817e185273dc1b9075240a20bac0f7032a05d22a8c5511fe939de7f382369caf15040bd4e5381be06940504e5189960f6c3274e4f817a02ec1e68055006139067ab86049c1719547a94e0983ce128c2d04e07835e06cc0808ff48d5f1abc5644e0387b61142700c4a3181e16826ffc69f0d9217726fec6c90eb12306032806303ca057245ac6690ce122b626283f490c713242ab83fb0a3d134e31484d30b7121361c2884c90af06bc0d6804d0149214e3658774909b022c425c69f0d7a11a240fc5650a8920462fd809f054d1ffe29b8ca28fef021404188108fbb04547b487f68f9f00d40b647c9822a3da443143f380fe020c176821d054504561f9811510d11ef61c2868e8d571664255411782a60ef208ac3f31eea406c08a8fdf1a4a030432c90071f0a21341cf88b5067a406208ac3f3022a3f1432b885a822b0fcc08a8fc7109904566a7853907e63dd43e484eb20361ffc69280c10052212c7c3811502aa3dc208ac07f01061f3c08a8e4f1bbe394419d82811caa0ecc729411589d6215c3de83a1010a01fc03a80830102045c08c8115103e0cc432686ab032a1574429857b0ac6) (q (ReplayFast.packedGroup 6 0xdaa64bc6cd09b531fe7df84da988714a46218ad298b70f9c08c84b718b332e426d4c4b9ec22b4a575c30d06d52576815838312b925a62d4902b0bbe0e0c3c08aeb12d1310625b902e984b072c2c84c178ca222d2602c6570b912f8e1a389b295d71b54569c4b7103d2ae626b84f508161632534c031063e2976266864e94b312dc5708a559f7e135a4e3c05707ed255e4ab8baa93171b543da88e0812f010404b49578aca2e824a1cf4d11c124de2b690189243405c417c02d030d20a62508ac88fbf11bc31347a58b5231fc3ac409784ca021480b8023079a025c8c18486812f021404b80c48083098c0204765859a380466742638eca0214223809f105e1e9413186670f0e1f7c12a8433126e42e456347df82ce09544904765810a111c04f882f0eca1e960d881af0ab213443ef82ab03f2014c3d247df8fbe03ac8dd476584c61d94417816704aa20a412a8433205629741b98a6e926741ac0b1482994da296c1b98711192d098e41787df013e111c04288df04c6076c414492195ee0dd460b42638fbe027c63e8263035d237e3ef82cd11bd1f7e01080c304f5098e0bf88df04c60b0c3ef87a491bf09ec06281f905e60aaa3b8c77107611f7e02982aa8ecb027c2238255010a10cc41787df02fe1d9446f827b0f4a0b3416182ab043e0edc4e38921126624de1ba902a926742e455c492194aa298c1b988628ecb0214223882f013e199c12a843302ce05fc46f827b0f4a0b3416182ab00a6087c02b8d7d09420edc33886510eca24cc49047658ca21d943288a71215a296a499d02b06ea0dec4ce476595ee2eac1ba8bcf0eca14a46124921a05629c41b9898a91bf00840fc8c1b055520be0c087df9eaa15623ecc3e71f55010602085548f4b09ec06180308d8724d418887a48aab156431b8c94866f018c0ad40418082033e19b80cf1cce3034333843304aa059c2aa8085197633cc73886c30ce11f364bd811916f51b0e32886c306ea0e0c49c46c3a056415436181190e6f2f8c56a46c398b2312c3398c5a819f111c12a808508661cdc36187cd04ce060c06747cd8f8620ba361c7370cce19c41338183066e111c04284a10b3a168436180bd012e1f4401846c3839214840b38255010a10cc67b806300d21f0c80387cd0fb21b0c08c8c5108222eea39bc33704aa02142198e0919ee1cdc41783830fbd2246187870d0ef920be81588de8e6f128419cc1e50b410cde0b3825508660ce419b85550e6e425c5374555997612840c2802b003e09ec8dd82cf0c450cde0428339197633cc2aa866704aa10cc3388337105346ec1db43398aaa111c3338255010a10cc0c1836504ce19c419b80cf99ee00c425180970b42121c07580ce866f18c40328069106e209428f85a91052177c25a877d0e1a0ce419b8c708fa3129417b87cf890e033e02b82aa819340ac1c1837b128501664908aa514d216a41bf8c8280830324020816704aa10cc52c805920562f8c575405986ea0e0c49940418192199c12a84330ce2010454189571c6a2db2020c65104ce0d940c180c9126e111c12a80850866116413e80cf08d6010467b8031018e03bc07484a5055639c41058053180a1f3c55a404182ce004c02c806300ce01a441787d11122303408c8040819f194413383650306032449b8447010a116413e8487217e33dc0188e4f00ae012c15582f705de2ad4344865115a62fe4620805f019d42fe0b3801300b2018c033882f0fa222446068119019d1d968448764a17b0dd41c18934a1730dec815494787060dec4a350b387ce338a82acbe31269305e5f18af68d87046426e86c303351f6681587d895872b0c1c1837b12792b0e48e837f14c5218e8158a86904324941bf8a6c8f97072c0cd47c38f9620841bf87c28f970e0c1bd87ca819324dc33380850192399c5618c17197633cc2588e67181a293c33390110f0e07a425888630a7a4154178807302b9218e33386710c6a3a7443190550c36172a82ac2ab03f2415413d50ad87160f9c6945055859e1882808c2f5076d3a760ff82cb04f5399e00b8184997702fc13d8c1580560612606c10102792ff60e58b34958724dc243844707ed1cde34f8fd10d9242245788c9714d9032649b8555088e199c12a8085086609f40c1836504ce19c432880c919ee00c4063873701de03b423580e9094a0aac738820b00a6087c55a8c050f9e2b0c5fe819911ed2ff6659842917892b0e60c8bb7185e30cc60a8ac3038e016c5fe47cf82321f3c2d485df0efa1bfc1f385b8980b31646258bbb18b6311c0e3805b05822ff624d907a8e6f1944243805500ae012c15580eb05ee0bbc55a816d0e6e2ff447b8199197610bc5e24bfd8ca22b4e08c897a8f9f19444bc473798b2314c2c48c3c82db309c617858918090326318865108661164009806500d204f428f87cf093a11ac39b889b00d2019c03180590ca22b4c02081190fc1010662c8c4b189e31046288bbb038e010415e8497019205b2569c06700ca30645fe834518191cde41290ab106e20a42d485df0ace1cdc3c047cf9d3a121a067cc5918a6312c6208bbb091a033c0e382bd0f9d24de2238087052a11cc237809d012e24dc04281670cce0954219827d0ce2224467b8a591cce24bc5f18ad29ccf059c448825520aa399c808811917c624ca808ccf3018a0ab416782cb1016) (ReplayFast.packedGroup 6 0x40ac1c1895e8f730c9417a87b90a633f0429847b9864a1abc17a825503f6098c21987b912f207ec131832505ea1abc21982550f722d4c1f4838302321c0c18786a106561b2c3e247b9a0562bc41c1877d0f021bfc36587c712a91abe19282f504aa10cc3dc8a8715e21b243d986af0bfe18823dcc1fb0f7620dc3dc47bb85ea09542198af10efa1e0437f86cb0f761f1e1f490610f8b119c105808705551eee53e8fc114f11ee617a862717de0edc0768cce8d5f19dc342c387076d14c63428620864b09540fd82db04c610cc19284c90d5e2b0c8158b390d421b2c5bc853116da0f943dc46af8d5e09540fd826308661eec410837b070624ec57883e90efa1e0437f86cb20c2119c105808705560bc447a47bb864a1324357825503f60b6c13184330f8e1eec3e247c78a42145431888b4864b0954131866908660c94561902b14b50c96357825503f6098c21987c710420dec1c1893f127616a457884b50efa1c3437f832520c11f1e33487870f8d1f3e17886268f8f1abc12a81fb04c610cc815897916a62e3c08c83e9096a31623e2d02b12f204645a987c387d21bba3e0c4b5187d1abe33487870d5d1eee32c85350a291ee624f84608d870fa47d446af8866098c12a82948aab072c19bc5671fb50b6e1e98450852b25a48158ab284c706042ac8637116907ee0209091002505b618784bd1ebd004e020801306de027631c88b48027004c49040598aca41e2009c085008230a40b68059013a004c6068f7b00ca0cda04ec085008230a40c184470139016625088b50c720da402c80c30739016660d826300b1027660d8059013a0a9415381fb08de0da4131c2d50c45027660d8031013a0a9a0b6c2f50fbe0a9a067c5a91bfd016660d82db01890106067805900822b1402080cf11220162020c0cf00b2027c020807900ee05b47df901d11be30e47fa8e0f1c2e19cc70a416d819e1b0c02c40cf84c6016602c804104aa10cc067816d20560e0c1ba87c682db1f1481583791039033e03c807710721f6c7a7889881930bd43134059810a099402c80c9234a24bc02c80c9234a099435785a08193033c2aa40598cd2010403c8077019211bc02c8c010ce1016602c8920819301640b68255086603220b6c059202e0f3424382950c4d032660b895c80b315541b28183088e099c020807704aa0214219805908de22d46178c1901921f040188cf70fa239c43398c3281930d9412a808508661ee467b80ed01de0eea02cc5550306111c13386690082095404284330f761f040188cf7013a121c02b82ab01d619c403b816d119a032402c47c18f821f0c81547bb8aaa060c22382670082095404284330f7200c467b809d05e61f3a3dcc7c10f7638d43dc505588d6138426284c3202d33ce32d85d2979f194c45a4baf84160caa544c56d0a89251e2b690788473021427084e3079a08e2410c9471041065e00d9016808301040cb8a89179e2b1604f901d1fea06bc0eb8cf3175e0954219902b06f60dd4562501d805a405a5d7cfbf1d3a3e7c5d74c4d845e31325d7cbb50f0e3ec431d85d3175d3d561bd8375157939961bd8375158d33ce7df8e9d1f3e2ad43c38fb10c76174c5564bcf80822a247aa48df813e021417a88df03ae0eea544c1970082025c448492782ce06ba448c8910cd21e1c5bd4917896a1c32448c91704ca0954219892711222bc2493c6690f0e2e8a48bc9270cd22f3c48b8a5b8f0e2de248bc2650cd2027c21989171512296c3c38b3306f63f443a98ae102ce350a52dc4b7013e3e7c2198bab164e0dec3d18fd10e861d4c570854502ce15b40d88b850226196426c852119e6145248bc4b70cd210cc3c388e3122e296c5d54c5b899600c25e7c78717412ac626e84d70652134a544c4b714b715945698757045e1d0c3b385290b1e13640e4811318f924be25180c4924f0994334825508661b0c558878715422bc45448891896e027c04284330efa1e043a186d515c2059c0d8811309b60f7c6be90170046224248bc0851c120312448d01d035d1b0e13286c28f4b128430f47378f4a2aa2361c085202e008c1e691831af91a760ea81ae869f1b543da8674832f010412a8433124e1b0c39b8197125e0e0c1ba89310b5212dc448419794b61cdc12a8433215e12dc2d485df0f021b2436a8ae1032e245c1a7869c832f10cc52d82550e6e16a42ef87810daa2b843be8743096e065c5714a5b94ae27761bc891e8e6f42f473246c38d860954219902a8d87249c52d825513ba1cdc49a838f0d851cde12a84330e6d14c62988ad58cb2145239bc73718b62b52571c3e709b51cde0b78bcf0e2e1b54570873693bb01044938a5b04aa2b8c7e890890f260e1c1c589dd17722c7a7aacfbf0c420b0c7aa50078d9a1dd27dfc2cf1ea9296e493804104aa10cc8578fd10ea640ac52d8a9d124a05bc5704f5584f600bc80b4e67820e061a700c0ed096133ce2659016924f305c04b80411f3e10cc4934cbb87060dec4a5496992520dfc538492784aa19a43388631124e25a45da4a958a6614524b4c25512d1224644885de92df0c3c38649699c6a25ea493cab320562a247aa8a9f124e12dc2d485df0efa1e043a186d515c215140cb856d09b22a54290851492bb32ec5da895d12d240ac1c1896e9897312c5d04cbb95662a245548a9f0f4b1e945694cb982ce)))) (q (q (ReplayFast.packedGroup 6 0x1a8430186bb0d9a202483084db041e330c25c84bb0dd51df62fb85f914451abe0fd85f90bee1ae421987e110060fa460c828b15e20a1c14186ae85170fa43be87810dfe1b2c830828b08cd200e21988030bee3f0453e4803904a200c49148258bee29e2401c38518311f860fd85f90fc23f0450147e18bf227f2374c5670ce91ae684f909084c7084446f41fb982e1ba40fd826312bd07ee374883303f619a443187870942021421986b9104a0e0c40182110fc2225c70b8b0c900712844018e171425209625088251c2e298a35cc37f15162de451782110d71218e334878710c5164e24e859290c707ec3748c7310c60e0c5bc80850866226c4b98b0e9f870bec1db4863886607ec41986e918e602144fa8825150e298c1c288b510c618e4067825506d217fc1ca8fb71f860312639ca8b16f20dfc6398a2f0d3e1aec1088c85884a338a639cb7906fe28bc34f86bb16e208440e58ce30842164a55cd0ff0c4d1b4e36d86d30d9a2ae261fc56720f12ae625a856715711ece19e84f68dd31ba441981fb0cd21ecc1318c3f190a0e041088c730fc3128421986b98b521ae446f47b38dd207ec33487b30fc2098c639c78712f11f861318c3f190a0e0460b808508661f844a58973819e17fc71a47b38dd207ec33483a10f6625cc0c08ce70f0e15645c78a5115662eac3268567070231ca4b9c925122225e4410821107ce25ca3d9c6e903f619a4219901d0302339c84887870ab209543268af106d61b241c387b321722aa486a8a96a03b407483f821106f6425e34f86bb216541fe48a8fc1121d40764948fc1124531ce1b5838720f1237e2d48ce307be121c30f8627010e17fc16b85dd18e60a4235cc76d0d72237c2ee469d812a1a72374c83303f61ba480e811907062b0c334878714a1385e45a8e091c2d414e04381a09c2f18e47db80c50c460e5470b501d83f620cc37483830866033c3d185ff0dfe1d0c7df8119182e3dea7e5c4a10b413efe10890b29ef70f9c26e85290c3e12845234e7182ce0e1c1b84e4d9f6e0ef2632c4a118c91ba633486e9107f1e1c55946e988661ba441f4e17859e0da241fc669010a10cc46680cf0f4617fc3a18e151c2e1e1c41f8e359f6e188270bca7107ce114c7d5853514c9385660b8aae99ef12842ce46e986fe40ac06785ff0f4a0dfc33586e90f461bfc2ff8e151f823f2c67b4e1586fe27f455181cb071a0f9c1d8827f19c5383e17e82e9018933de1bf8aa9039614a42c949f185ae1882429c46710a616e246fc5ff0c3d20ce419909103f6237c67b891d121610cc4ad838112b20b6c06785ff13e2257a67bc1fb11be33dc5158b3901162a1c21983811c0741fc3504cf791be07ec67b4dff809e02a267bc43319ee0e0c2198dff0d421b2c33586df0422033c2ff8e030116254e2328291093a254a701c2db166e27c459e4dff85b610cc5178a29019e195c2ff8e030b9133de4fa8a73070a022c06786a10bfe1b2c7e5846492a70b5c31248df906642440fd88df187e33dc4a98911070208441f4897912e71a843d186cd0dfe16e431484d712e614842294cf783f620cc84888df187e321464bc3810f461bfc56185a90422134c8174c858cd21e1c48a4c598bfe322261fcc17125130ce3208fde98330fa435087a320561b2c37f8467050a418246fc1fb11be306456ac11907060b6c2198ac595aa1f7c5624ad5944a29441f486a10d9a137426d8521096612d456a8a34983310cc40e493f870a1f7a46fc8df03f624fa606cff11311296e08c838308ce1cd439d87430d8e136c5ff84b302ce156249fc11907062b0c1c18433127e0b6c2198a27019e17fc51189f19c06301249fc3e90d42033c36585ff1f96118246fc1fb0cd2233421986a10d961e1c53e8a0307d22266045846690730e141bf89f0906707ec33488331072226452d82550866098c4858381205522663348787151520e641981fb04aa22641c1893f1071226621981fb04aa20cc4314839945620e459c486393ea0e14431483383f6095421988331132098c46f88f192f22494488895307020fa4350869f0d9a1aec55885210cc5237e13188df15e240ac3be878107021bfc365890920a6418423088f1093a3e9248dc6ff20c1237e48d890307d22bc43be87810dfe1b2c8308467051640aa44cc1fb04aa19a446f893f070619a43c38898958b2894561c21112bb0c3c45f493f84aa10cc71a4921861e0caa46fc433103a10cc81588cd8f0e4172448c21120c120764ff8385103920ce0fd880f04aa10cc60b8833119a2ccc4488a70919b23341bd902b12f22d4c0c081b107d2156408986a10966325a466c8cd1565224681583811422224448348cda0560df44f9890311230fa4578818103621df42ac81130e8612cc26d483383f6305c12a843311222c0c5998a71143e16a41f48af1042220cc2dc489183f6305c82e825508660d1c448489994a220e45a94891a056207241cc211106f022c642481d93fe29ec3efc3e90fb7022c35086cb08cd1f1e5458347161d1f16726832a8f771dd43bb86e30d9a0c963dd832a83f707ec13183250f8a1f1c45a86390fa30e741b447c7817e0b9422882a70036028a3e2c2f5054a0a9c02790e701451eee31684da8f73038c05146afa0c2214c233453184a62adc1554325864a0bd429887b90d5e2de412a82630866) (q (ReplayFast.packedGroup 6 0xcac14780871eb92b0e29a845294f7044c53cc1c9035924965618a50907705541dc48218c7e3f9211cc7090ead067e0098a78804704b42744013802608e400984c30ab2059c41d80230ca610cc41088b50bf22b9c4928a7b13fe0e140cf4ae78ca622d42fc883b15ce0e0c1c0891095cf130c2ac8653116a17e40b3883b08662d4c4bc819f14a12b562fc88b48047004c011877d236d2b161c0829584220a52011c013004608e641085390471008e0118a79904246da539c3811229296e2b288e094830dec1c08a1e94530e747dd49f5868e2ca24b9c04d01c202824adc56d0aca2e224acc3471645254e1be88f092a30dbc1b582cd04e9253e2978514929b04b4273494382ce24661c3836c9043004c3bec6530e5f17dc45a46b98856109420c8f2c88cb192c1b440238026194c21984c3107615640b388b50bf217dc011892914fa280c82e819e8047004c2618653116a17e441d8023122a0e0410885a908c9008e00980230d72194c45a85f90bee289c1c1843307ca3034523849f0e5d1ae60098383042216a426184658f460c3c13142958f46098e7dc86ff065620842dc4239898624620cdc53715cd008e009883b0efa130c2ac819b004620ec261823908ca0d1c5948a1f04221e8c35086ff0db6338c1ef8425084213842c685670a5e2c62011c01310761df42618559033611940118955122a08443d186ff07ca338a011c013098620ec2ac85a90efa066c219802316060a5450f40238026130c41d8559004616a43be819b0866098c5238b4f052b084404583e510a5098e261855902ce098a0cdc1670866280c35c8943047224a45388aa90f461a8414a81cb0dfe1b140cd819d02260a1427383df19c5250e4948a7102ce008c53e8aa91247022c35086c51731247632d864e923313846518897879a30b20cfc6a101161b14365819e84731284846402388a200bc011801b0a6e08e20cfc467033e20861ef811309cd1df62fc8bcf0025098e1bd86a10d8a1e8c37f87cb0226139c1ef832919c5010602b805309cd004e3be85f70cd21e1c020801316f102262fb87868027004c3be85f7182d004e009877d011217dc8d2808504c6225c8c18820912f0e54167809d06d120862fb862705fe0312401c6410b9d098e04485f71005004e0208b0f01122464410889706f646dc2fb804108661a7c00986bb04c628ba009c5f700252466020889701122c3c1bd8b6b16e2240e2b288f192863f42466c2f10555225e0208a8a90c70c3c7ee483f9f5a1dd241cc4b7096a2e0a35cc83912060df448c446586f60e0c1c089068083022402085f7236d010660b846500821ae40448821106625e235cc04101121ae42198ab3175629441c08c4a8d7302248d28085236e306c35c476587d234c204bc5291eed010660b8089012e208402091b70b42469404290171592006c06f88b51ca6028431c836f0eca0daa419c1d90b4120761e689c68083025c04491b70942004e02080131afa027c1e689c705511abe25b8d30812f02247cf8433012e1abc2d4881d096e20a43f08381205d20a62d488258daa0c3c317481d947e0e0406785ff1f622e7445a86310b911abe2198aa115521cdc2d484b715a6159412a87570daa1ed433c83870d5e1c32404c37d0d411ae600980411021025e2328089236e1ae44b888d1012e204417889e68d73022421980130082027c40882a905e2082c4ef8ad30eae1bfc85946af861a0da2232c80908ca0224357818f103a04641c18ad50d722b0c2198824903b063c2198a9d13fe20741c286b91fa22a943a98ad2904312848db46af831e11944108089101219a441f87870d5d209651e8c4314851abe08c843314a22e8435784b70f46312c5a987431756319426c48098112063c00991b6900746940428e3488cb063c3be801308ca0e0c08c80890cd210cc40184a10f0e033c3d185ff0dfe1d0c1318f7a90070e0c08c8433019e1e8c2ff8743100608441f3860290073e7c2198f7b202e0f6c6028a41188628ea3f0ca3f15a6291a3efc0df01411df604491b68d73405c00d88291c120282232c18f01123e7c33491b70026233421980cf0bfe22d470a81fb8c6218d42e44089811207ec2fb85f908661ae43be87df1672256c515808b04220e0434f86a106a61af4362828f0522119412a82d7093a30a40b3819d039216845b68b99077a2c323efc1fb0bf217dc35c80890fbe257c7ef865712b11f7e3be838303f6022421987e104221f7c2fb8b3d1fbe195c59b47e18bf228bc7e08a288fbf022c34f80cf06a61af42ff89528efb07ec2fc85f70d7202244fa8a73123a0e1404585f714e610cc70146eb84aa2bc2044c1fb0bee0b6c2fc84330d72022447885f70bf2207408c838315891abe1c187de811310cc35780890702306404486af03f617e42fb86b90dd617dc1c0895112aa114c29a85210a7625344a786d30d411bae357808903f617dc219821102320e0481586a10f46095436286cd1f7230a419581670c5a0c340cd84d906d2072429083870cc6167c83c8587169d180e08c87bb19c5022635781fb0bf217dc35c80890c0607ec2fc8fc11229180e30186af086604641c183e90d3e1a8435e86cd08c210ac26e460383f617e42fb86b90d5e02247e08a26811320042fc877d121e0fa42fc834b086604641c18a5b01120fa4067869f2056) (ReplayFast.packedGroup 6 0xc3c3d18f5f0b1a12d45b14875954e0e04522475595320e0451c469d897a15b43aa8678874b10ec544409b813606ca0b8cfc702e10a3e0c08447225905c60c091230d3a44aa009cfc70025008e34787af0cf23d7c1c38aea80270a3c01183a5002605c22c6c30f12de12cc13141719f6205c4347874d0f5e1634439c56521ca19e22c6cb7f16ce159c86a8523096a1eca0b8c6690b5216340448873131a24640b88fc1168521ce34f86bb10e628c45ab8891167d21ce2b38875137227041f48523211916363d185a90b1a24640b88c4116bd16362d48b810b1a2da23b7c4331aea42622c6c30f122d0e9614780231faa004c75d90e520f10c9e2b09078851f3f1c01188731faa1dbc2b2828f03ae0ee41c386790f5e1d0411783a50702289452486571fca3f14515852107d23f62147c28f064e1632147c1d707720e1c2b286790f5e08bc3bd858d051e30ec46d89f71f4e27ca46dc283131e10ec578487598760bec0e483b70cc60e1c29088db0cf10e9654990f102ce3f341d2476f8cd202247ea828f9f820a3a2c6c1d707720e1c2b286790f5e1ed43b786db19c6198c29084210b1921ce0098fd50d860e047e08a3a8d873f0454d454b8a461b0a2a1ca9d070228f2009c0230ca219a40c09123220a22d4326836f06d6254401085430bfa427c00981768a8706047d98cce874b2a4c5438af514f62352147caad0702292a011ca011faa008c7e3828f0a861594478856506f60df47298a6508763d044fe86d5045e114c3da87670a4243541d2858e8a870a3c7bd890285831ebc52d41719fa21d4c34787af21aa43c40b88542851f15942a5828f142a286c21d8f41143208bc22987670a424022147c565031e285c4c6868f0cd63f445368875162a21cc3b387af0dbe1d4c10890d50cea3d044a182c1092a0954146828f019a116c73d8f7e942f0e047298a650b5210ec25e8f410eae1d6436a870d0d921ed418685df193643522a5c5651602284457e8a610b5212f41c090790a963d7c0b8c38702ce2baa011cfc71faa28046878a17004605c453789f8804729d41be868f0d3e1ebc35d88e10ace3aec5bf821120c2338c5ab83df004529d61a38a74942f299c57f8b1f142e0e04108869f0d761af48308e189c6b10ec60c4b178226082c1994a1d80a6096a4a1d0f112864352500cfc71402059c33480891a1e3f5450e8f61162e44dc36a86a106f638d289bd0f11aba151c5af84b322612c5e7ea8347153d29be1bd88f0943b29bc58b8a1d16422ce61c08b389ec315942b38b8096733d848784a019a1e2804334808916720e1c1b5836d061a09541c68a1d070244d259ccd0f167105c62b28170967328043348089068e2ce2500cfd50cd20224500838d14dd28067ea8ebb0cd202245378a0106fa41e289ac21115cd44c6096853909c52ce659c8a1d070241e259cc5651671343e0c08d0f225619646aa84c90aba0b6c228801b145242fc05f80a50a6a06bc897c1470a3544ae0c091230c9a0dbc2bf909e9a1f0604328912b0cb2355467384c90ac215743e984471a1e44b68938cc29a1f19a46878950a2570604891869d8c9a254434e836b22530dbc0108ccea13f060484f855aa24f04a404d81b0a24b060487651238afe3122890c475035d447e29483e71fb1446e1f386ae847308e427b51199bfa177287ad0f52185386624f83e508c2338c21982111426285c0c08e18a22f10ec2304a5987ce3dec357491b87ce0e04357474592361e8a375c43b07d23f6452c874502ce1b24375836e9eef2a3453a8f77222b0fa484650f987d21aba7bdc37b1ef53cc61f490610eea1aec366869f09ae12d487c4e4387c63ccc798845b1c85444e1a389aca2230b4c73b510f83024412885c8d5146d442618b88b89fb70df47ed9107875241e2882c31722031c7c22150ff9ec2430a87ec7530a8d3eae2948c5598aa3eaa87ccb1106fa28c287ac7570e863f62879d0bf21df01440d850ed86de1f541b550e9850a119a873c37d14e143961c38d4a8cf71a3c3d7867aa1bf044c0d64315822642fa0fac31503ea046a86dc347163143460fc8c4aa19b075c61d50c996f2263459e50c3896e151a85fc1ad0362037c05250bd896e3d4285cc04b0499357625b8d5ca15f2904538837d140542b65548529151542461a389b4802715fc0094d6180fe021405d8d60a11b12d46984fdd8102007470a4fcf9fba14a47e7426d99860da2104c021041209b40624fdd9fba2dc283fcf870b994076040802712a13f762928b889f9f149c5b04fb1825a208629c882109c53eb62b28a9c9a4304b47e78d2103613136878856318993dee4f9837d14c13dde4fc837d14cd29964fb837d14c93d762e785c9046a1842793c13906613aee2b385651519394e4ff837d14d9263621d891892fb26341be897c9c6b28041be8a6e9c2f25440d681b10032076c0524e1586d60db40418cc29c130204041836c9c0728fc8788a368b0b1614793858b1d7d16162c385851d7535f675e8f250b123ca2661c31d063e00c2639c08100fe06c22a5cfd10ea643c42a58afd08762c52632d0170909312e161827498873f443a98f5097330f342284b6d9f1a2e0a59cc56716212cde7c385ce92333f443a9869f0d9215942a4881f02ce18a42ef907904aa2462544c4bd1511008e29c802295cf1e8c34f8fb906a6))) (q (ReplayFast.packedGroup 6 0x2a7a439c669011221ca341d01d002606044a88fb50d0521ce8928b6890530df43e2c7ab1f0919d657d8b0d10523d4227bcb7916662d4c1be876488cf2e0c88a8b4c86833ddc54042958d3e1aec6988ce316f108e625b84bd16c1008e6fe8f508027004c14a8bab00260a5411c8317155219340118a47061a0d0214ac2390c9a008c14a8521180d0a563e28023052a08e4186864d002629441c086751742159483c8ac50f460cf4314870909ee119a33ac295002629441c08211004608e432681810aba19d4089895c8f8b008c14a8239062e27fc3e28fad1fb629b47c68317153a2a4c09681d7035a059c1b18b308f8b08e4011864d1f1a448a342d07905f61a1239bc21107021f1467143418b522b1214ac0231f1a008c2d48239061a1934009829522461cdc51b8a3f097a1c343ab83411c051cde0098239061a0c5c2d48023052a19348918ac5152e2a8425e870d0eae43c41a0c167025a436214ac01306821bd400983411482008c2d48239061a193414a467589ce06c423990a0868308e418b864d00260d048918aa08473008c7c687370472250c0118873170a290c1c08675172620962b688249287008c7c687370472004c5238381004621cc33a8b97171212f42d4902e9207196c32788db8b5a4132439c239002627d439b4825897a1a844a386d5102f0e1c65c8546901f16bc11985ce8ceb081c33a47e187da139a39bc23900261cdc554477b80ae0fd43b7c02f04511cde79380228d5b18b42a3458d93a6163a11cc0231f1a1ab4011801311721dbc0b3873704722e3c2c68a368e6f2a5c34e90f1070e1d641b486c904aa1cda3b7c56506d60dbc1c382550cf21ebc3d8877b0d1e1cdc1c08a51146e16a425e896e8e6f2acc2d485df08761cdc55a42398a7e12f411c47378efa29f237ac347143d0d06011865300262acc5018a971372158c25e8f6506811ab601180130d5a1bd410384eb16d9081e80e81810e3e25441b7867f040d1bd60118013117219d451f8ba11542163610883810b5216343d146ad9172004c8768181051519d6261912288cf3e345c7434396460df451f42098432088401841f5873a0b5416885cc8047004c0118a4722122aa410883811756425c4814023a212004c481802303ea280c52885a90412193431c86410c960d0c51f84b712de1d5c3f0843b14a61cbc51343438026206c0c08c490aba15842198a4d06863eec1b682cf0cfe174c529872f05b50d0e40d8817070e0e5433c80c50f5e3ecc0ed86f5144e06bc1f4808708cd08260098209147e12dc2b2834302ce20946ae434386d60e1c18782639a6a19e2104c013103606041b5836f0e3e25441c3867f04c6081e0c0836f040e00bc264855d04123ecc2284263a21628dc0898a7915e907d60118903221207d431c830d0c9a004c13183810d1e1ebc1a18c9710e62e821a1c211070219ac371832b0226060486c426380262acc2d48263154212dc2b2870d0eae151421d8341956a1cbc53e426380262acc2d481810aba10cc1a08a7d07d2098c60c43418e5e2ad20fac02312064424009876f03ea2acc5d083810aca1a3c7e887af0ea635740b3908f06d507d664b85a90026063c55084b70aca203c0b38d5d03ea1ab43ab86d5070e1c343da836906820d0c33a82550cfe2abc55a85ff0e6e10ec53e872f0c6a319c678850f19e5203e2b2836b070e19e43d78741223d1dbe0c0836b070e1dbc559821112851dbe0c0836f04aa0dac1c3880f07021a3c81587af0edd203e0c0836f0cfe0dac1c389510e3e407446d8e170226075c46a81af152e203c6a848db83020dbc1038fb30411008e884801313c6008c5018a1f147e159452088f08047004c88488db0026240c88489e313723f4434f86bb0ea6008c0b38d5d1f7e2a82011c013120644244f180229123224458140238b5226e414584b70aca008a4f1c9e30302193432091230aba355451480c3017e0a3c22882db003642fc05281af13e7055489749e383020dbc1b582cd203a28a24dcca4121cd263e2fb8486931b132c2d6891c8d5b15946ae86ad0cf1240e0098b71145e240c8848a8b070226345b5856521921a3c5bd87af0bee19d42ff8c89139526361878211070206044c6836d04aa44d24c6c38712870604187838115ce41e412a8561185124b61a38a8a9207004c5b887c7145e2c3c1be910f12062daa48cc9f51551245e50f83471405237e1a38ab291b743745594891868e29f2145c95915410a0e1f48745162e1372131c28b0bbe0a0c13143eb88fe10cc46f4239847216a45288b39174108e68178381104a380a0faca971542210441e8ab3215612d42b190f10b5243d411c875707c20fac0a087430e1a07d45e342398472151a41fd00719c51d565eb846082e320fc8304013802605c43aa8ba903ae30ec4f148758b4e16e23aac01302e22c9c7ea83471549098e143885282e33f1c0b885a9002621d47ea87551122236c5198a8f16820844187843b0f463d7c60c84b304c62d6246dc5a9097a15b47b2902f14ed22464488a3307022a3a448c5a9097a15b446d8fb11121236e25e8381144210ec4b7892c912327ec53b8a8308760fa42a2828b0eae2bc437f828319c51d562d48a9914722df43aa889090eb004c0b8866901123f5443a88db0b522e1c25e8f5f061e2a9a46dc5a9153228e45be88918422) (q (ReplayFast.packedGroup 6 0x6bc0aa81b090e7272c29289d6907f127c41f4857812606ba41fc3e30a523cca341d09113350d061ca80c4850717d4648417181260bcc153409580260084290868303be16942508283012a0d045da409580260084290868303be167c14182070b4a12842b084a302e244241a080950c722dec45a8ba308f612dc0d781b302ce044c1f38c7f0a8d02560098207107e02540b38ba3096e151c1f387570dfe19d46714283802614840ef859f0b4a16040c08283035e18e423d88b48d070084290801310ae17dc250872f0b4a18e434190ed034a280242bd10910ae218e55a8347166911b6236867090af004c7fc80210a4213dc0099125119520fe1b5912912a120c632d85ca904b32b40ae41718cd2004c329867103be169423b847b09c206bc26184c102e1135e65681ac834706042ae41718b02068a010c02109ae3e340b88fcd195a04b40af46eb88a21572317c0bf0739150e5268211155d0a3e0ec85a483470a3c0d1859e89ef19047e244d7802614dc01044678796062214ac4a719bd0a3e27484770b390a0e0c089430a8508e6163839c83bb08247ce4021802619a4010864d061a18e40ee82390ce20a0c0ef8295051e119c61d89ec88cf077c2d48467096e0f9c7d744679876277a147c1810aba20c414742958026226c147cf3703be3932141c6390e5e0c5c85782830f8e0a3c86e85a9188228fc4318b4c851f42bc14742398042077431c866904720d0a147ca7d1566280c71a8aa084730c5c0098239040e2dec55a828f14a2246c5d0428f8026081c41f4239862e18e4186864d002619a414781df0ce22ad45bd8467047229445c78381042212d41f382948473004c0ef85a9174608e4345862f0e7e1b5426c8113036606b423d81671ade2212233c18122421572147c317061a2ad414784670b524372233d0af12b208e47af428f8c9a06042ae80851452030c14742838c9a004c0c0855d010a28a405f81d910ad077600986411ffd00860098669203a00840ee8341040e119c1418a5111c62d4c5d083e9096e3f643a184f703be1bac4c584d68dd729442fe8c6b0f460e04559428388ce00840ee834105061bac51383e7104a082c1088f9d14f90a0e23381dd00420d0400982070506077c80e8669118624b4439898b894e3edc0628395077521ce2fe8c6b10e524b601081dd0682119c26b828290e728fc5a68aa10702218e10887448507004c10382830dd6289c4dc8b02868717f43384283868628fc5a687a30e8a1d0c10882831541119e01081dd0682004c1038a2f16f22cf45b5843b08ce12741f284610e6a1bfc50b8ce288cf2cf45bc8467040e2dac21d85a9161e0df41f2869f19061aec35e90e919c5081e2bb8ce683bb00841a081dd040e44244318b7914a22e8448d8ab290c744240ee82070026025426b84a1107f2e8c1f388250ceb294c1088ab489af004c233c1df2329025600984671136004c10381df203a2dec2fb8fb7142a188c1dd80950399077689281dd09ae294459989b91741135e89281dd09ae004c25085f70cd231ac50a8675215e446a412c83f1fb119d604390af147e2a8410883e719c61ddc36f829105ae189a26bd12503ba294c59a837d22362e8a0eec01303ba119e2508b7a83bb226c009846716f617dc2d281dd1441119e299801287d710bc5e443419ff2004a0b8c1d9002500861f58021068219d42338171171e2d4c5d084b507d215b426b873f0ea6151c0b3854282e3004c0ef85a91172209437583e9147e2e0c0b88aa0904b2d345a38a7d047215b4515446780260fac010834103be0604233467587d600841a08b79167a16a42a1816703022dac11c8f510eae25bc45c8a8a8a87004c0ef846792a20dbc0d7801919ea0ef21a0c341224a119c11c85430dd613dc5284543944e2d1c4f18b0288cf0d0c233434196c228bc587837d068220945b54341961e0604880892c8043004c33487870bfa0d0401081811195008600981df203a25440108e4c868343b40b3818106823f542a189fb0cea2c5451a8b4506fa43e233ac4b70ada151c3ab87431fb20fa44318b008a872d2c5bf8b670a8644521a0d0ed03023f541a0867510e61bac52c8afc90e72c141a38a7e8ceb43b40b384bd0ada27dc33a48639ef6209233ac56d097a19d44c585468ceb19d4531434186822d5c5188b3f151a084479843418b5221cc25a886320620d02431caff10c6299a439cb07068e2a020b8c4b5042205c21f5c01310e60fac0ef8943143612842c085a094370fac50d8a25172128ce87e8fd0945725bc18787570c5e151c366816721be1362512c8b9104a294c1c08ab49437250c5d143eb87d62ccc1a388b915650fae80e801314361a0c1f58a14944340747c143eb8cd217dc63590af094202545108239144a2a5c5b08a3704220faa512d0af104a28864618f8287d717dc698869f07be1aec1f54a1b8d062e8c59a8a5313c62e4250bc20b04223e745454a158bee1284500cac909051a0e0c0836b06de0b3434149ff9f822e6a439c01310e614fc465c581119527ee5868a2b13c62d724fbc3e714aa151a4f1c37d104926e61be911a90e719a40448873128626e432b8b9a93733ffc009494383020dac1ca868290e719a40449125164221cc1a3866901122c844a184b51701250e334808912863f544fc494390121b3426c81130662) (ReplayFast.packedGroup 6 0x1c665e283af17a91a5e34b8718a05f18e4337808300fe2a6c153811499c33da408a4c6798ce338419f8c7098cf0cf419d8c66957f18e40138083002a01fc54d8abf0229407632886550d05403e32a8049045607e40b4866f0ec603ec1535009829a146c7e74fbf88f20fc27c1c47915953dbe08c8a7c9ccf399c87648af8caa194432990ad04222852453cfbf114e22ba632c6350ca619bc0418015005201fc04280bb1aaa179c1fb8c65095538467eb80c4914f3dbc20c842b086210942908e111f06229a803c6531a822fa46a98fff80961d42453c8a70caa194432985211fae19bc06282e90c4207347e1891a9fbb194c3a84f838ca601c45ee8be9094a0fc2708ce1100e2129c5f44e11914e3f5c3378f83022618c4329863709420fc469d8bdd1fba2adc60e8e11029a166428c4e118942229c7eb86510cde167c6598577163a06647d082e912aa34fc31086091c213f760ec859f0a1e057a7b7cfdb09aa148420c852908623f6c4538fd7022618d43288655156a2ecc5d6811912f607642cf85a50366038c25680c508f208d46728d3b17ba20c42878f6f18ea0d146944fdb8ca2194c5bd4fd983ae0592453c1130ca2194c32a8c73114e227a7e6c6391f993f5e318863700ca01a428d4fcd95363492457cfbf0ca2194c32a8a9716c204644b18651115e22c429086350c62194c7e781d90b4a2e345c88b1d046a182c2e54fbf8ca214847da86551336046448081130a52279c0ec81b30ec605927ddc60b0c413ed6328865313952db606d8b6c86bf0c4412b835e9f6717d42d585e89f5f09ac13882289f5b08dc1008f9c9f4f13f421f4e7785a239da2a7c3d90a9e405a081c10300613dee405855c851b0ddc146478b80321e2a7bbc3191f393cc622590989e4f194c64a40dd8a6e13a2022c04501b93bee0278cbc9def292c1e6803c9dd33d6c2958ed980aa138276bc38f06260d62768c4bd1e113b3e2d58aa49d9711bc0268cbc9d77128423f4eb58c0e2aea560c38f15813a6e16882369c370b3c13d4e1192f210ec4b541919c2206540c88e1a9c2338440cc8e9a9cbb39746f847998c221e643094e839cb6064c7304e5d9cc6064c72e4e7f933608444c44d27871e349a73dc81b0422210a73ac0c5004e08da729c2d50c211bf635286fc9c7300a41fa4e33840a09ca6e8cdd70a823742716c1b91ce9389607784ac9c3f022c40d4e198a6e169270bc0171c2d2db615a900f16d908960f7827f0449385e01683f49bfb00bc0168dfc9c07039c1de4dfd86421d1a6bec2af05bd2ea619f8ba88b0b16146be4d8f83fe0b2c11b4d7581de09140394d6f8012003c1e44d3d80ae08b2511ca271fbe195c5114d3598663e72687c2350189341650b8031023e0cc267ac5ad0802173a679c64d0c821462678c1330669339e2d585ca97030e1c5c04cdf889a155a4b6c96d1f8225c265dc43d049532e63338c6a992f015c5324b2f965e0d1c55747e7810601fc15187e698ff07dc11b4c4981060b2c0624c4181d216542554c2985e208b2464c5ab16f91f4e3e988c897cf10cc2494bd78bca11423e9c5670fa52ea619e8ee897371c4c1ac4b93867a0cec74148cf82321372464c8c9119d2e166c7841d1cfd23267e088c8970717e417a862097030b5c1db4b7f96fa09ac2324b7d8bea2f9a3e5c37f0f9525a665d896896db0ad481b4aa58be22a92505c09f14150246066809080071b7434c8d3d000608c25b4c0791a092d9e0248fd696c70bcc17180c496bb08747ce4b5981de0ef25abc13316952d360a2831b06612d2e29b84e2968b0de43474b43843a110a5a0c53721152cfe0e5858e95732ae430f4b398aca19e253bca7706092cc603f808509092c9e04080850ab9262e72b898b1b992c7e174860b0c492c5e060839d1fb9037606e80a4962b05640d94acf959e2c3a465c8cb1e1e0ebc75e4b0d871641e22e8c5330ba1170e2e1864e960f077c0d94b05896e136a580c15704a10496661812495fb04b46394125898e049401849e392b6278c5cb4afb89561892578c03102fa3852575c4cb07b90b9615482ab05ca09ea573c49f15a3159c3cf4acf8a4a2c62146c25705192a9e2bb8858880742a420147ff825a1ffa552c6070bd1297632d8a5c953b17ac5434a9b8102020c1b74a999c4a3b5c1408ece9527387c77b8e2d05123b2a532c08514c92a3e5478efb1c720a1476c4a8f951e09fc1448e32951f38a41408ed0950f1734418843e94ff20c483f4a7b94da19c253cc1770ab529de16182c90bd129d6161827294df095c1ac4301858e0c02536d0eb035d29961e6803094c703d40a14a6185ea0aaa3c9c3750f252966166827a94ab28945014a4ba2d200f2524c64d066129162508cbc948713cc682498b881e3752092c98b024a05f4088814f035928f64e5852913cd28ee4f3849f137927de1c689f694730b142e54a358796285a518c98702b528ae1888e4694533c3c76e827f1e09289652f8257156528862f3860904e5286e0918030942f0c6418d80308eb701443ad4a15948e14a451749fb871a0e3c4ce41a7834a069c0b249f7871e2b1a4f1c567170526e625586229317131c018812509c525667fa81b09287027c241492d82560cd248dd0ad068e238e58785291651232e1d383a91d69230e567856d15a1040e08181050c9d07560ea80c49137)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x120c598849d07be3a82131c89f11a6231c25b8565010602041b6836f070e0c342d48262819f00440148fc11f1100760088029003a3fe47c3401d8022007447780cf10360fe426f87eb10fa0df47a4888b01063b3c473886904ae1fdc463843b10d221f4060808501060e6c1c58f008fef0214040855b0ac22c3226fc81b1e92222c0418ecf11ce01fc0408f370fca022c3fb886904ae38340b784df118d1fde06080271536190432585cb1fe208da1fcc8ef1e92222c067881b0106007476788e70022021403f8015004e0fe479b87e50116137c463843b1c62308c12b8869193e22d430c8e7b045a2a6226fc02901022a9c7c343f991de007443e80cf10360df42ff8f491116020c76788e70182021404083f9154e231c21d87eb10d20e6c1c582571e010fe645883f9118e12f42b68f6487f30214040855b0ac21cf2067c8ef1e92222c041801d1d9e239c7b485f907f2033c3338f67164d033e43e8029002a231c21d80cf162e21a21fcc8ef0bf2188417887fc87e717d43fb40cf86e617fc067401d802200a47c4401189be0fe464f885b003a0fe41cb84df002221c21cbcc9f07e60452008c0c107f2327c1d0839709be009c11f801d002201ac46e8389049e211c10e880d04ae235c3d5ce4b1fbd137e7e083f9193e0074008886909be20d45ae811510361eac43e838910d6239c12b884690d702140418e84908f020c20e8efe906b190432585c889bf00741fc8c9f00fe020c26f821d05460bc447744df90d2045440d887d11de0ddc2ff80831d9e239c12b8ed721c63e121fcc01d07f2210c26f8da48fdf022c23447ed80fe020c72f44df802200741fc806b002a009c5dc84df0766094c3f68f6904591fb600e83f911dd137e61d88ee87f30fe426f8fc1068e20d226fc7eb108e03041cd80271a4a3f7c1c786570cb2137c11f858110d624dc43647eb8182020c04087e9873a0db23eec41d20450fe6060808301023f7c1fc8bb8803b1ff406087dd010602041ce8fdf0c82196426f83710b0200940a280c1073a007405d8e750fd61fa43f787ed071224da3eec7dd0182020c0408e0918664122401c4bd0a8d03e66c58e5c802303e400847d785da04523d5c0c1100503e63eb88dd0ffa23bc3d580f8900704541cb47ab818201fc00a8083004e02041ce9049073e0bec7b48ff10c9a190464f8c3b103608b4469814d02b22a3c28d8527116103e6041807f01f221f41c687ab048a090c1518a9310351eae2e688030bfe21a47c283730f55220e320906e9007020c04083712036200a3ebc0c100fe020c0408fdf0cc60564320865702ae06ac82483710fae349c42d472d8cc6055c395c8831fbd14266f285b71bdd137e04280810c7e15720bac2f10545004600881751fbe23720bac63d0c820304041808120920dc40ba88d70883030404280831f3105d669280c10106175430a817508820e3c42d44419b6e17646e341758182009c11f80851b82365c1a28db2802303040418081002205d41fcc641209105d600880c1010602040ba84df0b9105d6395844107f205d409f80111b02030404280150106009c4228e530bea1424326851f0e5a0e7a284c0c101061422395c44107f205d409f80111b02030400a80270e56193428f81f5073e3da4396cc9f1f8239ec11688b109e636b2395c08300220304284c08120911106220801089bf192c82444418182021404180810aba193482441759b0200a400a817508820fe4763840f1d910fe62208d81005200542be85811afe196c26f83f90b2a0fdc6cf43f998060fe226fc4c10a56146a220c029002a11042848501164e15f46bf8c0321360fe644f8d81005200541fc888b07d210646e64441804a05120bac011010a01fc040817509be11046c18d7b0a823612220c01109be03040428025010602042208dd9209205147e3864d0c8214542b2853311a5110600880250882051439587f70bea34e47e08e1f0fc9137e0608085004a020c0409049028a3f1c3268455118d11066c083c50922009426f84410102103c6d185411b9d1cae06080250106009c040865b03ea4124326864b0a2a40fc2e7814f0c2230ec11b44df802203040148025002a020c04083f7209205143268641129d1106220872b20b20ffc22ec4eb028905d66c0808500fe00a400a80811b1a35e46ce8d970a82125c0e083c508ba1104395872d20b21afc1ff817509da103c6c38d9b09be364a22ec0851b2e01fc6bc8029002a116422e83f51b2500467e080109aff15f47fc858081f3382467040119b020184060808500fe01d40418027010236a4421906d10d234941c78d911afe37046d08db701f20cfc1e28daf046e36e46d5803f03de0a1400886a9042936e60418db700fe35fc120821d1b760a0440d4da9868e21f43fe8bb99c122ee408a4da5868e21f264fc0830102327a6c0d0a91f8237446dc80811b4a01fc6c081f51e6e1f940c981e51b5136e60408da5010636e400e8029002a36fc70a835510d1374620480850102234c0bb80811b4a02146eb8dd10ace231c45884c908a942a646e80c1004e08fc6d880c1010602047ef864120920cec6df509f843a24b284cc5f90f0d424601684cf211f06142ae4f4384d63d0c83fc2a920c30384051436786ce193a826c21d054940de2218c8b00a63eba818c76302b532ae1d483a71955) (ReplayFast.packedGroup 6 0x2cc6fc80b7099a29a42888110816f367426885808167379c15b8de9057e37ec2f28df30baa0af46f682f306ca37841a582b11bd6009400f8cd11bc626146fa80b7016603cc01685890a8233f436080b90d6a11142ba83c509d63e1c6f842f39bce0ac46f58025055a0af46f6801f018a0adc6f4802b0cbe0bcc61c4203885a37da006c2c90022213a004cde703da37c474886dd0dc21e747c987270012080c6f383a91bea35ec2098df08013126415f805f1992378c1ff8009001a1de46fc83a91bea035420986610b1637da3bcd029130e377a2f7c2450b990ea607485ef1bee165425885091992378c0318011018a1de44f88deb0dce10dc17582e90b9a0ea46f649f18ef203a42f78df70b2a12c462085f713e11de603180e9002203142f78df70b2a0b4c6f3857f0a0230ca2f7cdb30a1314241e58def0bde10846fa45ef8a1200b42f787791bbd17be28483cb07a63a7c2ca8c410bde17dc242450980c63e247c384fd1bee39046f38011085637d40748d0f01d23fec3d485089c833e1c2878c3281b310bc6fa40d581aa03647204e9f999204fc0af4e858676379a73dc33b1bd939d630d84b09cbf10a46f74e5d840a09ea725c5ab0bca172a724c0d701a639066f18cc91aed38c615a82de9c3f35dc214841d1bde3dcc6f8479b8f36378a70ac499093612546f88e0d9bf23e9c6f9479b83921ade09f815a857701a400880c5199e0ab416882c71bd2379c6f581f104621b8435b842f0f3637d42ec82bb1be5376620e8d769ba303ac82f4dc7882e37c26e0c4151be936ee3d48de4999305346644db9867a377a685c5990afd33266ef8d0b199236de19e8dec9b6710646f84dad9b2e377a685cde7029a30ca664c06301ca300e00882d101892da61fd8df281b737ec24780db055a300c6ef805d03860d146f382cb0b7e37a468586b10c0a17643398df31bf22da46644c038802300a6d5c07b03e23a7a5b4c40104aa18046fd84eb00f60ab405f850f0aee154c6ef8de100ba06f46d48deb16d212ac2288df50baa036c7204b698aa637846d48deb055a2fec5fc8b6908da37d26d4c2c5058e379c1a28dec96d3036c5b446019bf602fc2478499093612546fa8df11bf237cc20084fd1bee18042d58ecf19b615dc258460189fa3e7c63c857708a618045d5852916f136960178f889b47105c6bb4da19b0a33626cfc41d1be136762f28d9b8aba16026cbc33f1bcd364e20b841b1bea16546fb4d8d83720acc3784d8b8f42361e2118dee9963053c20d8df6930b0ac415b8deb223a37a22d1c9671f0d162e0db81511bbd080e1018df88a0f0ebc0e9420389e613b46ef81511bed08060fb8de519622fe45fd802f040608046c381ff0416039407480e71bd60a8c0ff8de904fe37dc6fa8de30b1600bc5fd8bf91f0e141c2d189849b0f13ec7c34d85882e104c6bb81591bed360e2078dee9b0301ec7ab4d7f80f6333c6f44d7b9bee05446194b9988d62e626bcc0d70376001a36cc27f0db135ce00881cc9a7311ac6f742778bee1882003c2b11a2a01ec03c80071bd237843c2823106ca0b3413e86e104ee1adc693c5d50c093456158805f0792198483d81eb03e21ac413e8de90c0a328432f85d506c2254215dc3d300d217fc1588ccf1bd23d2c37086b70c0a175416d846b1bde10a46bb82bb1865339e2178d7698670cfc6ef4c29868a377a611c2df075e378a2bdc1670af635dc4c3c151083237da2bdc06b0836104420b8df71bde37d40a785010b2a261c2bd8017005a042c1fa846b0ab9300e7c38bb98a1e19cc6fc42bb9bf63e1c2878df905762e4e3398dec857737ec0748065199e37a415d8f870a1e37e424d85051bee3dac00880c505a2379c53f81f10b5608c437086b70c0a17646f982db08d610946f745db8bb6147a58bcb171b9a105c7994b17881610446ed4ac18bf20bc4826450d871a2b0227dc50309f6193a283c5070a1a3f9a11ecb170479117e6698ccb08be302258bd03b04a52a9e587894b023229c24d7c5c5080d0ea61d489ae954b3e1c00d8d74827b013409e4a998ca63efa549c05502792a3e025807294f30bc4328865505ea1a0a4a7c0511fb924de20a842f17c124761e683f691af181c67348b19726406243ec64b0bc64122438c57d050e0312436c4211e71218600c885d805e0fda42dc4c11239211e17d8252901b04e463947f7825631ca131c37306260e2468a40cf84c6033c3f64771810a020c3cb44df84ae137a2a2c07f010635ca26fc08500fe020c040808b1c62383421d816f10c105d6105817484c701fc041885c819f00540138c29045500761b98770802300741318011005200547c384c10a5e426a00ec01d04c63b1c2be8263019e00743298011017600a47ca8f870962130429785f70a3222d469240cf819e021403f87f709050d4621d91190a89098e067801104c600a41a883f98b563e221a8c08308822a944774263819e007413182878cce02140408a7884c7239c469889f0182021403f8029002a020c04088c70afa159425b82630c220fe44458f6508763c2c7568e4906a20a1c434881b1ed22c5a1fcc89f096e15942fb83f884c7227c46384b711a615942be826310d2137c1a8888b07f21fde2fb88ee86a302140418f6508760d4478543f98a520fe226fc085010602047528eaf0bb23ab21fcc08500fe)) (q (ReplayFast.packedGroup 6 0x2de004805f1bce08046648de3016e37e406a8ded03720eac1d48df5091e0b5c2ff80091bea18943fa87f316d903560048e9a816f00243398e9b1bd9017e2848df91726126c0088cc91bc635e442a8dea80130044031805f1bd602dc06a8df500ba37ec004871b058e37b433980f28013017c6f582471bca09140088063016e03546fa805d001237ea05bc01100be37ac427805f1bd609146f38cc91bc60ab416482c7058637ec6f68de903723604247849b01e637d202fc0111992378c0318e49028637d4074810f018a0ab405b8dfb02f6090c6f3805f075e042c2848e311bf21bec346849b21262b74330417b8022018c0a18df501d2031416b8cc91bc637940bd8de718920b4411a83b51bd20a8c1d7827f143105ee1568e491992378c0f682310f0a424c13f86fb1bd21c8c1668dec816f004403181431bea03a405b410f828637d4074801100c6043c6fd80b7816e0312087c17b028637d46648de3056a0ea46fc81bb031a1bf4087417b8b0637c40bd8ddf028637d4074801100c6074c0e0807b02e637a40628c49059e17320e9c49701e507066648de3038237b415980611c92363437b818c838301840748e49002233246f180631afe1eb46fd82b50932063437c86f7237a1bc40dd81b51bf237842be90430a7e333c6f987211bd105ee6db81431bea365c03180e91805050e6648de30286379c1d781c11bbe06dc0888e491992378c0bd81d30d9e1a346be8e311bd217b46fd417b9992378c2c4817a8287050c6ef81c182a210ac6fb418d9c9233246114143822233246f181b70562017c7248143085637dc8998489091a38320bdc5091bf1050e03c8de100f637a41a28adf1bd9043e7248506821733246f181bb01e70ea46fc40d18376378a05acca7040502ce6bb80d11bc602cc6ef8e491b5237aa059c14f017102be38d80d880bb03bc7c0401f8bca386a007c7251ade0ffa003c4971485000e0038ddf1b2e003c05782d1000637c400f8025057a0312007c111000702bc0038ddf00ba000c5fc8bfb031a003c6f3810b1bc206f40598079021e198435890f7078217146fd80b5046a171c2df80f3005a005c00f802500560e7c1a58cc314d20bcc26886050baa3e7c2c082b6821f02d40c6800f1bce08d42ba410b821a043c17940b5800e377c6cb802b046e0b44057c10b1bd9003e0038c328007001c6ef8db7000635dc0c6802d003e009405780c5199e0b5400740af81d214246fa848d1bf1000e05780b5031a001c6ef80b301e600b47c384eb02863e4c0018de70b8a37ec70a80b882f337e427e82028217001c6dc400f8c023e1a003c00f000e37ec05bc2d31bce0b5473d4007801e001c6f582c51bce0b1c73d4007821604240158bfb17f2001c6f380b71be205e4179823a82f302dc6f880071bce003c01682351f1102de0038de702f235dc02d81071bc2003c1688ded1c9202dc03c80b30932198434683a71c9238c20bcc1071bc2003c0038de705a237b41658de906aa04241b88ded1992378c1d58e4905ae08946f28243076a2672003c0b7001e02cc0038df9093639246c08de9059a39ea05cc4311bed001e016800709321e446f84007816e39ec7248006816f003c05f81071bc2007c01280b5036a06fc6f18ded039a33246fd8d77057632c46f8400f820e3784016800f1be202dc0e087911bf102de012801f018a05e46f18cd9016e37ec6e88deb091e031c2668ded0172379c0838de100f234520bcc0b71bf611140838de1036a02e46f3805f020e378403c80b3004a007c06280c70cc21ac434886bf02f237cc05b8dfb099a37b4079802d073e0d2c0bd853f1a4e405a007c0b71bf6009400f80c5018e13346f680b91bce017c0838de100f202cc07984991b42378c0da86910af61c941e486bf1bf2003c1ff856d0f2a05ea0bcc0b71bf61254012801f018a031c2668ded0172379c02f81071bc201e408480b301e6170c6f882df1f460e7c6fc834b038205e467e42df816e37ec24a8433004a007c06280c7099a37b405c8de7020e378408580b301e616f46cd8df8816f13346f68107021604245fd8bf90bc602dc43e864e816f1ad43098107021213346f685e30bde37cc012801f018a031c6f080b301e641241cf839d06960e847db8deb05be1be41e08cfd1bf2144405b46b597f22fec0838109021613346f685e30bde37cc2dd85c31be117be2f290488bc7009400f80c5099a37b40858109005a2fec5fc8fe90c2216ec6f885c31be611442528dc08b87009400f80c5018e13346f680b91bce041c6f080b301e612442de857b1bf116f602f807903821a4435f839f069633f22c5c559202d15d600f8025204d133605c8e84888b0424083802d093612646fc8df11f463e1a1e2c36b04f502e6085810900562fec5fc823f017237c4179c5bf0b8e193a05cc10b021200ac11f8237020e37840598bf917f602e46ec8dfb093201841fe8079199217bc6f18deb036a0ebc06b86610d1a38c2059c025055a007c06280b31be2105415ecdf501d23762059c0b3055a0094015823717e637ec15a8deb0e3609146738df4856f37e467e8df2822310546f840b98b7a170a059c2ad003e00940158de7057e0ac415b8dfb1bd637a4059827518361842059cde7056e37a415e8ded05e60d940168025003e005c66182bf1bf600ac5fd8bf90bc6) (q (ReplayFast.packedGroup 6 0x50c3008427083e374a300cf2d085a37220a1c1431e5d17be09980da8bdb159c75145e58bf23f8a2f1c4f70025177646c8b3e8ba305bc6ae45c395663f0455545bd8ace16261c790788af707e470d41018bf20bd40808a608aeb189c24e8ea28aa730c46314509825a0592283c537180d13e60b78a3289ef17ec45a414382863ce221ec48b087a0da226bc05710ba08b202dc07700b641120f9c0e903e50fe61fc8278899b03b40e644998bce124c1678612892f166c399449586220dd4195448d8492122e168823e891313dc7ce40238876008c2ee4471808a056a237c5f3116911762648c5e8793169c7c785e887830f9c377422b87164352080c169045617e487d40f1835e02043b583c91c9a03c431a86310cde0f241e0876b05aa06bc22e810120862b7c422445d8efe020416a85810aa6060442283bd16c617ac65083ff805e2cda080cb59232903c61e483c105aa06bc3b581b302024204040839f03020d8c2c0857d07fe22d432d80f10c9e13e45ac85a4888b0f9c1f28b3a879306bc1e484450af90f260348065088a16041e485d120260ffa222c2d503020e7a1ffc77f03da3fa21e4c5331fad03c646d89b1008e185c30c80f0878334dc0e643ab8c3219c21d4c2f10c410dc63d78713045e1ab41ad435f86be241c1b9890486bf0df41bb892a86ab01a451a434580aa1e9a16fc3e7136d0b2e06f80a6857b034c82383af0e9d0aee0d7804d03590ade029804f03610ace05d81e8820b041462d42af8bf23c9a123c101030d08ee02687b8844f037c112c04d0145080e017827304f20b3c47942018056005c11441ff8bea09ac154417b826a05ea0f8c5f9043e23320f6c66508e103262fc80c883d7182406241d387de139a0e3c4cb0802146a0e0c5ad080217220c6c5fb055505ee1118c8c82f33d845ca4143962e108c6ea41118bf217ec25640058cca394c002410f88761d54768410b86220e0c108835f04ae42140ca832a81b714bc63c40d9870a1f6a06ac385106d034612b8313071e0ddc1ac40c785da0ef205ec4d702b502e62fa826b0bcd02d622588bc816700c426387e080bf17ec4a140338592186c183400f88de425465e400d8bf6121a004c5f31575000e0078ddf00121adc0068cd9001235dc0758deb1b8e000c1578de9056a37ec15885ed1bcd000e0078ddf001a000c02f803319b1017e0078ddf00121e6a019cd97006637c40048d77091a123c6fc8dfb0b8a02d2019c00f1bbe0034004848b19b21e6a001c0b900be02cc6f380bd001a031c0048d7700b64034019803b0072000c6f740bd97f62fe403d80791bd237840ff836519422b9474e40b9801a003c6ef81b71bc633640e28df9001235dc2118def1b0a10b46f8878f1bed02ce0078c32800737940fb800d017a02ec0048d770006043a02fcded1b72003e02f800d001235dc06c8df10a0a37dc216800e80bf000c0a2400f99b20592006c00d016637d40078df10012362c6bb400d801a02cc6fa800f1be200246bb805f1bbe07140bc405f816637d40078df1001235dc2828202801b02cc6fa80091aee361c0078df10796017c6f48083016637d40078df100d200347c48ccf018a3e1c6f682cf01b5017e02f800d01aa379c1588e491b0102ce02f800f1be201a400680d51bce0ac472480b3002203141678de91b0202cc0078df100d2004406282d5017102ce0598df31bf6003c6f8805f001a03546f382b1001235dc724805b057637b405c8adb071a1bdc71840b99bda070c0e381b91bbe37e46f1850f1a1502ce6fd80b31bda003c6f8843f01aa379c1a28bb91bbd02ce0078df107a6017c03480091aee003406a8de71c92333c6f48f8707f602cc6d58def084e37dc2828fa71bbe07146fc405f801e37c405c805f1bf612545b4405f801e37c403480b91bf612546f9903901aa379c02f8c291bda333c300843e817303546f3805f185237b40078df100d235ca02fc00f1be200246bb8003028a141405c400f801235dc001841b1bee003c02f8ddf028a14040a780d11bf1017e06a8d96801f000c085845d001e124424b8df300be37e2007c00d01aa379c1588e49001d017e02f8df5001235dc2088d931a7212aa085cdad01ab042c06a8df48217042c1658de905a637ec0068e49001235dc0888de504ba17542ec8df31732397a088c1f7001235dc08580c100ce000c2148def00ae043e01883cb1b3d02ce0598ecf1731042e03380f38022031206cc0091bb103560048ce6801b00346f540b79ea612b2059c46b095902be354869a80bf00246d1400d801a00246bb80691b3d00360068dfb0022002402f80af1bce17348dd80c51bd202cc163807b1e9637b484980091aee10a42188def1bee1e3c70a8d011bf102be0048d771b3e00246bb82c5002202ba02fc0091c3d003600880091aee017406c4009801a37c4004805f01e637d202fc111001b003406a80e91bea02dc7c4400d80be37ec0068deb01aa03a46fa801100c6000c2e28de70562042c37d9093046207ac0f68de5009200c405bc3cb016d042e02f8dfb001a37ac2e28de70562063206ac05f1bf600346f58009002233246f18063018a0ab416982cf05aa379c6f48ded03e208c484986fb044e36ea02fc0d51bea017c6f8800901e73fec6c140d580be044205bc4211bdd017e008805f1bce02dc6f580e70dcd) (ReplayFast.packedGroup 6 0xbe4300c2e7018903ce09980f30c012bd617082ef01892bc605f81e895cb32f42d24adf825a076429b81b30b4a1d6c274484f9bfa0fd22a8c507025a14dc0ec859f0aa206b2053c0e1014d018e031884e90b7018c42d41bf80c606fa41bc063106d18060318600843f018c10f46d380c61b4a266c0630999154e031855295bb018c707410580c6041246dc06311b5240e031890283d7018c0f54adb80c640e2566c063192d0176031805c8167018c059487180c621c2136c06304d92b2e0318b629587018c6824ab380c62bc20eac06303a90496031812494cb018c532434180c60d0250bc063142d24be031892e852b018c14a4aab80c63932104c063041129be0318cc294d3018c8dd419b80c6066a530c063181d290e0318b1c839b018c0e6443780c610da51ac0631f6d1ca60318728818b018c062403180c600c2263c063098d288677281ed0041286e1c88b7c94030b6c22a428f825631f20cbc53b051d037e50080df0f2a065c05049f186ee29ba475c21d05da0cd408b825288cb09ac23280b89153018c0df8cdf00610e4603183909147047c0eec06303b91fe62f984828fa70dfc519406987da1382032c063026a286a031c0631f8e01944548fc100c5019603180650fa6018a033c3e71145018e03180690ff20bec475406380c6019c12887f8936f05541de48658272219460549b1a2060ee24cec37909f1261e0f68012930b17dc63540658a7601a4032806303ca058a4a1c53f089d13c62788e8c831b027c0c6492b871a2bd2393c3730e4d215e09c8a4909cd1f6e29b84e081870cfc745406981860e74034806700ca1f6c42b841d112b2ea4744485780ce01940318daf067e36423edc06900ce0194031833d06762e1236ec5f918d519862788e8a83b7076c42b450f84e20dba234c05521dd03ce3298895066a221c008864d0c8e1904325831b0a7203cc10486610dba019c12885cf05f62eca079c50f110e14e429b88950c9a1f840798943066a088442a87db0a5e11a45d6892b1721250e4438fc905f630ec7e1815904a208d41cf492b8a7216f41bb83791229241e1f2884c920b0be448240f3976603cc17d8c3b02b20942300c601110e04cc44a86411fca143c19a86530452006c36e88c113d51e6602b89808c03004444a831b0a1e04cc19a82230062180444a813310aa19047f28799170627ba482c1e107791e664828133066a215444a8fc9073e194c46090710c8240443cc490585c60b541db48c18c961904323864d0b9e444441a488782662254432c64d09c51f262e48bb28e6b124c2f382cf1c65171e16686f888d304cc7e487c908d2066c29b88c088d32254326813309ce3f2409988950c823f942348855134d11a6099833500ae0f7c2e38fc90f9222543208fe504160c6c326850f141e219464b80310fc21f6c5668939093e022c2348af90e6a2bcc37f86ad19c62bda3edc1331f1a42fc0eb81b308e332b423845c79f9222543208fe515d9143e18c889482070e0c44340f3847e02fc16982c515f502ae2df85c70b8a1f6c48280e901e6011c0398d75046602ac008810303e719bc31040f38fb6241407481f3018203ca0f9c7db120a03a40318d0f0fb63e1c48280e900e600641218ac30a1e05640a681f3120e33cc199823705a20edc3414907920a07cc07485c50b3209da287c0110fe6143a13bc2770955143e3ed8f87120a03a42e28073002a241c0a8850f0dce18842fb859f0955241e3ed8f87120a03a42e2815f0a6612ac2fb82590c4124162e282590c4923660ac85a0861342ec18447db8fb601c411a80f380c603ca247c48f16d91f6e7c38ac313dd02ae0558a4a848701240fb82430fb521b6207886c919b03ec07283bc910f233c08c86fc90fb05bc34e439b993e0e6a42ecb190ada2c8a003c079000d13c627884f309de3c7a278cf2109e23ca242dc6670c9e06fe26884cf006106f607583b3060d0016002803c836f2eb45c8852316f506d60da81bd036e070c74c41b590b606d40df8e7890b738b47394855843a0cd2427c083210520de2d885b30da51fd60cf8c208fe7018c0388d0e8fb701cc05f82368207018c02381028f9703bc25847b9986a1f2a3d6c4ed09de3a223cecff7005a45a23cdc6410c96172a3cac483206a11fa011c4bd02de008a3c8c091207a41a2072c0e50f511e1600a8e388eff34bc3f2477982de12dc85a90c48eab015c3a8421f842e087c0184727871243122eec5dd11c1145e2bb85168e4b15dc67b4721975a2ff44bd45178992216452785168dfb3a5c19546fb949e147428c83d31f291be632086390c8e193472e410982120512378c64b0c82191c32682051d3a386c2e5410d821a062a27ac4bd09e91b861c786788dbb14bc7c344f58ada13d2087c563093e043a369c121026200c22f1c46f0bc51b3e29286d28d83194c42d46bf888e424235bc0ef1ce9070632d81c0806703bc01946b58bee3aea358c65b19e9089e2fc8a60835306a411346ad8be23ad2354c4c11dd11a6e332863b0c86183c2e786671f3e394c01e469181da221c6b9468d81c63e0a339cd2d0cce00f43328f9e8cc3018c5b346198caa3e6a304c5f114410b962fc82e48c070e0c301460587062ffa300c3cb07aa139a209c0df15951036029822c87f3080c1fc8a7f1f11050e0a18b170836104c2068dca8287)))) (q (q (ReplayFast.packedGroup 6 0x11c0a98c3b0d4d304e7ce831909190cee609833f06763a2a609cc131dd520ee466883a9a5f2e3c2928b7890b7216c1da4b4d969a05823bcc97916f22bdc3bc8ba08edf1dbc1fb4487890e46da42dd00309611b9e7f58d2e8c03195464f831710b50f3e3008f9d066a04bc37381531c0601cc1e783bd05ce09145d986110f351b9e30083cf1ac607844f78253049e0e5c3734d638c020f3c22189ef04a634bc8818fee8c03366c3008feb04820f3c5d98fef1fd60b9c0f38d63005203126b1cf871ca61732300cd9b079e08746b181e10c02054c07d824319160cc408a8bb30f3636860e683b68c0307840088bb30c02094411a80c49ac7358c1e78d2e9b3f417c0b14d9b879e27ba149c29321a134be29e893290770cd402381530d4f380c03943cf879e3f044f446999c4a166c1de4109866204240ad4035806e00d4001448b84a2122c1db43cf9b1a0f3a246c48d076d171e20183b688cf015402b8334879f0f3c7e08d73120a198c7ef83970c7e190431e81dd0662055441d83bd058e101c56d83dc879f3f0423383f107420c8c6b989050b8e0d2405083f70d4e0f3c1e686990cc63f7c31d86410662055c6978d9b117610bc20e8e449b37366c6cec57f0aad366e2bc81791bae10546ee443988721014205840882f33d840bc4d978c960f726c9c257145d36367f5853b091203ec6ba4d8b893e2d52697c4770f0d2e1e3e589b19c020ef20bccb870ada05e2257c0ed095d1bae0a98d6285ef26c41de4099825a0262172c4c30dd60f342ae40a385ee028c172428d874e0a325c2c66b0dca431a4cfc08300fe0aa206fc5f701bd25264cf8d2e8e4b14bc4a440df8a662e14250872501bd361e56a8825873200f2209c41302c90a3e0ec828e901b076409581b3035a011441241d3901a04cc3f081d31171361605d80c1060d22b6123836e813307640d9809918fa141c29b88ad09d11bae26186ea977b285c7ce46f9977a04e43cc885685ef17e405f82f70df20a926c1c2c5047d242e1bf837d12151866328861883a719340e94d5f8a6e154a451c3171145286e64f8a1a930f19a44c345098a6e1422509c66706ad1bc631c86f0931f12844c741bd858e06f2508c039208d0ea62fc83a88fc313143f042dd8cda0aac16e82a887f317ac1fc46199abe1862506c0d71b1924f62fa8f42926b03b4708426d9c1209b2488c911070a0ddc49a4911941a0de4488493b94260e1449e4909921224ec1c28a1092130df41bf89088b8f2d7442a8b43043a0bb415c8e9d0b8e09240a983b49b0308d41708248986311446184d7f846a0b841254d7d9c3617326bdca6103590e6e060839a9aab199c6aa84c91205115e22b90ec9af304cc5248b4a88fb11f40d94d77993e2ff2093c12704120cd25bbc3170caa1e9c1a282211919074e18c812703a6285a0eeca1703b925fe4cc8375134925f64be838106f625fa56bc34121c102f60eb80bc83bb2b0c01581dc945b2ddc51680d115ad0c2e14e830a9147228c6454d7583ca24ca6b9c22119f135be0a985a4901f004431f880f098d07c604c81f09a73067c2ad4bff862e2ffc64548c18c72230211ec23d04a1251625b8f08921f34e4487837d128934e61bf8385143134de17d825304a240ec16883b69a5f202c1984d279a5e088410c8d269a5f3e7419a8135142d019603283329a5b18943f885cc9a4f285c03283309a1f0e7418b8d0f088534561f4884c9a1f2f2c1b44d0b8c161732682c6290b7132ee560821d05e232ea680c02d158533f66188ca299eb17ec7f144719f1a04b40eb81b308e206b23eec7dd20291b4e36980da99e7100c1dd4b9b97361eba673c5330aa507d60fa8bd289b30e0c26c4a318caa22e4095892d0c8e28c266cccd91f85337e23b83f099b30e6461d8ff1073e182c5dc4cd191b6172a555c34103c22aaa667ca35076d332602281b299870b241284cb1809e014c0d94ca185da41ca64bc1e51fd610de1dc84370b49317e46a89d498b7129c82f4c4982c203940af4b8397de03260088b83019213348084c41894a0312510c6691441306e329812d03b214dc2a884e90b4a2b543ad81b2940b19a44c2435f86be306c1bc8385140930e6017801b045130d600880c4986714dc8654c3189863dea614c011146a3eec06248d79d9e181c46b8b830bd5187e2f886070c3d04ee3378626824f04ec0934c239846138c27083ed0da5308e26284c70da60fbc27445af8b5e19242d686d309c5306e1bf835e8f4b17dc3d24c0f9db2138a603c0572171300e2e585cd0b5a3e1a284c1d90a11267625e856d1339049e09380308dfb12f427cc56d09f1136625a81190dfa13625ffc7291f392ff664583171f3a086411086550cd22fee082811f12052fe6265890283cf079c17c83bc94370c5c0bd8c6902fa286a1b8c379071e2ce42b2816f06e128c618d8a3097730bec64486250bee1cca5d4c6071911224e44983b4972b084445f452b8a5625225c9c5f107912e1625085a4946307640d98ee5100e3bec0228a310b412db6095815e96d3059c42c4b678bf20bc41524b63813e06ba5acc38f1e9a422433c8561218a059c8274b3b9b1e2a1a58ec2ed1fd5154e0ef8f370aa502c60ec81ad0162057a58cc60d018905760ec81b3035a1d8c058815c840b081413c49878bca261a58bc057098d261e329898695f7) (q (ReplayFast.packedGroup 6 0x108c28284fd02b606140f0858b10b22c641fc8cda868b008c05b800d01e60d140298751170e0cb4029820908021954394822903fa13ec21143458046100458b423f9c02216a104c65504a6014c196821910ca16fc128400d816e03cc1da80230f9608fc006833506621fc483a864b0636119c24083d307f60824100c83107e6108a006c3b501e602dc3e5823f001a080211fc01500fe02143a88480840327bc1fd82e705da25cc11f82210ea21c6c240400d816e03cc1da80230caa196c20087cb068a2c5c83a8053065a08043d3800c84030cb402990750f961954100876f11b6240c24084fb0992142c7cf81630be629da1a2c0b70046196c07986550d323e741a2821904422cac2114699804602dc2008d73142d02de07988c1076a02dc34c89eb0bee32e40118c3b0afa268a460c0f3016e1a645d940b78caa005401480bb193e045467080b707ee1f7234cc0230cb62aac34c88c10662014c59d81fd03ee173a460c8c11557008c1da8d77155608641108b3b0662220c3f882351ef92cee32a832d17f52aae0118d770cb60cd47ce864d025e077454386bf0af9122e64f8aab022908fe7ce831909160b9c11f4aab8bf6358234cc8c11f390ed61da8fc700450ed61da869915552cae32a84fb07ae2b0a543ca870a3d08fe7ce824f063208fa58bcf9d025e285a1f9c2c9004614140ad80eb060a03141f98610919b327c5ff43b5919a03cc5558b17076a29265248334876b12a41f8823d04a20b441da815508452c5e555839701e623342548023162e0cd4198822107e2285c20087dc962f0e5c011865504a6014c196821917f52aae46689ee950f052c28a4a498432122a509cc391f11268e50983310c9a19044d14a13828e055428e48cd919a0bd44c5c2f91469235e1f887dc88cf119c1aa48cd919a0ef41db839f05aa1ccc31248cd876e327c555487f8b4a03bc43f4409881221be2078404907f03bc2554291870a022c148478d80ae1dba32fce130f1a108e32f8431084a10ac6e5440b9316395c7ba41938326102c20884231e39064e78b8dbd082e3c4a07cc0f910de10440c88003107e064c72d486594ba2fe4018483f9cc2104473146c18cca16ac36041099202279c4ef8371134d008e41f810900460cd407d8f96907f04ac011479b87e21e143c5813910ca2c5c271479782563f62373c3e71f55197e3cd84210852376a266c3bd099a0eda084c02303ae04ac08445c18c0e1ab459d8ece881736fc2058dc2804703cc011448d92f22bdc6b38ba085f3327c08a40c994921392011c0c905f2170419a815318761cb45d982f90192170419a8f9d02a6008c21f83bd086f0914441402385f2197c06485c1066a19547ce864b0046199432081570e5a110c0a98e03187619341cb87350be60ef41f882e7086e12341c8465f8192170419a82f902a6031a2e0c2f901921704011461d810a11240ee45c18e5a18745d980fb00e2087410c82430b560e5c2e08b19150d17062d583b70682197c0e6855e891b12a435b8adb00110be606486e71f3a110c18c82f905f6336424642f981921b9c12980c91ae61b9c1cb8f9d142e0c6418d864b0886008c17c82ed05ce29d43cb824f1a6a08fc41f8d750b82050c21f85c50abd20fe29e88cd1fdd1e5e1f88a6511791b9e06482190f2e094441f86e7072e07841db88cd85a2031241fcfc109151e5e0648699872e2bea2e0c4a90d6e23ca064c83b01910e465aa8b7b107e2eb2064c391004603247ce84431a6a190446b89ea81930e44595811f025e008c2f8869903c203242e081eb004e08a234cc3911656047c09780230be22fbc1de83b90b82186c3038407119a1a643cb48cd81062aac67547978f2e16cc1144699923a1f722e0d05114390e464f783911a6902be0578cec87230e444668c8b02aa198c4f74391919a327c0118c8b00a6047c1c88a130dce1a6421f83170caa40dc2af85c1080d1a6650988cd193e008c6458053023e0e4418b903706de24cc123853d016a0fc434c87dc9427233464f80231916014c08f83911f820ee41ca9037199e17d4114802f031223340118d8d1425333e30985e89427322c18b8655206e0dbc1238a1317730fc425487dc94ef03ac53b42cf859e09ca466c8cd13dd28762f4856f010a0e42466c6631fbe1904198815505ed211e0a983348f373ccc2178dcc879f01541fb4023879e008c353c6a70c3b03ec46686eb1fd60ef41db8c8b072e187485386248c3b13345dc4023879e1954595811f143a3e74221864106323f7c011884703c23e742218ce10c823f7c323864d0caa27ac6678e77039a1e6a011c6470c9a30ec1de89330d1214f430e880707e21f7421f908f13d61e6c2ff89d7120227b44d389bd13be16a40114a1d879e2cac50e8fc305f609441688905169b0e5c0624b2b866219047ef810903ca14f45a64a1d943a055433181e50226279c4e58b2b13ad28764998655079e0ef46cd8bef0c3a287402985a1194e368a30ec4a10c3a19c433391b71c3928761e78bef077a287419680530caa36b46d585c1887e3e1c2e08e1d12cd36ae1e783bd17de014c50e86551b56368a6d6c5cd045200bc7c34dab8c3a186c33885cd087e38726cdcd9b0a7936a604080c49b370f3c1de8fc11fbe18ec5f78053080e366c6d1c76f0fb9366e32a88769ac70cfc74746a7866a) (ReplayFast.packedGroup 6 0x864105800d01920d7c4fb80d101f202dc0c5c2870d7e009456140b7816e1e8c37f90b316e22dac56c837112bd03e6024800d13ee0324105835f07320fc43d186ff031608047e780f90b7e21d2100c5bf1e31062e006835f0192012410580d10f461bfc10082210432148429e80f90c9616b41988ac302260f0444f40f9801a0d7c0648049041627dc06887a30dfe080432d818b0992199c11082190732195407c864f15860cb437542018b7e338c5d8418b816e16fc67140f9899600a4006835f019201243d186ff1bfe0fc406889f70442086410583990caa196c358840104860f741c981931ca22cec7f0830d12920d5407c83e719c625e2068c0d10092088410c818b0c3a121c324864b0b620cc45618f7b11a621a43f28371118d062e00689f701920344024822104320e640c583b304bd062e02480c907e20344285800d13ee088410c83990316192c2d8833115863e240ab80bb08cd062e00680c9009237fc1f880d10a1619944fb822104320e6432a84870ee20fec0ee802d089a062c10085bf032638ec4bb81591a050ece2d8851484bf0fc428586650432195424383fb04021ae478c84211e4908062558877017e01c411e40d1808e012406482cf07e212a41c8800d06be0324024820b059e080425483f101a214f2100c5a708890346332800d13ee0e6432a825f009200344fb82210732193418d832d06b61bac06881dd04860802167c221043218742f982b30b62358456142b38be622f4167849284bf0cc427d8157032503461108219001a064c2828fa102b60acc57881dd04e60be42008612809301247ce83190c96190418686470c9a0cd4097811f02260034064835f07320ecc4fb825f04f20d542c58287016e0f043358a150a521b940688aec8b170fc405483e71db638ec78c858b1df9097e00689f7025e047c1cc8487024e0d6c7d08a650b7e3c4c78c841b1f9e097c6de45bf87ca0f9c59e43b380923e7432586410c8e193419a812f01920ecc023458b850a28521d9c12707e212a41c8435ba11e021422681dc809314847ce864b0c820c34323864d066a04bc089800d01920d7c4fb8049024e0f041aac5bf145d0126064800d066a3e7432686470c82192c18c853d06aa27dc0ab830d02260d7c1cc865507e219ac37283b300920d6c0b3858b09fa28021adc35b15da24e43dc8ac68b17162c0c940499f3a0c640068399066a055c064853d06aa191c4fb83f106be1e8c3a18521025e044c32a858b03260124200851580222b0a1d9c12f090e142c3b883fb03ba2a1c226857c86ab032419a812f1f3a193432386410c9600344fb839906aa049c02343558a7a0cd40ab8f9d063204bc00683f10952064c5d9840104a6361456141278caa18742f98734819300341af8399026633c4198821904421934320831b1fca27dc37581270fc20ecc6ff810d0192278c2bc8eab1cde38fc0ca8963128e25aa064c52f01920d542be851487671f841d990a1211d1bae159877e8d4f06544bd4699921624ea322c17920f1190e12188828c130e141be894a8bb710542078f168b8f3c8c78285d91e5516fe5bc8e4715b10d5e33283568b733c946e284171e3d10262038408888b1a7c22286bb0b71162e43b82528a173b3c2d586ad0c0e2a72245c6651fc5121e2f886090925119e2558192876700b41d94439830e43b2211c4111e3d10268db83dc8807312c33f825087f32eac2b38b8e876b06dc5bd8b55076a1f0a1f9ca51070a25e21daca53070a25ea143c6bf050e00c21d9c44d211d0e5e3778b6112be2dac37e8ad8868b112445e42f98b62157a175c57f0ab10b9e1f48b7a80932e747718b74808f294c5da8f9115f1008e15182ab0bea3972006c0230d4e0032011c00d004623ac41d4023801a011c121804905f2008c7e382e70662080450b42e7801a1bac023c0231f8e003419a8153077a0be47ce800d066a011c50b802304b208063588bb2801b00340118ce7001a032c10086dd0402003401181d701e604ac3cb815b18fa14145dc42098996394432784810b6217f2100c2011f2e0032100c98b001a22e410482f915f61f2c19687990fe2192c3ee8a130402008a14fc37717090826496800d8412191c7ce8023001a3fe414f821d170627ba14fc2090b8e03f407982090cca199c7cf86471f3a0cc40298023001a3fe414f83450ede102214fc6650cce3e7c321863b13de0b9c30887c8841300347f5800d03ca008c006820905ea0be4175853302c6316c8ca4209801a3fac1048397053e31aa1cbc00d1fd6003401183b5072e0b1c1d9830501de46521dac2f9072e0ecc173800d03ce008c2998d9e8413003410480231ff227ba1cbcfef001908260068023076a0e5c7ce86410c9a0cd41de8c13028e08242ed43b585ce00340f38b4c847f199c3368665007a3bdc243400d801a191c1988023047e204c333863b0cca191407e8f9f13e628d4679434585f6100c7e1423f80463f1c4f7800d1026191c1988f9d00a6199c33281dd01fa0f347cf8b87087103f601e843501fa100a006c0231f8e0ed44c2800c816f24444ab8778801b02dc07983b5001a08fc5c38345149227ba1a2c3f300a61d441a243f389163e742338b87068b26dc211423f876a003424580b7004610041a2833519160cc4326864b06360c642338a170446013c11f84010902))) (q (ReplayFast.packedGroup 6 0x265c21c4143809202a401183170cd2195464f88a312ce0f541e98c8b0886082c5a1800d0a76055c07c85bb05e609440a186ad05d2343a0a1c2d7005a10e464a85fd05f209543878f5914a503e6299853b0cb902a60118fc90092327c451802f19162d0c18b800d0152050c07c843d03ba054c0a483f103ea07ba102c37d04030dfc48a41f5883210946b18eee83df243c2cf8561040a41e20eec023193e228c0178317168602a407c843d0cd219540ee887704a103e6221800d01f2173412082350c4217c468741dd8046327c451802f16860c5c006865503da2b746878251163e10f20a1c0a90046322c64f88a3005e3f245a183170cd2003432a815711ae07b443b8403160207d421e40a980463f241f88049191635cc64f88a3005a00bc5a18317001a1954054840b00e212b408840a98cd2055c3ee86710b2a17f445484388093008c64f88a3005e322c5a18317001a195402480a91fbe198c32b8157087a094417481ed1a1d02a600680231f9201245a18d730152322c0898443193e228c01783170cd219540a1843d03ba0fec4b3865d0a06144c10080fb03de18942ff82150432285441488e284330fc472189090781085634c82150f8a238a10acd19040b0e1c19d420184a2058c17e81e883bb008c7e483f1191607740ab811103df01c425541dd8046327c451802f062e01240a1843d1f92094417e83f109561f720a1c443193e228c7e48b43001a2ff429e80f902860f4c3568d0f017e12ac58f41438b9a34b41218fe1126503e6303860b1a1d01260118c9f1146322c7e483170cd2195402480f90286259c32c8406828712a446b815709520fc4088c6b910da3ccc20a8f2e81f32ecc024c0231f92322c64f88a3062e19a432a80490cae114c1f884a912ce055c3ee40a396e2257c2ee8b0e8093008c64f8bfd1686322c0898fc9076900fe0118c9f001a228c01683170871008e024821d00461224024821d10aa2d740118fc101f1008e0248b5d0c8e382c024821d00460bc42fc85308047028c024821d19e200341cc83f113ee050c2df8bb316ba0c6432086470c9a215410e8d730caa0c8c011803f1db5008e29881110402008a088c0bf1b0204440ab8d6e807f09f4170906104f638ec77e803f03de085436886a30dae1a547a588bb1dce09646de4143801a012410e8cf116ba35cc2fa854503ba2ecc29885f513ee0fc41cc82ef02862aec1e98437095a064a100cab704a506fe1e9883482870bbc58c4127a0fe0a92051c04916ba191c70580a2816f14f47e7857913c63ca2051c049043a33c45ae831910aa00341cc8d73016e028c4fb83f1095216fc1c881550e423ada05bc04916ba17d43238c6a809301245e180b7009200341cc8655024e201c25080c90bee199c01e8ac913ee42741c94127801a35cc0248d79024e0fc4054839913ee16fc71d8b51149a022c4bb4127809235e405b850b07e200344fb8d73015201246bc835f073216fc71d801103ba00bc1df82791dfa049c10587a30dfe338c5288b53011625e2093c07713ee0e641918f9d1db60c342da803f050a07bc1aa8815042a1b447af84bb0cf902de02480b717862eca064cd791ae618747b6812703ba08642d882b2816f0124064800d016e03440248d7906be19ac37287a30e861bfc4fb8143041606fc2468b790d7e08043ec8b8e840314cc28b41bfa16628b20a1cf9d061a2ed457c8e4714a503466b9861d0b56049c10c82b2819314ec22940b78192198c5d980c91ae602a40248d79001a0d7c05b84530f461bfc4fb839907e216fc71d80d1041604366718bb481a334ac32a8f9d1db6193432082051dfa0a1452940c9809235e400685210a6614ec064835f01a219ac3728af914a63f4c59a40b78092032444384531ae619541f881bf043204341008331023e355405b81dd01763e1c25685a502a6050a100c64d06360d6a086c20b001a35cc054804906be0e6409789f704020cc4326810d04be1904127425f87ce38ec73586a71d4d080610584450c521e8c3a1811315c62dea0dfc00d0192114c024888706be35cc19a8f9d0226047c326864106b61e8c3a181bf13ee093c1f384db040220e2127c00d13ee19ac372800d20f2080456788c30e4e2dac0b7895e840341e468c85610bfe2a54435840103b906fe1f8839913ee0802064c00d009214ec29b852106be0324105812f888a16fc3148d3116f5032600680490a7614dc299852106be35cc19a8f9d0226047c326835b0b7e0e5a024c049019204bc0c5cfdf0bee18ec3c3412f9ae6003402480c9025e114c2448219031632a40df412f809200340648fc10a6a04bc10c8221031606fe1af850d0c8904be0248fc1066a3e7407cc157063204ba064c0490cc601247ef86570c7a18fc29a81bf0442086406483f101f225240088ac305d610220dfcd35009104be1298d83049d03e602480f9024e086411082cf0c3a3f7c31e8486824f199419a8f9d025e1934320864b024d03e607c8663009103e602480f91a6a086411087ab158503e6024853501f203241f8800d0caa07b40df8fc1080e12a41cc819302a2090c2ed8894837f03e400d80490caa03240f6802d0a6a3e74326835b0af200341cc83f102f23b7c2bc85b702f23c6a07cc049001a3f0428640d196f22d4c88a8b8e816f00b4014844d037e423a024c0490442) (q (ReplayFast.packedGroup 6 0x3262d58cc70bd6172a01fc4770bf9008e068803e803f2474241400f8046003c518801f062e22e401140a99cf20cfc758401f8046003c00f8d471a4d007e064801f001e008c32a80f91ff2048c2678c95080e050c42a83310bfa19042238fc50aae02a42cb847c828704ac011412381f2003c011812b0a7602c207cc01f1765032601188b9003e003c011864b0882349c00d909f025624b40ec80c903660c2c052804503b9007e01191090046007c45c40d186ee0df4563401f801a0e640078fc101f2008c326831b213e04ac4968d4703b2349c0d981ad195a056c0af8243008a220c0688203003e0f2c4fb8ff50aae16545da8af914a6095c77e84211e0503e6011865501f219a464f83170886322c693822102462fe207cc0231172196c00780230c9a03e459389970aee349c1e98a9481f304ac29980b0801f008c884800e816f0604267844d0ab9003e011800f028500fe5078373143d003e01f800f037e02dc5ae8ac10de232ea05bc023007e03e400781bf03260f2c05b81ee832700bc13c800d0732215c07c89f7032607040f7c20515e5064e7e7853d1e32064c78241bf8be216c40f7849316ba06fc65d4205949a3e445d8419387ce064a0f7c01b005a00bc47985f1143a09cc53a80bf137100fe011803f01f22eca0c9cb791b262b6201fc00f007e008c4798fc1016e007c1e58a0b008d02de41a88b8807f02dc01f84071f8e2eca05bc03f0796008c42b840109523f04024c53d072100fe0118049001a0e6401f803d0326195405b41dd817e08f20c9c03f004602a445c41058c7e18f41ee40b787e204e442a8342815319346cb403f801e0f6c01f40498036003c2d88049092617d417c85eb005e09cc01180bf014a29d4128810502b24432024c00f0b6200fe01f8c05079a12a400683990a1a176c78984211e3900fe1e683d90046215c25488d7022214f40ab88b9213e1904024400f801a0e64011800f003e00f401f87f71a4e0f2c42b8193130a00341ea83990c1e10047e089f7016d00fe01181430046003c00f802f07960f5c5f98857007e07740f786631fbe190432b8331015218520f7c02f1c362b0400689f7005e386c1ea83cb00360e642df8f151dfa02dc2008e810c2a12ac05282c91e2e38ec786845b0502289a0eed09f090d00fe007803f1f823f1c203403f8046003c1e5885707aa007c0068399007e183c4fb8401016f367405b403f804604ac00d909f001e42fc1e58857176600a4200860d0a7a32b40ea8b6c803f02141e98d26801f00341cc803f001e00f44c2801e83571a7c3778d310d76134a0c9c5f31662282c69380a38b62080c1a2401f804600fc32a83570c1e22e4320864b1eb9003e01f80a30316008c0428d27005e007c01f80a31582003422483cd10ae111c016839913ee22e4095830d12b20d5400783e70bb63c4a051c023010a349c2248447005a184416980a30d3631aa051c4750256256201fc0a3004622e4326864b007e1e6c0c9403f801a008c051803f073222e4325909f0c9a04ac01e865503260fc43c28f8d1a420eac656812f04a2056c16981d483270f740a1c0111a4d00fe011803f020b12a43cd8110807f008c496812b213e22e4051803f07e21e147c68d21195a0414097c04516290416082815b110608d40ea403f8c9619341ee803f1a4e1104307403f90ae00fa082c61305a6330a051c023014603e6095872a8147008c09580851a4e0f34051811109561ccc03881648147008c0428d27079a215c29e800d004622e4320812b213e021469383cd07b2006c1cc89f70092064c65e873303650126022815902a206ac821851e807f12a432188d6804700340118c9f062e2d0c7e488a3191600b40898049025e028c01f8a050872265c2038fc101f22dec2928b9081f32dec38783c0807f028c0118c9f11460c5c3348655007e33a42bf403f8046327c45180a307aa04bc2ab803e814704bc0248023193e228c0168317001a028c50281dd028a03e408280c50286198c5d982350b99050e3b5806306d1041603881e302c503e602480a3025e008c64f88a3001a00b418b8439099e155c6458fc9168619a46b986550b2a0d5c68780bf014212045bb80f9046a173411a80a985922c02051c12f0046327c451800d014600b418b8439099e3672051c023193e19546b98c8b114600bc082802d062e19a4481812f0092044c7e48b43001a02a431e865915d60f7c0a18157029214742b080a3142a254c47140a38146243c3774143801a35cc0118b43193e228c02480a9191600bc082812f005a0c5c0a184390aae14440b18af10fbe217c3fc8d0e828704bc0118c9f114600346b98b43009202a4645802f020a00b418b84ff0aae10e2097c0490046327c451802d062e003422384388153327c645802f020a0c5c33486550e8e193c2d88d0f017e19c405085f709620822024c04900462d0c64f88a3005a3f2418b8669001a195405483d307aa259c0a18663025e07bc32e82f30d5a16fc18b84430e3e32b41f8820b03ea2b3c6978205042b1a7c35d8ce283eb3a4c19f8ef283df0c5c0ee412f80463f2402480a90286198c18b86690caa327c451896707aa0f4c1f88443041600b46458b431ae600340ee865d05e607bc07d807102a612b42df812f159e10ac78883af1d8504be387812e83df197c712825083bb) (ReplayFast.packedGroup 6 0x23d419d8133149e35643a7806b208e284401d8edd1e321a343aa85b8815f07d40fb8237045227ec0fa832303ee3bac75e80af0676293c112825a815f41d44b98edd04fa02bc50840c3828e030a0fec1f503ee07f212dc1f5120227dc6ac422983ea2f4c2218c8b00a608a47d78292845307d464581f70452232c11bc147067508a664589b5044a07d40fb833a844b32a440241fd82920cea0fac2250732322c08f83171172110c029839b0cd240740fa8149028e41ac73384c9120632a44f541f58732089422181f503fa23344f4845713dd07f61128399062e1f5464587d1088607d416a805303ee08a461c81fd14fe27a20fac399044a3f2433481f7203a201c16f83f103e90896331868283ef198c6c786830c1e2f4c4fd822518fe07dc838824301820b4c6e2823704463ecc56189ed005a171c56683d308463c6211bcd8f0d06183c5e989fb044a1fc47878f0513120a0471e804f04b50896341892d1b1e183c5e989fb0c2a28a43098237017e262415182b9044a0cd2309c7e70032184a30acf770d11184e0178bbc8c1f0e6480084428af72dbc2bd8b0913862dc42ddcfc10b7515ee1a38a83001e270a2a1c3bd07720b1c18244cb956a0dd457c436586ca296223ac723141a1bda238c28905c106360c6857b1021119e3e68ab482ef05dc59783db801e27aa0bbcbb3170605da1c2c38f00b105de526817712ee0e141ed8ba708ce2ecc2388b510efa2bcc1b88fd116b22e72238c3db174e127c1f28a4d02ee21344bb44678c1e05dc265830f064625dc52683850a8622fa1edca4d02ee25dc1c2800d155e0c3c2a183db11ba066a1edc4cb117d05de0bb81df13d615e41de43158aca2b4c18a873c82ef0f6c5ba8a4d001a2abc1c08177174e150c82b846687b711c40bbc00d149a0f6c5578381174e23743098fd115e63d340bb8b9d167215941c3873d0bfe23cc23a826c8c2716f41c7805920f22e345ce856108b90f6e5268bb100262bcc1ed860f801a2aba080c1df044e32c4080460d87ce2c121ecc3d917be0b5450d46098a4e2cfa072c00f01ca211a300c3170fa113c627886608bd7436c54b45e994e225a461289288bbb01ec44045799a9e2bea078c1cd00fe03c225fc53f0af108fe2278a0281fb12fc82e8928815b006c11f80fd003600b4017843314ca21bc056423f8cd21d8c03980e9200608fa2d6c2d71fd5115e2d682230436195c32a86691faa0c5c30084570c9d176e29d85528b8312f42b689408b77198c61d81591a6d16c64da838b134d165e15b858b83f208b400790508a8b0d041b543c998d2192c05c43b38c560ecc1e44531896a14943b243598c720dba146c21106220dd412b8ce30eda1ddc84486df051a0d62278c7ad09e1148e0078d8f0fa20b445e944ab817e12aa28fc873137a272c88a89d68a3b003c4f7444587c6111228bc56718dd121e2438e6514bd14560738a8e8a272e6c33b40a7a13a029c6ff82528a23013c3ef450d8a4e2b9a284c2851df1140e532848289ff026c4f690971395026e4da837f1201007e2fc8c1b03b2027c250809b003e263a27dc1190cd61e8c371874307ce0c92274c7b721a9137e4bc811916f1132e5ba811912ed12fe82e8a72891b04644e5444f945e046448a43db84ae0c441c08e4717020f6a1d6c1c920a50e8e291844f07460eb2245c567066e274c83c448987ce06aa243c37306ea29c2242c13708d2139a240c525211911f623e8a0306ee297a23ec38106ea283a23ac1d70135012625483f10091119e29481aa88a710fc3d08484889f159c883833688932c3c1bd8a8a888f2cd41bd8ab4888b127c7d54441955242ac545443d9b162eb221cc0ef018910de0ec812d19921422205c08300fe0a9a204c66519e9100e1cb89ea880304a401841a38be619947b381a287f70bb47cb409b8252026a0d1c44b034505de332844b1e6206040bb417182e20d02136c26d15650f762bb832c87b708447ac43d984d61f42136c27104d90f5e25984e287ab19942fd8f6d0ce218e41ea42f385e60e0c179838112190f561358bdf19820d0212fc25f1d9d0d5618b8c69105e0d521e1c78b1a7907fe2b681fe876b0fa426d43b384aa3d121d5c5f11ef10e5e2d585c0872317c45d443798422022c710435b86b624ca1afc2d104910d6e07484ac80d31314034435786fe1ee213dc27b0ee50d4612a908683ff12f41a8404d927a07fc0268017003632641aa864b030e31a21aac44f01710d163298282868728d41a083b6865b14cc845415d825a14dc0ae43158bfe2f9a185ccfd19461efc1e68c3085f314dc5a08cfd0b0104be0ab812e85e727e41c2891e85df0e0c34742eb81ce2a3c0398537026213a2173c15301b50b8634b88ba83ff24f402881fe83d7078c0f542cf828a0582152cb3d011628ba143c5c113dd09ee00786550f1109e62978c8684e70134646425f801e40da12ccb03166610ec591424f856e42fa11ec1670629088600786f8843b23ec1bc89a0843328dc0458b468407080c4a58379158d082613588ac840b0b9c5aa419191ce1f94434881b1116137c463400383223a0c001420386fe0dcc49c404d927a01340ff41ef802a07ba100c1eb0bd107be01483f7166107761218160837f17cc2454193878612fa0a1c609143e1824100412389c2303c3af40f99d3a35f2068cbcb0fa1))))) (q (q (q (ReplayFast.packedGroup 6 0x1f653e89290116280a03bc65115a901d603e807700ea01f41a3887a80fb3f040b9407b8dca13a203cc1a915c901d604b8bc3055e01d44728bc10f061e0437283650126219c5e7889c80eb01d403bc841001e1fea03ac323100201d440c8c9100ee01ec32a866f0ca6210444e80930de6421a03ac0750fc601dc03d83450bea2274049871706ca219c149826b00f2325432a8359182221040c1813d0232311203cc8890fc601e403e8077118a2b843ae86c70c0a21041aa82730b4e082c1f48852812701d43f1807900fa01dc36286d50c0a2b844208cb9118901d603a807900f602dc0f3800d1082024c4728367018717d413581708127003442081e7016e025c0ef85d517821e0c372882310ce19a41ca88ed1dca17e417a863901860a5404985a101e2188a0f3c819016e025c03a807700f61fec0078841210e1bb4844882310ce079c1a040b798c6025e05b8389012e0f4c433807d00f223141cd889d15c21b543da8b39070e0ecc420910920da091c64543b380fa01e405b8389012e23141cd889d15c21b543da83b316720e1c3ae86c700ee18143f181d707aa2fac47643d5903201e41c090fe87a701f403c80b70712025c462839b113a2b843ae86e506cb208c1b243b3816e0e2404b856511890e6e05b8389012e03cc42088c500f201f42a4875307361f8c1c18fd0873702dc1c4809701e62104462807900fa15243ae86e51046219c4c388ec812f00344008097105a198c29c888f1f8e228432886cf0e2e208c45a8850812f198c29c88011f8e19441cd875d0dca025c41188b50765025e1cd87570e8620ac41384bd012d0ece1cd87570e86447c424439b80f201f45708f4111190e2605b88d111660e247e388a48713198c03c807d0a9a1d5c3a185390fb215ea05bc0b70ca23254157c00d100102de0068841016e2394157886710461c543648bc0855f02dc00682af0fc6004c0c0804f03b623b44388d38816f003415787e3071202dc0d1880111da060403a807900fa01dc03d88b50c72323c64e8c010a8a2f5c07080e30c450e26006884110ce208c1ba8710855f0abc1b2c00d10810abe1c182af103219ac36f8364855f0e24157889c871301e403b8f4e855f0abc4764367a146219a1b2c07700f6421a0facf6903e90b2e542800f13890a8e18b85228477003c55a4225862e0f62104c5f721ad07d6041808501823962098c6691049046e7c680db026625a444882cb12321a84365849f07ca118421980db02663e344b4889105962464597865b093e1e8c7dc8683024204c4089823b0982194c08d86671d8e3dec6a88c211aaa236c57a8561044a0c342f48baf0545046e06d813305963e34297811b041207d459742098172192c104411b9232224424f896902361a8436583e508c107d632d84c10ca60e6401e81f509c10b2e06d81330a56225c43186531b0e179213cc9551606072c5a7423b9f1a2adc29782791f1a2adc11d813311220b2c61683cb0a5e384a165c52f0a561efc48c857d0516159424f82cb1e7909e62098278865f0bc4341430b936a24040e589e6860729e409d42f989861602165c2cb084e107c6ee42cb9e6a10b46e742b98a4a1f0212dcd5f168230cc2c0825b20aa0c2a0f1c1e309463862158c00f13ad009602b827a802f05140158025002e3402153c5f90f9d0a962938ad0834f159433d40cb853a002c4cc81a711fe0e0c06589e513de3f1c4ea848b13de032c4f28fc70a4e27520d3c1a70226002c4cc80cb13ca2f8c4f7812d1a963f1c4e4838718bd069e4f78821034e27ba14ec00b17c626620d3cfc713aa272406589e5001626640d388ff02322f1c3a08767027226cc29485670b1a416a0d3c9c91f8e275432880cb0016279422286cf1376178c4bf86a08273002c4cc83a117c5002e09c81130266272406589e50a5200344d9800b11fe0dfc1e0413993de032c4f2800d1366002c47f837f066a0cc410586411fca27242948488801727bc005813906621934898400b801a26cc4f79109134a0e2409580cb13ca272429481a70392002c29a892b13a9069e0d681b30ec6069c81885351959039654d80e485270d141ea426781da1aaa12dcd5f05f1032e5e189ee8113032c044425987160eca11bc40313dd08c65518fc1155108a68898992844b281c1b342198a3a218a100caed1f822ba20fec21912c507465508a9703a229f20facdfd1859074676885c2823b0a940458f6e8237096414588910876237a07bc66918d503ae03e849108e903961a0836881bf19c431c836881870a9c0d7826706c902363448e9b076d013e132839506d9002e07280af03ea39b40fb8eeb04520c8c6e2800b006e05846928a4f1d5201e407b808d009e3c3c19786930d2a074408e80c3066a0cc414b82231e0a285c1df8f3a81871f7c28880511dba3c641f08d06809f0c8c04680eb03d2013c1818a6920ea1f7c1658333002e17dc32581450402037a046ce6d1d5203dc01b8e3d1ad63592027c27d066a41d471e8d6b0119002e057818f04520c8c0fa81f713f63bac7368037009e3c3c158832f0d261a5436b81d10236002c118404f815e07dc0fa822913f63bac19a8ceb1e0a013c71e88bb0d261b5c7a5404f866a013c14e8980815f04ac0fa822913f602bc0fe8dc4815f07d40fb822913f63bac0578f0f0562034c06188cb1d7a) (ReplayFast.packedGroup 6 0x2a9c5ee8fbf036509060978033027506663288653114e13ac7e741698066051c1de412f833205a401982490ca609040978bdd01de2fa44e383cb082a2f82097c0ef025e0906077842f058603bc21784170ca605a40cc80330796271c12441998ca227ba0b4c0e701de00cc0b48bd5085e346a0b4c19901de194c216841d085e354c6a087510b8a0fc44a780571ada1164613816919a50666077865317d210b420a8bdd17c20fc44a787510b8a11645db805717ea2f240b4c2b50f2103ee2e28da517e503be32886550156218a073c651176502ae0198feb136101ae32886530caa03c202ec033099900e632886530caa1f1c1f4889080670ba4008803900d60b2405587a100662f7438d842c80670a1c055805d00660bb4035861b07c1017607d80ab07fa00e402e90070b6e334a02ec2e901561e8402e842b084235146728151016f0cfc63a40ab80ba0c14143405d850e01ac01c801105d226bc1228be1082a01745f4406b80d619440bb406b807218d431886510caa172c0fd806b015627bc53c81691cfe2f22055c0e700e6006c055406b8cde0ba401c86510ca609141208bc900d6114c050c3f10b7e2f72035c039129e028201cc03901de004457a403983320ba4337843f00d6114c4a7847f1f0e021c0778655039e00e2035c65307e201ac05b8e25085e0b0e2168d40816f194c21880ef05d202dc328865514f20bec17e90af145e445451b40ef83320ba431a8631058603bc7c38407005e0f4c256861b0d12172a1e9c19905d2194421f86530f4210c4207853d0d6a27ba161c2e9033210fc33782c307d6114a161c2c3016e19444f78a7914450b0e32882c314f227ba161c6530ca211641f8865502d20b0c0438e7f08bd0bf605b8651144d066608e865307e2116405b842f083a354c23c82e1183d047603583fe816f0ba431a86310ca6195413e80b7039e05a407d89c704822cdc0c483fe816f09f4174811d03320bf405b83d30f4200e45e480a18b6e2f7201cc2e907a63e1c00d84070f4200e4214865305d21944218840f0a7a166c2ca80ef183a32cc6a480a1148a06ec0c788b70805103e2148d44807300ec01c8cca87a702dc1e9875b07ff0ffc8108be087ff103c20e8bdc87a7307c20e8bb6816f18d43188651048a02dc019c24501de004417486350c6219bc7c3843f080e00bc2e582c90c3600cc35b8fef108a0d0453a42fd8332047413e82e90cde0bf41e983ff023a0bf413e841317d2105e20e8d5287ff04740cc82fd04fa0ffc49b841381c20ba4337843f129e11fc81980a487ff0ba433783d3808a0f4c21f83eb929e11fa1e9c245060b18d43188651016f19542e780b717650bf617486530cde309c2108c1d07e2114c2418c1f079a105c1fb804b176d066608e827d03320b0e32886551cfe3024669876307d5066613e82e90c6a18c43288655033227bc30d81fb0b9639fc3d08aa505f9066632889ea823b09f43288413058604740cc80ef08ae0c1430d81fb13d5066613e8413023a0ba431a86310ca227bc4f5861f189619fc1ff411d8826021c13e82e90ca619bc0cc8423084a114c1f8811d085a0f4c5ee442d885204be2108be8823b194c174866f010e09f420981990846109422983f1087e19442df827d0ca2194c32a8d411a7e10ac22d8d45025e055c4aa811d189d1096329866f1aa610842178d3b085a2f82211c2e90c6a18c4328865308ae108c69d8429084a2f846ab82450a7a173c5d9898f0b7d115e16180110e35066620e80870ca619bc2078415033235045f4842d87e20d34430804b0a05066620c840f07fa021c17486350c621944329865508462f746658d45048a14f40ab859b0b9e313c0d98cb303324192211c2c3002218d4329866f07e22184235827500ba124a209c08705d218d431886510ca619bc20983f108a6108c20e842d0a2a0914222c5cf02ed10b65e882851791104e04382e90cde104c2168453081e108a216c6510ca616fa211cccd050a33fa209cccb050a33ea1ecce7f19a90f5632889e285d30ba414382fb1fb60ba414382ed0ca20bec20983d90caa0f9c5298bad0a522ad433a838103550a1e328865513363ed41ea863507ce27bc1438a7913da262473f85a907021da2209c2e90c722a6c3eb8abe85fb2f242148cca85d340741f082e905fa30d2206c6510caa245a201cd850c6a18c4077805d14720c1a1f0c6550ca2218a1ecc533192d0f563288bb30ca20f5417d89ea87ab194432a8b2e87a710bc6a0405580aa1d42056c131015a45a20f5ce1903d61e92172c2e512990ece041808511790c7618e850e856f0adc116439b92f619d426c438988fa004c07e43678af23e5a14cc1c505310d9629385ec86b714a45b5434593a20d14589800f068e2a421a2c34512c2075c1de89d105f62e2a1a2c35516b60d145488119070605dc1acc6630a420f021aacc5d02ed0d1600789d084c32c2c130800f135109867e087c6804b194c7c58025081a139203ac07504c10bd603a848e855f01d4802429980ea331214ac0750d0d0a4e03a868084e7079429b835b1865091e63f8fac8437088c5de821b1585088e1118cf883cf22ac7f2407b80f61e4a0d4c9d30b21060e187873682e70a041448ecc82e30a642c5413d891a266a078c3e70f8d02de17d8b2e812f3cdc7de8a35094e2b5a049c09f160d)) (q (ReplayFast.packedGroup 6 0x1743a8851b0bd6031429282d306750186000806102a200e432886550ca600cc7f587c700aa1a0c03881cd018a0b4c6334061807201840ec81ad0ca2195432980331fd61f1c02a80010d0601c4319866f0b3e057c0e68cad020e018c2bb80df1fe9018601c86510caa194c0198feb0f8e0154000868300e201bc3188637011e1d440308159029a146c2f5852519020cf40e68d3280c3194c00086550ca200cc01c8feb0d061f1c02a807100c22a9c65581cd01423432030c65300021954328803300723fac341806f011e0fdc1df834d15261d443e3806b0b06311c61e8c5101ae0ebc0308a7112960c3c04885210a66054408185eb186e084c10781411da61a9414a40918832315a047c0390ca2195432980331fd61f1c02a80010d0601c40358d11011e32cc1d78aa7189e05240e6805c811f00040ac815301210156329866f03de351c3c286188073000401986350c721944329866f0caa18dc01c815702b20ef44318055164e2a6c3f681ef0ee231cc0c840558ca6194401c853d0002054402a902d0ac219540198159077a2464431868300e201bc0358521039a01741fb83cd016e023c63640b78caa194443180a110f2023c63b8c7118f603ac63040a1874e0ebc657408f806619bc19e857480bb31d419e8d2880ab00cc000803902b20ef40358151006e03ec05b8ce48073000401986510ca6195401c807100aa246c817808e80ab000401c807100aa01fc047806b00ba35143ad894f1ad210546ab408f8066368202ec6510ca619540358d4507e2218c23c830280ab00cc000803900de18d431886510ca619bc61580550556090c02e806b1a8a1d44222405d806619bc2058001007201c46d040558066347c00086510caa015466a82891406103419483bd02a6315a02ac6530caa073c11683f7004e3514210806b00ba35a201cc00100661944329866f0caa1d8c80782ab147a0f6201bc0010ca63ffa000c037086200dc09786510ca619541208001177e00e42508199177605a448d40398ca2194c0504001848204fc01b852102c6000401986510ca619bc32a859904ce3f3c48d81ef126a09241db4037806e2fb401c83ff006e2fb40008653069a01545df85010289015601b86530cde0fc40f78bed00722f84030803317aa04bc313862108d611e42528be5176e073424880cd17b2070c15740378066194c01b84290072347c6a283f1129e0f2c22c8c2b138e11c466a4039800204bc01980390b2a04ea01cc6510ca613f429e40378ca600dc1f8811c806f047422c80330ca6195420e8d13048211e460f82e104fa0a2426b8ccc80030004120812f006619bc7e6803700ba188201bc6510caa194c3e38055000200e404783f1006e053c0a380919a8a313c036c525114d00de0198d111a9219443298655196606ec1d78037189e052c2cf891b1a8900de32a86510ca600dc036818f154d023e097824100aa000401c80330ca2194c32a86370942246c0478d231a22347c0a5834d08d611e40a785571a2e06cc14581870a82324a047c6530ca21954120812f0942246c2528055000200e4047809101fe052c6a28d71197e11e454981bb075e30ac0c787388123090402a80010caa04bc01c84a50942194c328891b011e3f340b2853d0a0a31040488037006a11e46274091855a0af420e8cb4811f034c22c814f028e351462b81e908f200dc820818f011e30aa01cc06b00763f3401983a1077a07840a7803901220ab482f40398066109c68f400180aa090401986310c6e00e428c8001007614cc632806b07420edc1de81e1018a0ab4168809118da0cfc66e409181a61d82000c24100aa18c431b80390a3240b404884eb006603b40008d1081db194c07683f08003034c63a81c5067e339407d8d4d056a126c14c800100e903b60978241094a00e431886370a3240b42998c650066194432986550796271c23583cf04a6155c0ad868303ae0d0c08440918066194c691809108b210a46a4894f0796271c617847119ad0246019865307e2125c0488d4880730154120812f007203b46b880f11ab61944329853d082212841f88d4881e3194432987a10a7a352425085be81db00e402a841b1ab61e842138d4880730154076803901e2106c63b40f18f42109c63a403981da0154120812f0ca2194c64080390a7a104425083f118e903b6120812f006619bc07684ef09e600e46ab833f19de26bc31040398ca2194c29e80330ca2194c31b84a11fd6166c1f880391a763444659843f075e155c42e40ed81da00cc32886530caa18dc2f589d7205e24141db83bd07aa14f42ac81610682260a076c0331fd6194432a85ea80ab18c432886530caa18dc5f88245177e01545f6851909de3f3c2cf81e50bd501561208055025e00cc32886530a7a12842cd83f117ba02461de803880ab09145f88241205a14cc2758bbf038a1944329865518ca01545e281550e662eec22c8a630d6641f40488bdd01e203b401983b7018a0926168833f179902460198bd50ca6253c1e589c7176e02445e4405580662f5432981c9075e0ef40ad826107ce01545ee424597e209043288655048a2fb412484eb114e2eec0b48147178a167c2c38918849309045f88249100a2eea124c24517da044c45382cf09da00b47c38be0848b00cc0a5814f077a195432886530f8e00cc38c8bbb07ce) (q (ReplayFast.packedGroup 6 0xc445d5866b1fa21b8c19584df06e204ba048c091175629440a78af706ee04542de8b8e8123054404885c2822b053c08a8a5115ee0ddc83c829f0ac22da44ab414f82a62eac4f688e70336053c7f5415382be054c2c1801307e6137c4924153861e054c2c1801307e6294433586e301b6044c7f9415f82a2170a0a9c58307f2004c1f989ed20f20e1c7e18bb482a3003c4f6414f801e0bec55a82ed14a608440a78b7b070205442a984fb12f5054600782fb156a0bb45298211029e2dec29083e7021a1dd436688cf003e25ea0a7c00f05da0e2417d8ab50f461bfc5bd814f02a219d4244415189aa2854108810c829f1e8c3a18fb905da0f0450a83e704220c920a6c4c3006d01962cb8064828b326401b414181be179209fc189087e1ab209dcf49094207aa08bc09f036217ec03b90cf05b903c607880368203155c01b40e7a09e00da071c23b0539037e7cb81d705c619a47b840399abe0fec01c82df1abe00e41f8800d07f6176c4f780e502021d8c202401f83b2024400f8bef194227ba00fc3230122218c07280b5022e007c8db81308123024419180df0a4214dc299802101ce04e452080e282730d9c06540e38f8e17ac1f385310d5e22440d1803681bf0c8c2a98a41016302c40ec81b302ca011406f80948163154c09687c7016200dc10385eb0a4a14c401081a3112102c62a9812d0f8e044c3d187430c19024619181390aa21f1c23e81d913ee0e6405883e7012219b409d853301c504ee19180c710c5038e2f584b50a421d94448409180ee02440988cb71a5502c609c83990aa207642d2859f01c603c403b809101623b2c09840e38272076409d85771c0e02c4071847b0252029209dc7c70bd614941f38cdf1e3104e60ef82f6825f2d6401b411d9ec6175c39e41178bf203c208ac38f15ed024e00c80928213041c7e08344820f0ac42f540018002213a07fc00108d903ee000828281e3000464a40ef800221fa076c001131903ae0008a5c81cf000451040e580023b9206fc00108dd035e00085e2819b00042d140c78002201a05bc001120502d600081ec815700046fe40a180023d4a049c0010f4d02460008a7a811f000456a408d800222d2044c0011f1501de000867080e30004327406f8b6a25ba036c26f01c9018e54d811480bb0004020827a807300040ef80931ea642045b1403780020174031806d006e01bc24e819716362c8424f8aff0bee22d455e808914ce3d542de803880df0174031806d17863f1c62e8b1b16221b9c130406380c601c4037805d011a16ec4ec849f00ed02364ff805c80ef01744e08fc70dce2732038c05d0bb600da037c05d006e176c037803703ae0bda037c00100ba00dc2f18fc1169101b6036813900ba01bc84c806f074200dc3348665026201c41d482f1031a46da038c3a100ba01bc056909880df01741a3803700da01bc7d889cd00e20e8c4e0407180ba00dc4c889d9011214ec406406f9f8e0172036c05d068e003c5e18c5d1f8e08c454083a31519018e62e805d9746017401b828b219a277a02ac0010e5d00de02a803680733f1c5884037806e00e41454061800213da01bc0551746018402a803700c625ac5b5830f023201b45cb806f147e0d6c1f388cf0206277c3a4820b018e1b1c1d6822680df04645ca406d80aa0c3c4b58b6b02320f9c4ef817705f60eac5d08737163a28fa035c3e91a0a0ed2031c0611706015451f8211061e00dc4ef869f0f461aec7dc832b0226018c5d08067872205da031c5a919c63d7c1ef84b309cd018601c8aa100ab00e43618c5d00aa3f045b24055806e0f9c02a86630a420464377405d801e277a01cc00f13be003c7e089da8017003c0054037807200dc00789ab06fe23e201cc00d006f01741c18a9f00ba0e0c5508039006e01dc179405d92d601567e0896480730dd44ee403792620e0c52b40338b6600ac138831d016a061a000c039000200cc32886530cde00dc311805d00aa012c3a881fb1765017601b80610a420004019841f00d60ef486581530332314a02ac039006619bc01b86230ca219540338feb10c500de03080010ca2194c32a80e900c600dc037891b00d61f1c0368055189e052463a805d018a0cfc1688ce480df00e4019866f0c4202aa031c0610a42000401986310ca2194c31b806300de01ac1de8feb2011018e0008039006618d431886510cde018c12185cb2095018e031806108323332037c061083234ea033c061000200cc32886530caa066448d8117189d018e030803900661944329866f0caa0fc454c82ab115e3fac104886280c300e4019866f0c42018400081510072000431a86310ca2019a030c039000218d4318865100c2018c033cbb30b92172c01b82431a8a16dc66a4063807200cc0f9406180c200e40fd80330cde1884073406180c21e3c65384fd1f0e00bc0148039000218c4601824300ce1d8c03140678fe60002030c039006619bc31080ef00c1018e33780330556194432a86831f6a39fc046806680c300e400080330ca219bc32a862300c205641de886280c3018401c80330cde188c31886370a3216746b88d5702f210fc2ab406180720ff481681fb00c232046b884f3068901861fe902d0002194432988d90a7900e600086550ca200cc01c8feb0d0601c403786530f8e01ac318863700aa01840ab8149039a) (ReplayFast.packedGroup 6 0xd5432d8091001e0fd400086b1204a3bda037c66909820d540088e1707ea02dc0e086170139014601580510d1a02440078355093a0f7c3d0880f00de129c70b878b14ca1ab408a80ab011e026c0f58da9046a342a055c6ad022a003c0af818501f202ac0f5406f86aa02443d0880f00560144346800f093a0f7c255857f00de057c1cf8e170f16299419081850d5a04041e28115015716a4007809b02ea1da2037c02b0afe0d5404887a1101e0144346849d001e0f7c70b878b14ca1ab408a8101013601bc5c1896880df045434f809b0d762e0c067402b80a20244007835507be11ac25086ad022a16a401587a1101e15fc08080ab12d21da43d18109097a01bc00e8a7081570d5423b84a5185100ae1aa83ed0122004401582330da500ae00883550cb60fb40158cd10c163102015c01100561b4a028c09106aa02ac00d83ef026e07c40288b991286142c0c090f280a3024405581f100a204dc1aa80110d5a3e343d08131046a02b40098a61036504c62e6861b180d02b6055804b06aa02448668f8d0f421ab408a81f100ae003c098863f0c92172430d825281570044048800f06aa02b411a8233098e02ac31d8641033a0f34356811501ca09d486687d1026316a40b0830f158a1bd2055cf8d06aa02440568235001e00443d0819d01560f442e440ab8c0e185c5cc8bcf015604c477b869101be1d6c536419d98820fd2056c0ad1f1a1e82056c3550b9a182c30b90a500ed026e2d480fd0ed21a7c0a086bd222d02461aa849d00220f7c048809b137a067405686dd131221341108900833b0244341409b936a0f7c1f6846b09420fbc35689e7022a1a0c50b838d0136082c671876d1e9a238459c856101c5026e4f38c0b0886026c2f7810e8327085408a40919706003473f83df170626244cd83810ed216a405a8090832318bc25840d9829a138a03ec1d1056630540f54003803a29c407880d903222ad424e8a0301fa24a425084a714fa01f483383e50fde1cec36381a1033a044c0b3819307e20794001419382ce210c7ad80e7152e05bc2b68a5f068238fa0c8c01d067229c206cc1c90b4203c406c807d14fa03f424e83e51095038e0a6810081b307247e58ab4803b038c07880fd003a036403e8a7d03920f94425849d0b41038e0788a0301b229f449480fd0cd61a7c35e86c70d1e1ebc03e819d02ce23841f28899086615040f640d9803a03c407e8ab51f960724347871d0f5e0e347c283b10bfe0b5c10440878e4e297a00ec3a101e2280c07e89290462072c00e8a5f01b206443de866b1fa20d5c3b386c70ea6044c5cf808701c6064c2b28ca51aba1f4c29083d71515064e2fb82310326040424181f50b25064e0e8819e832324a411880f1140603f44918a7c82d707440f640d982ce007452f80d902d607b40e8819f156905ae11880f1140624a43de82c081b303c450189290462072c3de80fd0d3e1af43b3816714fa01f406c849f1efd036611880e701b2070c0f0843317b5036611880f101fa2a5c2208336803b24a411881cb074203c450180fd107a0d2c5a287a30cd61ebc37f86c70dca0e2c115801d152e218c16c8f47062619e47c290c71fa62954140825d0ad215ac2ee816702d617c40c88259034229f47af84d30aca070c0f08433032603620fac1c3029a11020f9c53f0b0107be29f857c806f156401b41ed8ab600da0f5c55d006d078622a803683a3112c01b41cf889a00da0e6c577006d06060c08036838f133c01b41c589a200da0e1c4c9006d06ee3338036815f003c057406d817e01b20d1c65b038d06662fa81f482bf057c265415d8ffe0572078cab5011e2ad452f85f902ee03c455a81a3170629c41c58947152e06642ff8ab5170617e403b81c11412292a0d1c08f02bd066655a8b8314e2023c52f8487071634620c8c5610aca159c01b845d152d0636381818994fa0c3c1c18ff2830f061c53e41738a6e308a0a9c15302e638bc13f8e3682e705cc2844187801e26f20bfc5fb09422ae20b4c9150396287a039c16901d212740398fc71fbe198c32081570a761ea4199897d04520a940844179860209da039c0730cc6056417b40738cc603a4039801502b205b61a083b882d32e0c2fc808d01d212740398fc7002a006c331853b043608a44fd8365021105961a38ac682c3297c501826314e1057e2438b8308f9054e7668e2305023b520a8c3471295050653e8211144d04b65c1811a822f15ec2248058821f269c2de89d6819f0454059806112d21a8436d811b0b52033c3fa8561020e043c4aa8b4f0c122c0a087c5f907ca338c105832f0555033e4b486a10daa278c0e8810702da00da059c987021e027c0678141090e27dc3418919025a045c0f8821700b206c4059817f006d043e7c68141021e121c0a88b29158e16f4084415182823e342f58141090e0d1c0a9410f828222440878f8d022a16a40af8151068e2a5a0a8c115006e278c25e843b1eca25041bd830d02a1043e7c6814116062ca4084811507ca043c01b815f8986060417241538462297c2b38b0c82a300dc08a81d114fa1d6436a843b0d921ed433c8c9b0bbd053e3d78678822b0454599834702bd04be3a98f4d102e19e208ac09117062ed2048c151029e2bdc52883770b860844048811512f2359c01b83dd171e1e8c7e8874316b21f645bc411592f2)))) (q (q (ReplayFast.packedGroup 6 0xe60b38181010d006600c808c80631a8436a80888033012400c813519150066015805f215e006400d80130be2012401c895b006217ac1c384bd1466059c15d836b039219342428079009e27d201cc02b00be006400d80130be201240c080390576072448c804fa15e17ac0db8336803300ac00d80130be2012400c809500be17540278181007201940e182b7057611a40f581770d06178425787e906da08e411a843d0b7e3bc47888ee10db23c1a027d10900be006c04a802b002617c47c6843d215e1a8436d891912363ff2024c01b012a017c01580130cd205dc2d59109215e02342f8804f153601b41368387009203ac05b86c10966070c08b85bf1a6214a45d64049809e2a6c015801b002601b4136838700be442404685f1012a00c401c804880db013c015801b0026017c88490af02ee19a4076806d0072256c35086d50bd6200c0b390ec80db19a4027817701da00ac00d8013011a17c404a8048809f017c015801b00261fac537806d0302013a036c05f0c9a4424015801b215e025404887a30d421a3c3a186d50f5e025c03686291f1a42bc4ad8a33129a059c6904097912224643e38d5d096e08f41da406d861a2b145388a5b0461017e0368d4f00bd025600d80d680db006c01582370025019664f83170302013c18e806506dd00862608c0f2135006e00d8ce70036442401590af0a6602c200dc02b221201b4046809500360084018801f00f30e34538406d811a025400d802103be0214036807903e6221203cc1df005616546318363057601e2036c08d012a006c01081df1e6e01b40f9888508720ef2042c1f30b3d01e60ef81af197a2212018d0af128e17aa010c181011a013c18e802115360dac1b782cd0bc207ac0e284011af500860c0831d009e023405a802b0c9a0c5c18f81eb056e02142f0803106da0aec83181df14c206f41af8682803700ac0108521012e060404e864d03d6114400d90bf00f2350a04ec18115360dac1b78951059a006485f807914c206ba04bc097003e061a04bc02b0042148404b801f0139025e3348077012e17f204ec11500560084048809d14e202ae00789b4813b10ec1be88090f4640ac36586ff190a0a1483b4091813600ac048800f122d025601585f30129026e01583671311024601589888113169c18a405f83ae24140b6404f838e073c0f5403995fa06040a681eb063a12140e781248057026c048804f007200ac1ce82d10baa19a40728e53070e05f40c081670fd62cd402f834701e205dc0bd88db1061017e34e8b908057013c015805f0966141a02fc0910302059c33480e501120da4186806100be026e07d811480bf16a4386875700bd0226048818102ce19a4072825504d604542d4806101361e0436a805f9ea22d52015c0910302059c334804f01ca02245ef8369022a095413285a9013a017c015800f051e026c3c086d51ea226f2015c04f0cd20394015405f8cd2013c07280390122060404e811502ce1fac62185a9190610cc5aa892f00bd027625b8b7a811302240274091809e0764048409b9d8a2d52048c1af009e0244044c31701110246027836f052e3e74044c01f01e1013e06b8091030202ac02781db013602742bf8088813b027404881810156076c0428340813b02ac048818106d6193404e40ab812206043f5808d01560db4132829b03aa06ba055c0fb01220604055836121d902ae0c0836f0c9a190432581eb05b61fa43b582d10ba605da048c091015609ac1e48c6906da02143258317070e023c5be80c3088e2eb42ff81a6815719a4072811501ae02445d68b55087615942d480ad0c5a0c3440f836b0daa0e1c3da8b388123023c5d6808f012203c405581150b52035c08a8565061e02b65aa843b1282170425b8b911f1a2dea055c56502ce02b40478091070e0164223808101850246047816701020c5c048822501862f7a048c0610aca045405e87af045e430c87880ab012102f62b288e1001a2cd2056c46516fe10cc2ff834f0a9102ae21d8549151242f45c48f8d0af5027602781db15b607aa04dc1c310e200da049c347160502465a38f8d167902260c081ec80fb12d426d406f837616ac03e82b30c7e19340a68092807b059c0f64005978600f40078089000a3fc42334045839a0cb201ec089000a00345e1813d120100160898b0703be00142d0803d065a011201ed01f21a600f2022c113160e077c00285a1007201dc23d8045017900161b381130122077c0d68b07013600e40ef876300de1994860879d000a0f1c21a85d90229026e2a98595032d02460ef83bd1e6e28d2044cb4102263d6c17c8b4a80df0ef403b80e10542150a02bc5a90cea1da2028c347156900ae55a8447070600e44bd4001800227bc008800f0056066c431402b80ae000425483ed06aa01bc00084a900ae13044f7846b175a1274080802b1f1a1594028402b800212c407487cb13de0d54290802b04a101be25880e90f9627bc0f7865b098200440dd86d3046602241264057800212a423c83ef08d638045d689ef06aa12743d08b91101e149c0258b910ac601444938c4c80a3003c55a897b07061e7a025c57f020100ae00889ef095208cc611400181220d5400080510f4204c411a801114860244000804b00ae0fbc015405181220004025805707de1aa4015c83f04a50006015805100de) (q (ReplayFast.packedGroup 6 0x2be45bd801d12f600b45d68fd10ea6174435086cd0d1e1ebc33586e50f9a2f1c5c881c3007100760108003003a037c050401d95f2011c529802d175a0084189838f070a0a7c0048167003900c60068002805b00840058ab500062dec016809312f600c457c808d00c217cc33a811507ce180a018c09317222ad418880cb163a14941cd402d80162ad400f800b156a000c5bd804515f20c444bd802d0376073405083e7012e19d42908102805b000c5bd804515f2002c25b802d0ac20cb2016c97b02de00142a3875701963ee458e803c8043032c0018b7b16aa00b458e8bad0d421b342a58b910006003c5bd8ab5004200b458e8bad0bea09f434787af0cd61b94477830f0062070c01c8af9013600ac1058078807342dc37081670ac200da016cb7b16aa1a84366866b0dc6000c0058ab507c600b457c8675035612540028094805b0064008897b00fa2e42010cb5516f604543a28021001619d2010c003001a2dec34f86bb040a1a843668003156a27bc58e80951561000e0018218803b07442f981eb0c921262004c5f303a216ac00485e70bfe09542894003805a008400180ad01e208c4857868f1fa21ebc844801d0032297c1158a97070a238401c8054803b00742b088e0800700b43e38021013e00b405680f1215e02c452f838b000629f42508a5f071603c485790790ac220cc00e4003864e000a058c0f1215e00442408a96815b0d1c010c02d14e200845638487013e1a3c7e887af211227dc341879304aa02b43b48b93032502b6105821116ce287a010c02d14e201ac00c8020814f39fc4ae409f87ce00b43e340558ac20152016c00f136a272c1c6802d13120df404f89bd0cd61b9468c85ff014e240405689a70022147a056c37d1fa63b5c08a82550be215bc219893e814f003c4c48019125a04ac4d3824f02ce0a7a04fc00f005a262404f8019134e04ac496800f13020a7c0b39126813f003c4da802d13120df41c6890120f219ac2b086e5013e28144d3409f86260a7c4f88d6702ce05ac08a402d801e272c4da838d0ffa01ac2fc821b134e0dcc016809f120241e44898d670ac2059c0e38036813f027c09581b102ce244a016c00f0ffa086c0168223137a19ac1f486e51a323b5c2ff8255143a064c105892d024d01f608c807c813b1ecc86a4097838600dc37d8100812b2eb42948b7a8127007c55a4091969e10f4483408f82ca297a044c669141227ec1c9407992f6119c1c1895c805701ac0158acb1fd601aa015c06b1706110c5d680f1005601ac5c1897b07061e8c3a18079172200045bd846707ce14a426e4079805603c40358b8312f60bbc3d783830ace43541c380cb05da149c449406d8bf6120a035c08f043101560e18036808b004407d81150cd20014050808f00022c741968561039a0814582873f008a26f2008c019002101163a98944802301b402a801080430c3c19180fd068e1e8c50f8aa71f723fca008c011000200840228092809f18ac3b44045861e0d1c19180fd143e2a9c130821100d50086036802100220c8c0008005008a01e45138b3d12aa062418784b70e021a2c2d48177009e045203ccc0d061e0844002832301fa0004035832b12be1c141a985ad052100860368011064603f4000807900420224517821107ca021a044c32301fa0fa40448211089e1cc4523408987d2021a035c3e906561eec38386cd00d5021e05a819280430c8c07e8021144e06344aa40798cd2031c0364031896e00c47af406d802200043e6832301fa00963d18fb90079008659e811912a90046008851d0022008412f83db00210086008844300220004010820b001e13fa010c00d00232ad40088001151624a407e8a03004217fc0bb804f004a0bec62c86250bee127468a8a7c809f0e441cb402181fa3f447a68021070e19da010c011156a03f40108fc3000200965458e7f07ce064a010cab5002205dc32d8ecf07221ab46c78e4a802329c400e856101fa23c2000c52f098200041ef84e0800301b4007804f0a5a05dc32d8011098201e408a86c1000231e40348c0f022629bc064850b0bfe00f457c8fed0e010006036800f0982013c29681770cb619940128f8d014e008455a8b550cea294c4bd837901160004713842b1c51008629681770c0e0704010407980da003c027852d00f2294c5018089068e021c50f40898a5a013c529806d001e280c26084e10002019437a407980da003c29684c1011231e427081130002060c55a80651f1a01e2044c52d009e01b4007801b00ae3e340368079010f0bec29681770042068c036800f009e1c9406d83c30292094a03cc52d0b52013c036800f00361da4108804880db14b411b8115009e26242608c7909c2044c1ef81830bde266a027c52d0022013c4f7812d170601a410d8682809f14b40bb8011098201b403c8c7909c201a461185af0242087c119804f1afe20c412582f10c2101e6296800f01e23e3408d812d05da25ec18783830cd61b8c195820b04a60b9c1de406d822631e2032c5f71f49017e501884d1251013e2fd899f04d220dc15484730bcd01265388079064e007201ec01b0cea248455a401b88fa006407e400381e2280c3d187430d3e1aec7e890890092000c00d80b514be04545128e3518320d74219803c80930e1c0248a71000a01ac7e18e7e809300741c5801b14bd) (ReplayFast.packedGroup 6 0x78c00a813b1e920824062860b02fd005600480250006007400580010a6e01a401e804b004e020c00a807f017603047a4822d060e3e1c0a9404b807a000c29b80690012002c0a1800102e617ac022804b0b663e1c010801b04e222f421981d1097a15b47b1404b8422000c0058143008e000c005853710c617dc2508cf703c6153c3ca403d8016245a004c03d0012010e56f80028013006400180090096010c110804f803a002c001800114e22a5c52f823114aa08ac2b385270f5e1ec438987091b123d12021c0090096000c021802c8097000c0e980f08087000c000895b097e002402180190056007400580a3027e0e6479040438be619946358ab48013006400f8043001639941918003000217ac00d891700122462021c0430812000a021c00b003e010c1918003022a012c05982188097002c00c8e650646012c00d404d8f461c2427a404b8716012c51580030002251c51b404b8016000c0a6894d07be0a3437a4043803e00640058ac7000600040848e65165200f450f800993ee0c4403d800902ed00f60058019003a17ec4fb83990ce601da00ec0430032002c001803d0092121c0788adf00390126001800b00320004007815d13ae26d44d389e706e616f201ec0030086002c00c89f700020c8c732801f0079002612b805900120452021c003004a002c1fe8021003601ac48b80450086053410880010bd625a43d18fb9008e24642b38049158a0cac2d48113022a0364016852120162242024c00b004a25a402287a30c5618b44b740478f463ee429b8b4b09c2044c1ef804f0655011600589690091010e0018001001600942f5856d097a0ff4010801b00d6245c4b48151061e084434f87a31ec61cf4519811d1ebe0d4c7dc84330bfe04542d3832b0abe06541a840218006000400580250bd625a41a589f70086008443e81508087002c1a5839913ee000c00080250bd625a401f8537008615840738a4f09e1010e00589f7029e002c01289690d1d00fe0018001001600f62f58c3f1231009600180010016003c7e4813313ae269c2d88025029a03645ab852106162bbc4f3403981161ab4767843304aa2fdc44c402b801627da012c0030002275c43e89008037002c04740119232002e001800b002202d40df803c8023002c008800b00060094046801b029a06ec29b8c3303ca138423b80ef0006002c012801b1866053429b84e1173207ac040808d03ca0eec1ca8a43007d0096001800b00560094001801b029a002c0bb800100860e4401c4043816a032a01ec00104e500e63ed8c331abe09cc235806e8057000429b825a804b002c008cb1d0022000a010c4bd14be13e4494401b8006002c000853703ca0212008c7fd0335002e00d8003000200844ad800b00222ad41ba85888037006c0058af88043006c00580110006008423e8025005a045455a830f00560f7c02b402b800619ac371814502260cac1088a52804b006c008802108fa002c012402180160044010800b0056009621e8024805706ec67a80028037006c030801100160084015801b02ee16ac05c88c90bfe06640018019009a000c000873d1a32256c1c3814d039e2f7c0208a6e8057002c0018001022a00e47e8802b0ea62e445aa83a5029900e6008800b004100ae008801b01e2002c33587a30dc61bfc18788ef002203c4001802b04160cac08984e707be0432018c00300020a940fe884a804b000c0008b91054a2eb200dc00b175a006c3208011003203f400583a10d1e1ebc01290d50dd2149c19b82a5070e06e4529836911d219d412a82f51eb10096005800300022e4200dc011003203f400d81130049006e008800b02ee00c4001801901fa19a43f0803907be0fbc02b81150b5600cc1d9801a804b0044005802480733f44001800109ce0514259864d12b604ba018c00b0032294c21e80310016004400c80fd000600045c8868f0f5e43542b381a8806302444b8401b898e29bc038400b801605dc00d85f71912182c001877d19c23104032401b80062e0c008800b00361df40018001021e279a00ec003000200c454b400b80222e0c00d801d02ee0e4417d90cd022a00445c1801b001600e424e84210c4a17fc01e8141010d00f62d480030002127c1188b8912e208440ff808b029a214c219804a807300e41f281930422017a01cc00300022d1c1528b4e801700445c1801b1312000c5c1800100161a12018c2310b7a297a016c0010afe0744071401d800600044eb89e714760a92008c0f30005002e5238567146d000e001800b003a3fc4001800b006200b45c1801116c2006c7e7848b0af500b6008801d00723f3c01640398016000c7f8801c802300740058003219a00440168ff10a520f9c018800300162e0c8568a1512da084430180388023002c0018b8300224334018801b151628bc4af8ad90f4619ac7dc86df0dca042c01cc067022900b6005800307ce2e0c866803100360e84377823f035634c40218211041a12e425d883d05261c2c1a4401d803a000c0058b830062266c4c48381139639fc244401d8062000c0058b83147a00144cd89890702029a005c003003a002c010cab502be0e0c1c0809b12f5007600e8019005a2eb45bd86a10d9a00845c88bc70226322c2334021803a004433586e3003223bc015820b00162ad42338920803b00740188ab4803b))) (q (ReplayFast.packedGroup 6 0x2c9200dc00504c100660028a6a80230014596400f800a2862006c347059500160058019000a00245b9400580023f1c0048345000200140e480190cc6148400685670b1e1d9c3a08010801b00540048ba4800b00341f380010016006400680051f8e2d7c210800e801b00640058009001a2dca007c0010ace198c29088fd1d45003600c8009001e25d400086630a420034467873f1e9a00040028fc700120d1423183b8800b0004006800f002a25b41c1800b0af600141ac4019800216ec009c0011f8e004c00bc0090689004e0058009138a1f64000873f096a004c33185210e963d342b3809c802700045e1800913c10016002800f001a002c2bd811912d900461f38fa8801f04e4000818b00022e0c7ef864100c6352c0eb83bd058e0bfc82f80011786075c1de8b8305fe0044007866302b604a405280211135004605a8012801f00040eb83bd05fe352c16385bb0cc61d8c0ab8309182e0bda006c00f001a16ec000400f8002001c7e08994801b00040038fc11559002e62e8000800f00047e3801d000d00267e08000800f005c000800d001e002400d81f7000e055419a8fc120e1001e00780090016363c5e98019002200540ad8da70256007c73c82ad0afe0b14169880b1d7e3acc76081b51d32034c24d800700ea3ae401d87a11d6d006e000800f0012363c5e98019001a004400a85210036007c05f857f004607a42c28ebf1cf2058c03984ef13a9008e09581dd1259006e000800f03ce00544e785250af5006600081c9001e00540f3800d0022002c0ad81130256008c4e7857b043a0ae2004c019001200640e480248033003408480110a2e000400c80111cf2003c0f3800d002a273c4d6857b0036055429280ae803700540088e7d19160cc472a83350402193418c831b06e615fc0008201001e079c2bd89cf1d1a006c2b98571006e04040b38185034a2b348588e051d0e0afc02d84d51b22056474540198032072400480258a42002c0b140098002072400a800f03ce003400880090016056c089812b0046273c2bd821d0f81008e007802311aa0422011c261039623da00cc001004600640f38011002a0cec19f80a902b236bc0aa8009066a0cc4684864d063622c40c2801b03c2207421f8ee708222252011c001001e00540f3857f116213bc4df8529139d0066007812b125a00642908c4880330054008812b004603d445c864d031e0c8c19d833f015205646d78025034a006425f801b1dd9009601a8d651c55008e19f8e688043260c17b401f801e091a00ec00d00120e6200dc00f0ada15944e740198afe00da008c009001a003c4fd400b8e5a0002004c001001e0c5c00580091f3a322c00887630f52079c08f815701d204444308e4f00da1e32008c0110002322c331814b003100460008009001619a40088fdf01fe04145e183171f3a322c02980092212327c006800f15861ca40fc803301a22f4c05f82d502f20642008c00908ee03da004c0011f8e00040088c8b001200640ab86628013322c0a58008803300341518019003610546da833f1b31006e005800d054636c419f8d948033002c00682a3083a10bc77a833f1d2900565e18000802300045e18001062e3e7464580530cd2003425587d102e21e1a005c0011f8e000418b800b0cae101a005c669019900266458149028e24ca001c6630003004400a80090016000c00080190042006c5a382790a2d006e00e80208033002c00a801f001200644de800f0035007600e80198092006400580030002121c28685ea803b002c00180010042007403582030a1a041a010c00b002a007e4f3800f123100461c68010803b0f9400581430012127c018401b8012002c4484015802a00640128019008a002c03580190286002400d801d042222440a883e5032600e40bb401d801601ac48b401b80360144008401b8006002c00a806b0012003c221877b0266037200ac0150092009200ac0090006006c21b80150089006e07880158012002c0018001003e17ac0a88021003614dc4ce814d02450046008800b0006000408480091606005403582030a1a2ca401280210a6e048c2628f86802b000c00880990016004403580091606000c000810916523cfc24f802b0bd900460058003000204240088019158e008c00a85bd165100560218011801602ac00580091606004450f814314e20844001800b1296002458180d504aa011c0058fd10ea6000c00081090c9a05344a3856d005e39c440140118016050c0018001021214345944009803a002c001800100120054008802d12d2009c0848f3f0099009e0058009005a25a41a380288023002c001800103760534013806b0022003c22182a318720174020863d0cba162c5e9860105aa29fa008c0090016000c013806b02860054000868f0e9a004401e85eb0a4e0cda01ec009002a002c013806b028600a400881510006002c013806b029a0054004801d000205a40e581091e7e159c68e8d89158900a600a80090006002c0008231125229c454b85270aa9009e00a8027005200b4078804e805b002401240298006005401640278646002c0048203002a27dc01f40158012002c00a806b000600040148f87004e1474010c021003500be0058003000204244a5899d158d00a6001802f005205ca013c0150006002c01382f105d6022406340278006) (q (ReplayFast.packedGroup 2 0x2ab2000c00b0012000c0008015002614840068017003200141f38c55211a12741c082a7001d00660038018801b004c00580090006000400a800707ce00341188345000614840038c55211a12741be82a713f900361bd800300160f9c00080090a4242341a2400b80160024006801a800314d40004005800a) (ReplayFast.packedGroup 0 0x200240088007068e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38027 : (runProg 6 (evenMask 217) (s38027,get4 s38027 0) p38027).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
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
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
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
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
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
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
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
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h27 h28 h36 h46 h50 h52 h54 h63 h64 h76 h79 h94 h100 h103 h110 h114 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u51 := (R u52 (R u50 (R u36 Z2669 36) 50) 52)
  have u56 := (R u52 (R u50 (R u36 Z2678 36) 50) 52)
  have u60 := (R u52 (R u50 (R u36 Z2680 36) 50) 52)
  have u20 := (R u52 (R u50 (R u36 Z2682 36) 50) 52)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38027 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4211,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R Z5205 u56 56),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1805,Z6038,Z1805,Z1805⟩,⟨(R u63 Z2839 63),Z6904,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4528,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,Z5374,Z1079,Z1079⟩,⟨(R Z1972 u110 110),Z6218,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3319,Z7223,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4919 u20 20) u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1229,Z5604,Z1229,Z1229⟩,⟨Z2222,Z6468,Z2222,Z2222⟩,⟨Z3563,Z7654,Z3563,Z3563⟩⟩,⟨⟨Z635,(R Z5064 u20 20),Z635,Z635⟩,⟨(R u62 Z1518 62),(R Z5793 u56 56),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z6724,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4262,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z904,Z5261,Z904,Z904⟩,⟨(R u52 (R u36 Z1830 36) 52),Z6076,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6951,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z294,Z4591,Z294,Z294⟩,⟨Z1118,(R Z5395 u60 60),Z1118,Z1118⟩,⟨Z2070,Z6276,Z2070,Z2070⟩,⟨Z3375,Z7329,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z470 76),Z4945,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1282 u91 91),(R Z5629 u56 56),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2242,Z6520,Z2242,Z2242⟩,⟨Z3620,Z7779,Z3620,Z3620⟩⟩,⟨⟨(R Z678 u46 46),(R Z5108 u20 20),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1606,(R Z5833 u60 60),Z1606,Z1606⟩,⟨(R (R Z2504 u110 110) u128 128),Z6770,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4307 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z997,(R Z5293 u51 51),Z997,Z997⟩,⟨Z1893,Z6118,Z1893,Z1893⟩,⟨(R u121 Z2957 121),Z7011,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4636,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),(R Z5516 u51 51),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2112 121),Z6340,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3449,Z7460,Z3449,Z3449⟩⟩,⟨⟨(R u27 Z509 27),Z4983,(R u27 Z509 27),(R u27 Z509 27)⟩,⟨(R u27 Z1352 27),Z5718,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2310,Z6610,Z2310,Z2310⟩,Z3708⟩,⟨⟨(R u7 Z720 7),(R Z5149 u20 20),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),Z5964,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2656,Z6850,Z2656,Z2656⟩,Z3959⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4408,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1049,Z5341,Z1049,Z1049⟩,⟨(R (R Z1945 u46 46) u54 54),Z6174,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7074,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4711 u56 56),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1209,(R Z5561 u51 51),Z1209,Z1209⟩,⟨(R Z2183 u110 110),Z6414,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3506,Z7541,Z3506,Z3506⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5024 u51 51),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1484,(R Z5759 u60 60),Z1484,Z1484⟩,⟨Z2401,Z6656,Z2401,Z2401⟩,Z3756⟩,⟨⟨(R u76 Z801 76),(R (R Z5173 u20 20) u51 51),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u50 Z1720 50),Z6002,(R u50 Z1720 50),(R u50 Z1720 50)⟩,⟨Z2755,Z6885,Z2755,Z2755⟩,(R Z4114 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4233 u51 51),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z859,Z5226,Z859,Z859⟩,⟨(R Z1817 u103 103),Z6046,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2855,Z6911,Z2855,Z2855⟩⟩,⟨⟨Z265,(R Z4547 u60 60),Z265,Z265⟩,⟨Z1088,(R Z5379 u56 56),Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z6236,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3324,Z7258,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z427 65),Z4926,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1233,Z5610,Z1233,Z1233⟩,⟨Z2228,Z6484,Z2228,Z2228⟩,⟨Z3570,Z7663,Z3570,Z3570⟩⟩,⟨⟨(R Z649 u79 79),(R (R Z5071 u20 20) u60 60),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u27 Z1554 27),(R Z5800 u60 60),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2463,Z6732,Z2463,Z2463⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4278,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z913 u114 114),(R Z5272 u51 51),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u52 (R u36 Z1834 36) 52),Z6084,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R u57 Z2945 57),Z6955,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z298,(R Z4602 u51 51),Z298,Z298⟩,⟨(R Z1127 u94 94),(R Z5401 u60 60),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2077 u100 100) u103 103),Z6304,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z3386,Z7366,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z477 76),(R Z4950 u60 60),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 Z1302 28),(R Z5636 u60 60),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u36 Z2253 36),Z6570,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3663,Z7791,Z3663,Z3663⟩⟩,⟨⟨Z689,(R Z5117 u20 20),Z689,Z689⟩,⟨(R u28 Z1612 28),(R Z5847 u56 56),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u57 (R u50 Z2512 50) 57),Z6786,(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4383,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1017 u92 92),(R Z5303 u51 51),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1903,Z6128,Z1903,Z1903⟩,⟨(R u121 Z2961 121),Z7024,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4654 u51 51),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),Z5534,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2121 121),Z6368,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3469,Z7493,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z574 76),(R Z4988 u56 56),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R u28 (R (R Z1420 u12 12) u20 20) 28) u60 60),(R Z5727 u51 51),(R (R u28 (R (R Z1420 u12 12) u20 20) 28) u60 60),(R (R u28 (R (R Z1420 u12 12) u20 20) 28) u60 60)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6618,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3715⟩,⟨⟨Z758,(R (R Z5154 u20 20) u56 56),Z758,Z758⟩,⟨(R u1 Z1678 1),Z5974,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2660 u116 116),Z6856,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4068⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4416 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1056,Z5345,Z1056,Z1056⟩,⟨(R (R Z1950 u46 46) u54 54),Z6184,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7098,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4721 u56 56) u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1215,(R Z5567 u51 51),Z1215,Z1215⟩,⟨(R Z2188 u110 110),Z6424,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3522,Z7598,Z3522,Z3522⟩⟩,⟨⟨Z602,(R Z5033 u56 56),Z602,Z602⟩,⟨(R Z1495 u94 94),(R Z5765 u56 56),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u63 Z2409 63),Z6674,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3762⟩,⟨⟨(R Z808 u79 79),(R (R (R Z5184 u20 20) u51 51) u56 56),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u50 Z1729 50),Z6010,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨Z2767,Z6889,Z2767,Z2767⟩,(R Z4136 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4240,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u50 Z882 50),Z5236,(R u50 Z882 50),(R u50 Z882 50)⟩,⟨(R u36 Z1822 36),Z6054,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2875 u103 103) u127 127),Z6924,(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩⟩,⟨⟨Z270,Z4562,Z270,Z270⟩,⟨(R Z1102 u54 54),(R Z5385 u51 51),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u7 Z1990 7),Z6248,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3341,Z7267,Z3341,Z3341⟩⟩,⟨⟨Z436,Z4933,Z436,Z436⟩,⟨(R u57 Z1242 57),Z5617,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2234,Z6502,Z2234,Z2234⟩,⟨Z3589,Z7707,Z3589,Z3589⟩⟩,⟨⟨Z653,(R Z5080 u20 20),Z653,Z653⟩,⟨(R u63 Z1568 63),(R (R Z5814 u56 56) u60 60),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6755,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4294 u51 51),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z940 u20 20) u51 51),Z5277,(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,⟨(R u52 (R u36 Z1838 36) 52),Z6092,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨(R u121 Z2949 121),Z6976,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4616 u60 60),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1135 7),(R Z5412 u56 56),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2081 u100 100) u103 103),Z6316,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z3422,Z7414,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z481 76),Z4971,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5647 u56 56),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2274,Z6584,Z2274,Z2274⟩,⟨Z3671,Z7804,Z3671,Z3671⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5123 u20 20),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1630 u64 64),(R (R Z5864 u51 51) u60 60),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u121 Z2550 121),Z6811,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4391,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z5308 u60 60),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R Z1920 u103 103),Z6142,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7041,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4667 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),Z5543,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z6380,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3488,Z7508,Z3488,Z3488⟩⟩,⟨⟨(R u76 Z581 76),(R Z5007 u51 51),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1455,(R (R Z5745 u51 51) u60 60),Z1455,Z1455⟩,⟨Z2334,Z6632,Z2334,Z2334⟩,Z3722⟩,⟨⟨Z782,(R (R Z5160 u20 20) u51 51),Z782,Z782⟩,⟨(R u65 Z1695 65),Z5982,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2664 u116 116),Z6863,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4094⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4452 u51 51),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1067,(R Z5350 u60 60),Z1067,Z1067⟩,⟨Z1956,Z6198,Z1956,Z1956⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z7164,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨Z386,(R Z4904 u20 20),Z386,Z386⟩,⟨Z1221,(R (R Z5578 u51 51) u56 56),Z1221,Z1221⟩,⟨Z2198,Z6438,Z2198,Z2198⟩,⟨Z3531,Z7607,Z3531,Z3531⟩⟩,⟨⟨Z615,(R Z5040 u60 60),Z615,Z615⟩,⟨Z1499,(R Z5772 u60 60),Z1499,Z1499⟩,⟨(R u63 Z2418 63),Z6690,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3778⟩,⟨⟨(R u1 Z823 1),Z5195,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6018,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u126 Z2800 126),Z6894,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4176 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4247 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z892,(R Z5242 u51 51),Z892,Z892⟩,⟨(R u52 (R u36 Z1826 36) 52),Z6066,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨Z2908,Z6937,Z2908,Z2908⟩⟩,⟨⟨Z290,Z4575,Z290,Z290⟩,⟨Z1109,Z5390,Z1109,Z1109⟩,⟨(R u7 Z1996 7),Z6264,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3355,Z7298,Z3355,Z3355⟩⟩,⟨⟨Z459,Z4939,Z459,Z459⟩,⟨(R u121 Z1270 121),(R Z5623 u60 60),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2238,Z6512,Z2238,Z2238⟩,⟨Z3596,Z7772,Z3596,Z3596⟩⟩,⟨⟨Z663,(R (R Z5085 u20 20) u56 56),Z663,Z663⟩,⟨(R (R (R Z1602 u79 79) u91 91) u127 127),(R Z5828 u51 51),(R (R (R Z1602 u79 79) u91 91) u127 127),(R (R (R Z1602 u79 79) u91 91) u127 127)⟩,⟨Z2489,Z6759,Z2489,Z2489⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4299,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z966,Z5285,Z966,Z966⟩,⟨Z1876,Z6104,Z1876,Z1876⟩,⟨(R u121 Z2953 121),Z6988,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4631 u51 51),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),Z5511,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2091 57),Z6328,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3428,Z7454,Z3428,Z3428⟩⟩,⟨⟨Z485,(R Z4977 u60 60),Z485,Z485⟩,⟨(R u28 (R u27 Z1344 27) 28),Z5713,(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,⟨(R u76 Z2284 76),Z6600,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3677,Z7823,Z3677,Z3677⟩⟩,⟨⟨(R u7 Z713 7),(R Z5140 u20 20),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5956,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R (R (R u50 Z2585 50) u54 54) u58 58),Z6822,(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R (R u50 Z2585 50) u54 54) u58 58)⟩,Z3899⟩⟩,⟨⟨⟨Z88,(R Z4403 u51 51),Z88,Z88⟩,⟨Z1038,Z5333,Z1038,Z1038⟩,⟨Z1924,Z6158,Z1924,Z1924⟩,⟨(R u121 Z3047 121),Z7059,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4699 u51 51) u56 56),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1196,(R Z5549 u60 60),Z1196,Z1196⟩,⟨(R (R Z2159 u46 46) u58 58),Z6400,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3500,Z7518,Z3500,Z3500⟩⟩,⟨⟨(R u76 Z590 76),(R Z5016 u51 51),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1469 u61 61),Z5754,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2344 u110 110),Z6640,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3738⟩,⟨⟨(R u76 Z797 76),(R Z5165 u20 20),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1703 65),Z5994,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2735,Z6871,Z2735,Z2735⟩,Z4106⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4461 u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1074,(R Z5368 u51 51),Z1074,Z1074⟩,⟨Z1963,Z6208,Z1963,Z1963⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z7193,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4913 u20 20),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1225,(R (R Z5584 u56 56) u60 60),Z1225,Z1225⟩,⟨Z2216,Z6460,Z2216,Z2216⟩,⟨Z3546,Z7636,Z3546,Z3546⟩⟩,⟨⟨Z624,(R Z5052 u60 60),Z624,Z624⟩,⟨(R u62 Z1510 62),(R Z5784 u60 60),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6714,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3801⟩,⟨⟨(R u65 Z843 65),Z5200,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1763 u114 114),Z6030,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u126 Z2813 126),Z6898,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4182 u20 20) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4214,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R Z5206 u60 60),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6040,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u63 Z2840 63),Z6905,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4535 u51 51),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1081,Z5375,Z1081,Z1081⟩,⟨(R Z1974 u110 110),Z6220,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3320,Z7224,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z421 65),Z4921,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1230,(R Z5606 u60 60),Z1230,Z1230⟩,⟨Z2223,Z6472,Z2223,Z2223⟩,⟨Z3566,Z7655,Z3566,Z3566⟩⟩,⟨⟨Z644,(R Z5065 u20 20),Z644,Z644⟩,⟨(R u62 Z1519 62),(R Z5794 u60 60),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2454,Z6725,Z2454,Z2454⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4271,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,(R Z5263 u51 51),Z907,Z907⟩,⟨(R u36 Z1831 36),Z6078,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2928 u128 128),Z6952,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z295,Z4592,Z295,Z295⟩,⟨(R Z1123 u94 94),(R Z5398 u51 51),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2071,Z6284,Z2071,Z2071⟩,⟨Z3382,Z7334,Z3382,Z3382⟩⟩,⟨⟨Z472,(R Z4947 u51 51),Z472,Z472⟩,⟨Z1288,(R Z5630 u60 60),Z1288,Z1288⟩,⟨Z2243,Z6522,Z2243,Z2243⟩,⟨Z3645,Z7783,Z3645,Z3645⟩⟩,⟨⟨Z679,(R Z5111 u20 20),Z679,Z679⟩,⟨(R u28 Z1607 28),(R (R Z5835 u56 56) u60 60),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R Z2505 u128 128),Z6771,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4308 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z999,Z5294,Z999,Z999⟩,⟨Z1895,Z6120,Z1895,Z1895⟩,⟨(R u121 Z2958 121),Z7012,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4642 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),Z5517,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),Z6348,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3454,Z7463,Z3454,Z3454⟩⟩,⟨⟨(R Z515 u12 12),Z4984,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u27 Z1353 27),(R Z5720 u51 51),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2313,Z6612,Z2313,Z2313⟩,Z3710⟩,⟨⟨(R u7 Z722 7),(R Z5150 u20 20),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1668 1),Z5968,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2657,Z6851,Z2657,Z2657⟩,Z4058⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4412 u56 56),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1050,Z5342,Z1050,Z1050⟩,⟨(R Z1946 u46 46),Z6176,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R (R Z3123 u92 92) u116 116) u128 128),Z7075,(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4714 u60 60),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1210,Z5562,Z1210,Z1210⟩,⟨(R Z2185 u110 110),Z6416,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3517,Z7553,Z3517,Z3517⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z5027 u60 60),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1485,Z5761,Z1485,Z1485⟩,⟨Z2402,Z6660,Z2402,Z2402⟩,Z3757⟩,⟨⟨(R u76 Z802 76),(R Z5174 u20 20),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u36 Z1723 36),Z6004,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2758,Z6886,Z2758,Z2758⟩,(R Z4115 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4235 u51 51),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,Z5227,Z864,Z864⟩,⟨(R u36 Z1819 36),Z6048,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2858,Z6919,Z2858,Z2858⟩⟩,⟨⟨Z267,(R Z4548 u60 60),Z267,Z267⟩,⟨Z1093,(R Z5380 u60 60),Z1093,Z1093⟩,⟨(R u7 Z1984 7),Z6240,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3325,Z7261,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z428 65),Z4927,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1234,(R Z5612 u51 51),Z1234,Z1234⟩,⟨Z2230,Z6492,Z2230,Z2230⟩,⟨Z3582,Z7675,Z3582,Z3582⟩⟩,⟨⟨Z650,(R Z5074 u20 20),Z650,Z650⟩,⟨(R u63 Z1557 63),(R (R Z5808 u51 51) u56 56),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2472,Z6733,Z2472,Z2472⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4279,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z914 u114 114),Z5273,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u52 (R u36 Z1835 36) 52),Z6086,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨(R u57 Z2946 57),Z6962,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4603 u51 51),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1128 u94 94),(R Z5408 u51 51),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2078 u100 100) u103 103),Z6306,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z3388,Z7367,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z478 76),Z4966,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1313 u58 58),(R Z5643 u51 51),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2269,Z6572,Z2269,Z2269⟩,⟨Z3665,Z7793,Z3665,Z3665⟩⟩,⟨⟨(R Z699 u94 94),(R Z5119 u20 20),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1614,(R Z5848 u60 60),Z1614,Z1614⟩,⟨(R u121 Z2544 121),Z6797,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4384,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1018 u92 92) u116 116),(R (R Z5304 u51 51) u56 56),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1905,Z6134,Z1905,Z1905⟩,⟨(R u121 Z2962 121),Z7037,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4655 u51 51),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),Z5538,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2123 121),Z6370,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3471,Z7503,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z576 76),(R Z4989 u60 60),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1447,Z5728,Z1447,Z1447⟩,⟨(R (R Z2320 u46 46) u61 61),Z6620,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3716⟩,⟨⟨Z774,(R (R Z5155 u20 20) u60 60),Z774,Z774⟩,⟨(R u65 Z1689 65),Z5976,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2661 u116 116),Z6858,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4070⟩⟩,⟨⟨⟨Z141,Z4436,Z141,Z141⟩,⟨Z1058,(R Z5347 u51 51),Z1058,Z1058⟩,⟨Z1951,Z6188,Z1951,Z1951⟩,⟨(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64),Z7137,(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4722 u56 56) u60 60),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1217,Z5568,Z1217,Z1217⟩,⟨Z2189,Z6428,Z2189,Z2189⟩,⟨Z3524,Z7601,Z3524,Z3524⟩⟩,⟨⟨Z605,(R Z5034 u60 60),Z605,Z605⟩,⟨(R Z1496 u94 94),(R Z5766 u60 60),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u63 Z2411 63),Z6680,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3763⟩,⟨⟨Z811,(R (R (R Z5185 u20 20) u51 51) u60 60),Z811,Z811⟩,⟨(R u50 Z1732 50),Z6012,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨Z2769,Z6890,Z2769,Z2769⟩,(R Z4140 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4243 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u50 Z884 50),Z5237,(R u50 Z884 50),(R u50 Z884 50)⟩,⟨(R u36 Z1823 36),Z6056,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R Z2876 u103 103) u127 127),Z6925,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨Z287,(R Z4570 u51 51),Z287,Z287⟩,⟨Z1103,Z5386,Z1103,Z1103⟩,⟨(R u7 Z1992 7),Z6250,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3351,Z7268,Z3351,Z3351⟩⟩,⟨⟨Z440,(R Z4934 u56 56),Z440,Z440⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5620 u51 51),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2235,Z6506,Z2235,Z2235⟩,⟨Z3591,Z7769,Z3591,Z3591⟩⟩,⟨⟨Z654,(R Z5081 u20 20),Z654,Z654⟩,⟨(R u63 Z1569 63),Z5819,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6756,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3840⟩⟩,⟨⟨⟨Z35,(R Z4295 u51 51),Z35,Z35⟩,⟨Z947,Z5278,Z947,Z947⟩,⟨Z1871,Z6098,Z1871,Z1871⟩,⟨(R u121 Z2950 121),Z6978,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4623,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),(R Z5413 u60 60),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,Z6318,Z2083,Z2083⟩,⟨Z3424,Z7435,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z482 76),Z4972,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1339 u94 94),(R Z5648 u60 60),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u76 Z2275 76),Z6586,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3672,Z7808,Z3672,Z3672⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5124 u20 20) u56 56),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1640,(R (R (R Z5866 u51 51) u56 56) u60 60),Z1640,Z1640⟩,⟨(R u121 Z2551 121),Z6812,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4392,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1022 u92 92) u116 116),(R (R Z5310 u56 56) u60 60),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R Z1921 u103 103),Z6150,(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7042,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4668 u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),Z5544,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2145,Z6382,Z2145,Z2145⟩,⟨Z3489,Z7513,Z3489,Z3489⟩⟩,⟨⟨(R u76 Z583 76),Z5008,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1459,(R Z5748 u60 60),Z1459,Z1459⟩,⟨Z2336,Z6634,Z2336,Z2336⟩,Z3733⟩,⟨⟨(R Z783 u12 12),(R Z5161 u20 20),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1698 65),Z5984,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,Z6864,Z2665,Z2665⟩,(R Z4102 u51 51)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4453,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1070,Z5363,Z1070,Z1070⟩,⟨Z1957,Z6200,Z1957,Z1957⟩,⟨(R u63 Z3231 63),Z7173,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z387,(R Z4905 u20 20),Z387,Z387⟩,⟨Z1222,(R (R Z5579 u51 51) u60 60),Z1222,Z1222⟩,⟨Z2207,Z6440,Z2207,Z2207⟩,⟨Z3533,Z7608,Z3533,Z3533⟩⟩,⟨⟨Z620,(R Z5047 u51 51),Z620,Z620⟩,⟨(R u62 Z1504 62),(R (R Z5780 u51 51) u56 56),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u63 Z2420 63),Z6700,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3780⟩,⟨⟨(R u1 Z828 1),Z5197,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1760 u100 100),Z6020,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 Z2806 126),Z6895,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R (R Z4177 u20 20) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4248 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z895,Z5243,Z895,Z895⟩,⟨(R u36 Z1827 36),Z6068,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2914,Z6938,Z2914,Z2914⟩⟩,⟨⟨Z291,(R Z4582 u60 60),Z291,Z291⟩,⟨Z1112,(R Z5392 u51 51),Z1112,Z1112⟩,⟨(R u7 Z1997 7),Z6268,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3357,Z7299,Z3357,Z3357⟩⟩,⟨⟨(R Z461 u12 12),Z4941,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1271 121),Z5625,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2239,Z6514,Z2239,Z2239⟩,⟨Z3613,Z7773,Z3613,Z3613⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z5086 u20 20) u60 60),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1603 u79 79) u127 127),(R (R Z5829 u51 51) u56 56),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨Z2498,Z6760,Z2498,Z2498⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4303 u56 56),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z967 u91 91),(R Z5287 u51 51),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1879,Z6108,Z1879,Z1879⟩,⟨(R u121 Z2954 121),Z7001,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4632 u51 51),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),Z5512,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2093 57),Z6330,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3443,Z7456,Z3443,Z3443⟩⟩,⟨⟨Z486,Z4980,Z486,Z486⟩,⟨(R u28 (R u27 Z1346 27) 28),(R Z5714 u56 56),(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R u76 Z2287 76),Z6602,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3679,Z7833,Z3679,Z3679⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5145 u20 20) u56 56),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5958,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2651,Z6830,Z2651,Z2651⟩,Z3911⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4404 u51 51),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,Z5336,Z1044,Z1044⟩,⟨Z1928,Z6166,Z1928,Z1928⟩,⟨(R u121 Z3058 121),Z7060,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4703 u51 51) u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1203 u20 20),Z5551,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6404,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3501,Z7531,Z3501,Z3501⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5017,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R Z1470 u61 61),(R Z5756 u51 51),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2345 u110 110),Z6642,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3739⟩,⟨⟨Z798,(R (R Z5167 u20 20) u51 51),Z798,Z798⟩,⟨(R u65 Z1704 65),Z5996,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2738,Z6874,Z2738,Z2738⟩,Z4107⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4463 u60 60),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1075,Z5369,Z1075,Z1075⟩,⟨Z1966,Z6210,Z1966,Z1966⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7207,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4914 u20 20),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1226,Z5598,Z1226,Z1226⟩,⟨Z2217,Z6462,Z2217,Z2217⟩,⟨Z3547,Z7639,Z3547,Z3547⟩⟩,⟨⟨Z625,(R (R Z5054 u56 56) u60 60),Z625,Z625⟩,⟨(R u62 Z1513 62),(R (R Z5786 u56 56) u60 60),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6715,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3803⟩,⟨⟨(R u65 Z845 65),Z5201,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6032,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u126 Z2818 126),Z6900,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4183 u20 20) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4221,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z854 65),Z5222,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6042,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R Z2848 u51 51) u56 56),Z6908,(R (R Z2848 u51 51) u56 56),(R (R Z2848 u51 51) u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4539,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R Z5377 u51 51),Z1082,Z1082⟩,⟨(R Z1975 u110 110),Z6224,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3322,Z7229,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z422 65),Z4923,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1231,Z5608,Z1231,Z1231⟩,⟨Z2224,Z6476,Z2224,Z2224⟩,⟨Z3568,Z7656,Z3568,Z3568⟩⟩,⟨⟨(R Z646 u79 79),(R Z5066 u20 20),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u62 Z1520 62),Z5798,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2459,Z6728,Z2459,Z2459⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4274,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z911,Z5264,Z911,Z911⟩,⟨(R u52 (R u36 Z1832 36) 52),Z6080,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6953,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z296,Z4595,Z296,Z296⟩,⟨(R Z1124 u94 94),Z5399,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2072,Z6292,Z2072,Z2072⟩,⟨Z3384,Z7340,Z3384,Z3384⟩⟩,⟨⟨Z473,Z4948,Z473,Z473⟩,⟨Z1293,(R Z5633 u51 51),Z1293,Z1293⟩,⟨(R u36 Z2244 36),Z6524,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3649,Z7787,Z3649,Z3649⟩⟩,⟨⟨Z680,(R (R Z5112 u20 20) u56 56),Z680,Z680⟩,⟨Z1609,(R (R Z5844 u51 51) u56 56),Z1609,Z1609⟩,⟨(R (R Z2506 u110 110) u128 128),Z6772,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4369,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1002,(R Z5295 u56 56),Z1002,Z1002⟩,⟨Z1897,Z6122,Z1897,Z1897⟩,⟨(R u121 Z2959 121),Z7017,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),(R Z4643 u60 60),(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨(R u71 Z1161 71),(R Z5518 u56 56),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),Z6356,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3456,Z7464,Z3456,Z3456⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4986 u51 51),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u27 Z1358 27),Z5721,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6614,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3712⟩,⟨⟨(R u7 Z723 7),(R (R Z5152 u20 20) u51 51),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),Z5970,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2658,Z6852,Z2658,Z2658⟩,Z4059⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4414 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1051,Z5343,Z1051,Z1051⟩,⟨(R (R Z1948 u46 46) u54 54),Z6180,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7077,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4715 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1212,(R Z5563 u56 56),Z1212,Z1212⟩,⟨Z2186,Z6418,Z2186,Z2186⟩,⟨Z3519,Z7569,Z3519,Z3519⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5031 u51 51),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1487,(R Z5763 u51 51),Z1487,Z1487⟩,⟨(R u63 Z2404 63),Z6664,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3758⟩,⟨⟨(R u76 Z803 76),(R (R Z5175 u20 20) u56 56),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u50 (R u36 Z1724 36) 50),Z6006,(R u50 (R u36 Z1724 36) 50),(R u50 (R u36 Z1724 36) 50)⟩,⟨Z2761,Z6887,Z2761,Z2761⟩,(R Z4116 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4236 u51 51),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u50 Z871 50),Z5231,(R u50 Z871 50),(R u50 Z871 50)⟩,⟨(R u36 Z1820 36),Z6050,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2864,Z6920,Z2864,Z2864⟩⟩,⟨⟨Z268,Z4555,Z268,Z268⟩,⟨(R Z1098 u54 54),Z5382,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u7 Z1986 7),Z6244,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3326,Z7262,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z430 65),Z4929,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,Z5613,Z1235,Z1235⟩,⟨Z2232,Z6498,Z2232,Z2232⟩,⟨Z3585,Z7697,Z3585,Z3585⟩⟩,⟨⟨(R Z651 u79 79),(R Z5075 u20 20),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u63 (R u27 Z1560 27) 63),(R (R Z5809 u51 51) u60 60),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6748,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4283,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z915 u114 114),(R Z5274 u56 56),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u36 Z1836 36),Z6088,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u57 Z2947 57),Z6973,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4608,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1129,(R (R Z5409 u51 51) u56 56),Z1129,Z1129⟩,⟨(R (R Z2079 u100 100) u103 103),Z6308,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨Z3413,Z7385,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z479 76),Z4968,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1322,(R (R Z5644 u51 51) u56 56),Z1322,Z1322⟩,⟨Z2271,Z6576,Z2271,Z2271⟩,⟨Z3666,Z7798,Z3666,Z3666⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5120 u20 20),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u28 Z1618 28),(R (R Z5850 u56 56) u60 60),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R u121 Z2547 121),Z6803,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4388,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1019 u116 116),(R (R Z5305 u51 51) u60 60),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z1914,Z6136,Z1914,Z1914⟩,⟨(R u121 Z2963 121),Z7038,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4659,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),(R Z5540 u60 60),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2125 121),Z6374,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3472,Z7505,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z577 76),Z5003,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1450,(R Z5730 u60 60),Z1450,Z1450⟩,⟨(R Z2321 u61 61),Z6626,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3718⟩,⟨⟨(R Z779 u12 12),(R Z5157 u20 20),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1692 65),Z5978,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2662 u116 116),Z6859,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4082⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4440,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1060,Z5348,Z1060,Z1060⟩,⟨Z1953,Z6190,Z1953,Z1953⟩,⟨(R u126 Z3197 126),Z7141,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4723 u56 56) u60 60),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1219,(R Z5570 u60 60),Z1219,Z1219⟩,⟨Z2194,Z6432,Z2194,Z2194⟩,⟨Z3527,Z7602,Z3527,Z3527⟩⟩,⟨⟨Z606,(R Z5037 u51 51),Z606,Z606⟩,⟨(R Z1497 u94 94),Z5770,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u63 Z2413 63),Z6686,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3775⟩,⟨⟨(R u1 Z814 1),(R (R Z5188 u20 20) u60 60),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,Z6014,Z1743,Z1743⟩,⟨Z2770,Z6892,Z2770,Z2770⟩,(R Z4156 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4245 u60 60),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z885 u20 20),Z5238,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u52 (R u36 Z1824 36) 52),Z6058,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R (R Z2877 u103 103) u127 127),Z6929,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨Z288,(R Z4571 u51 51),Z288,Z288⟩,⟨Z1105,(R Z5387 u56 56),Z1105,Z1105⟩,⟨(R u7 Z1993 7),Z6252,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3352,Z7273,Z3352,Z3352⟩⟩,⟨⟨Z447,(R Z4935 u60 60),Z447,Z447⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5621,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2236,Z6508,Z2236,Z2236⟩,⟨Z3594,Z7770,Z3594,Z3594⟩⟩,⟨⟨Z657,(R (R Z5083 u20 20) u51 51),Z657,Z657⟩,⟨Z1581,(R Z5820 u56 56),Z1581,Z1581⟩,⟨Z2485,Z6757,Z2485,Z2485⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4296 u51 51),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z950,Z5281,Z950,Z950⟩,⟨Z1873,Z6100,Z1873,Z1873⟩,⟨(R u121 Z2951 121),Z6983,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4624,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R (R Z5415 u56 56) u60 60),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2086 57),Z6322,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3425,Z7440,Z3425,Z3425⟩⟩,⟨⟨Z483,Z4975,Z483,Z483⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5650 u56 56) u60 60),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u76 Z2278 76),Z6588,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3674,Z7809,Z3674,Z3674⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5125 u20 20) u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R Z5869 u56 56) u60 60),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u52 (R u50 Z2564 50) 52),Z6813,(R u52 (R u50 Z2564 50) 52),(R u52 (R u50 Z2564 50) 52)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4393,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,Z5330,Z1023,Z1023⟩,⟨Z1922,Z6152,Z1922,Z1922⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7044,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4695 u51 51),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),Z5547,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2151,Z6386,Z2151,Z2151⟩,⟨Z3495,Z7515,Z3495,Z3495⟩⟩,⟨⟨(R u76 Z585 76),(R Z5010 u60 60),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1461,(R (R Z5750 u56 56) u60 60),Z1461,Z1461⟩,⟨Z2339,Z6636,Z2339,Z2339⟩,Z3735⟩,⟨⟨(R u76 Z795 76),(R (R Z5162 u20 20) u56 56),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1700 65),Z5986,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2719,Z6865,Z2719,Z2719⟩,(R Z4103 u51 51)⟩⟩,⟨⟨⟨Z194,Z4455,Z194,Z194⟩,⟨Z1072,Z5365,Z1072,Z1072⟩,⟨Z1960,Z6202,Z1960,Z1960⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z7179,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4908 u20 20),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1223,(R Z5581 u56 56),Z1223,Z1223⟩,⟨(R Z2210 u59 59),Z6448,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3534,Z7613,Z3534,Z3534⟩⟩,⟨⟨Z621,(R (R Z5048 u51 51) u56 56),Z621,Z621⟩,⟨(R u62 Z1507 62),(R (R Z5781 u51 51) u60 60),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2423,Z6708,Z2423,Z2423⟩,Z3782⟩,⟨⟨(R u1 Z830 1),Z5198,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6026,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u126 Z2807 126),Z6896,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R Z4179 u20 20) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4259,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z901,(R Z5244 u56 56),Z901,Z901⟩,⟨(R u52 (R u36 Z1828 36) 52),Z6070,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨Z2920,Z6939,Z2920,Z2920⟩⟩,⟨⟨Z292,(R Z4583 u60 60),Z292,Z292⟩,⟨Z1114,Z5393,Z1114,Z1114⟩,⟨Z2030,Z6270,Z2030,Z2030⟩,⟨Z3372,Z7300,Z3372,Z3372⟩⟩,⟨⟨(R Z464 u12 12),Z4942,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1279 121),(R Z5627 u51 51),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2240,Z6516,Z2240,Z2240⟩,⟨Z3615,Z7777,Z3615,Z3615⟩⟩,⟨⟨(R Z676 u46 46),(R Z5102 u20 20),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u127 127),(R (R Z5830 u51 51) u60 60),(R (R (R Z1604 u79 79) u91 91) u127 127),(R (R (R Z1604 u79 79) u91 91) u127 127)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6761,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4305 u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z968 u91 91),Z5288,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1885,Z6110,Z1885,Z1885⟩,⟨(R u121 Z2955 121),Z7005,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4633,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),Z5513,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),Z6332,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3445,Z7457,Z3445,Z3445⟩⟩,⟨⟨Z491,Z4981,Z491,Z491⟩,⟨(R u28 (R u27 Z1347 27) 28),(R Z5715 u60 60),(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R Z2289 u100 100),Z6604,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3701,Z7843,Z3701,Z3701⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5146 u20 20) u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5960,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2652,Z6848,Z2652,Z2652⟩,Z3918⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4405,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,(R Z5337 u56 56),Z1046,Z1046⟩,⟨Z1931,Z6168,Z1931,Z1931⟩,⟨(R (R Z3069 u91 91) u127 127),Z7061,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4704 u51 51) u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5552,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6406,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3503,Z7535,Z3503,Z3503⟩⟩,⟨⟨(R u76 Z594 76),(R Z5018 u56 56),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1471 u61 61),Z5757,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2346 u110 110),Z6644,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3741⟩,⟨⟨Z799,(R Z5168 u20 20),Z799,Z799⟩,⟨Z1706,Z5998,Z1706,Z1706⟩,⟨(R (R Z2740 u54 54) u61 61),Z6875,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4108⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4464 u60 60),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R Z5371 u60 60),Z1076,Z1076⟩,⟨Z1969,Z6212,Z1969,Z1969⟩,⟨Z3317,Z7218,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z405 1),(R Z4917 u20 20),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1227,Z5599,Z1227,Z1227⟩,⟨Z2220,Z6464,Z2220,Z2220⟩,⟨Z3548,Z7652,Z3548,Z3548⟩⟩,⟨⟨Z631,(R Z5057 u20 20),Z631,Z631⟩,⟨(R u62 Z1515 62),Z5789,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6716,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3805⟩,⟨⟨(R u65 Z847 65),(R Z5203 u51 51),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,Z6034,Z1765,Z1765⟩,⟨(R Z2821 u114 114),Z6901,(R Z2821 u114 114),(R Z2821 u114 114)⟩,(R (R Z4184 u20 20) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4224,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),Z5224,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1816 u100 100) u103 103),Z6044,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2852,Z6910,Z2852,Z2852⟩⟩,⟨⟨Z247,(R Z4543 u56 56),Z247,Z247⟩,⟨Z1084,Z5378,Z1084,Z1084⟩,⟨(R Z1976 u110 110),Z6232,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3323,Z7257,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z424 65),Z4924,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1232,Z5609,Z1232,Z1232⟩,⟨Z2226,Z6480,Z2226,Z2226⟩,⟨Z3569,Z7662,Z3569,Z3569⟩⟩,⟨⟨(R Z647 u79 79),(R Z5069 u20 20),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1553,(R Z5799 u56 56),Z1553,Z1553⟩,⟨Z2461,Z6731,Z2461,Z2461⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4275,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z912 u114 114),(R Z5266 u60 60),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u36 Z1833 36),Z6082,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6954,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z297,Z4596,Z297,Z297⟩,⟨(R Z1126 u94 94),(R Z5400 u56 56),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2076,Z6300,Z2076,Z2076⟩,⟨Z3385,Z7362,Z3385,Z3385⟩⟩,⟨⟨Z476,(R Z4949 u56 56),Z476,Z476⟩,⟨(R u28 Z1299 28),Z5634,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u36 Z2247 36),Z6532,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3651,Z7788,Z3651,Z3651⟩⟩,⟨⟨Z683,(R (R Z5113 u20 20) u60 60),Z683,Z683⟩,⟨(R u28 Z1611 28),(R (R Z5845 u51 51) u60 60),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2507,Z6784,Z2507,Z2507⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4372,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1008,(R Z5296 u60 60),Z1008,Z1008⟩,⟨Z1902,Z6126,Z1902,Z1902⟩,⟨(R u121 Z2960 121),Z7023,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z334,(R Z4644 u60 60),Z334,Z334⟩,⟨(R u71 Z1163 71),(R Z5519 u60 60),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),Z6360,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3458,Z7465,Z3458,Z3458⟩⟩,⟨⟨(R u76 Z573 76),Z4987,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u28 (R u27 Z1395 27) 28),(R Z5723 u60 60),(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6616,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3713⟩,⟨⟨(R u7 Z725 7),(R Z5153 u20 20),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1677 1),Z5972,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2659,Z6855,Z2659,Z2659⟩,Z4067⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4415 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1054,Z5344,Z1054,Z1054⟩,⟨(R (R Z1949 u46 46) u54 54),Z6182,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7079,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4716 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1213,(R Z5564 u60 60),Z1213,Z1213⟩,⟨(R Z2187 u110 110),Z6420,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3521,Z7597,Z3521,Z3521⟩⟩,⟨⟨Z599,Z5032,Z599,Z599⟩,⟨Z1490,Z5764,Z1490,Z1490⟩,⟨(R u63 Z2407 63),Z6672,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3759⟩,⟨⟨Z804,(R (R Z5176 u20 20) u60 60),Z804,Z804⟩,⟨(R u50 (R u36 Z1726 36) 50),Z6008,(R u50 (R u36 Z1726 36) 50),(R u50 (R u36 Z1726 36) 50)⟩,⟨Z2766,Z6888,Z2766,Z2766⟩,(R Z4124 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4239,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u50 Z873 50),(R Z5233 u60 60),(R u50 Z873 50),(R u50 Z873 50)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z6052,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R (R Z2872 u103 103) u127 127),Z6923,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨Z269,Z4559,Z269,Z269⟩,⟨(R Z1101 u54 54),Z5383,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u7 Z1987 7),Z6246,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3331,Z7265,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z431 65),(R Z4932 u51 51),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5615 u60 60),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2233,Z6500,Z2233,Z2233⟩,⟨Z3586,Z7701,Z3586,Z3586⟩⟩,⟨⟨Z652,(R Z5077 u20 20),Z652,Z652⟩,⟨(R u63 (R u27 Z1566 27) 63),(R Z5812 u60 60),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6751,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4286,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z916 u114 114),(R Z5275 u60 60),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u52 (R u36 Z1837 36) 52),Z6090,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),Z6975,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4614 u60 60),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),(R (R Z5410 u51 51) u60 60),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2080 u103 103),Z6314,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z3417,Z7396,Z3417,Z3417⟩⟩,⟨⟨(R u76 Z480 76),Z4969,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5645 u51 51) u60 60),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u76 Z2272 76),Z6580,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3670,Z7799,Z3670,Z3670⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5122 u20 20) u51 51),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u28 Z1623 28),(R (R Z5863 u51 51) u56 56),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u121 Z2548 121),Z6809,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4390,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5307 u56 56),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R Z1919 u103 103),Z6138,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u121 Z2964 121),Z7040,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4666 u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),Z5542,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z6376,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3473,Z7506,Z3473,Z3473⟩⟩,⟨⟨(R u76 Z579 76),Z5005,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1453,(R Z5736 u60 60),Z1453,Z1453⟩,⟨Z2332,Z6628,Z2332,Z2332⟩,Z3719⟩,⟨⟨(R Z780 u12 12),(R Z5158 u20 20),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1694 65),Z5980,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2663 u116 116),Z6860,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4088⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4450 u51 51),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1064,(R Z5349 u56 56),Z1064,Z1064⟩,⟨Z1954,Z6192,Z1954,Z1954⟩,⟨(R u126 Z3204 126),Z7142,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4724 u56 56) u60 60),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1220,(R Z5577 u51 51),Z1220,Z1220⟩,⟨Z2196,Z6434,Z2196,Z2196⟩,⟨Z3530,Z7605,Z3530,Z3530⟩⟩,⟨⟨Z609,(R Z5039 u56 56),Z609,Z609⟩,⟨(R Z1498 u94 94),(R Z5771 u56 56),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u63 Z2415 63),Z6688,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3776⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5190 u20 20) u56 56) u60 60),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,Z6016,Z1756,Z1756⟩,⟨Z2771,Z6893,Z2771,Z2771⟩,(R Z4160 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4246 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z891,Z5239,Z891,Z891⟩,⟨(R u36 Z1825 36),Z6060,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2907,Z6931,Z2907,Z2907⟩⟩,⟨⟨Z289,Z4574,Z289,Z289⟩,⟨Z1108,(R Z5388 u60 60),Z1108,Z1108⟩,⟨(R u7 Z1995 7),Z6260,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3353,Z7294,Z3353,Z3353⟩⟩,⟨⟨Z458,Z4938,Z458,Z458⟩,⟨(R u121 Z1268 121),(R Z5622 u56 56),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2237,Z6510,Z2237,Z2237⟩,⟨Z3595,Z7771,Z3595,Z3595⟩⟩,⟨⟨Z658,(R Z5084 u20 20),Z658,Z658⟩,⟨(R (R Z1600 u79 79) u91 91),(R Z5821 u60 60),(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨Z2487,Z6758,Z2487,Z2487⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4298,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z964 u91 91),(R Z5283 u60 60),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1874,Z6102,Z1874,Z1874⟩,⟨(R u121 Z2952 121),Z6985,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4630 u51 51),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),Z5510,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),Z6324,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3427,Z7453,Z3427,Z3427⟩⟩,⟨⟨Z484,(R Z4976 u56 56),Z484,Z484⟩,⟨(R u28 (R u27 Z1342 27) 28),(R Z5712 u51 51),(R u28 (R u27 Z1342 27) 28),(R u28 (R u27 Z1342 27) 28)⟩,⟨(R u76 Z2281 76),Z6592,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3675,Z7812,Z3675,Z3675⟩⟩,⟨⟨(R u7 Z710 7),(R Z5138 u20 20),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5954,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u52 (R u50 Z2576 50) 52),Z6820,(R u52 (R u50 Z2576 50) 52),(R u52 (R u50 Z2576 50) 52)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4396,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1032,Z5332,Z1032,Z1032⟩,⟨(R Z1923 u103 103),Z6154,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u121 Z3046 121),Z7055,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4696 u51 51),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,(R Z5548 u56 56),Z1182,Z1182⟩,⟨(R (R Z2157 u46 46) u58 58),Z6390,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3498,Z7516,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z587 76),Z5014,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1464,Z5753,Z1464,Z1464⟩,⟨(R Z2342 u110 110),Z6638,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3737⟩,⟨⟨(R u76 Z796 76),(R (R Z5163 u20 20) u60 60),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1701 65),Z5988,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2731,Z6866,Z2731,Z2731⟩,(R Z4104 u51 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4457 u56 56),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1073,Z5366,Z1073,Z1073⟩,⟨Z1962,Z6206,Z1962,Z1962⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z7185,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4911 u20 20),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1224,(R Z5582 u60 60),Z1224,Z1224⟩,⟨(R Z2212 u59 59),Z6452,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3545,Z7634,Z3545,Z3545⟩⟩,⟨⟨Z623,(R (R Z5049 u51 51) u60 60),Z623,Z623⟩,⟨(R u62 Z1509 62),(R Z5783 u56 56),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2428,Z6713,Z2428,Z2428⟩,Z3783⟩,⟨⟨(R u65 Z840 65),Z5199,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6028,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u126 Z2812 126),Z6897,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4180 u20 20) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4260,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z902,(R Z5245 u60 60),Z902,Z902⟩,⟨(R u36 Z1829 36),Z6074,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6950,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z293,(R Z4584 u60 60),Z293,Z293⟩,⟨Z1115,(R Z5394 u56 56),Z1115,Z1115⟩,⟨(R u36 Z2041 36),Z6272,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3373,Z7320,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z469 76),Z4944,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1280 121),Z5628,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2241,Z6518,Z2241,Z2241⟩,⟨Z3619,Z7778,Z3619,Z3619⟩⟩,⟨⟨(R Z677 u46 46),(R Z5107 u20 20),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),(R Z5832 u56 56),(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6764,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4306 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z969 u91 91),(R Z5290 u60 60),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1888,Z6112,Z1888,Z1888⟩,⟨(R u121 Z2956 121),Z7006,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4634,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),Z5514,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2105,Z6334,Z2105,Z2105⟩,⟨Z3446,Z7458,Z3446,Z3446⟩⟩,⟨⟨Z493,Z4982,Z493,Z493⟩,⟨(R u28 (R u27 Z1349 27) 28),Z5717,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨Z2295,Z6606,Z2295,Z2295⟩,Z3707⟩,⟨⟨(R u7 Z719 7),(R Z5148 u20 20),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,Z5962,Z1659,Z1659⟩,⟨Z2655,Z6849,Z2655,Z2655⟩,(R Z3955 u51 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4406,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1047,(R Z5338 u60 60),Z1047,Z1047⟩,⟨Z1937,Z6172,Z1937,Z1937⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),Z7073,(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4710 u56 56),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5559,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2177,Z6408,Z2177,Z2177⟩,⟨Z3505,Z7536,Z3505,Z3505⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5019 u60 60),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R Z1472 u61 61),(R Z5758 u56 56),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2347,Z6652,Z2347,Z2347⟩,Z3754⟩,⟨⟨Z800,(R (R Z5170 u20 20) u60 60),Z800,Z800⟩,⟨Z1712,Z6000,Z1712,Z1712⟩,⟨(R (R Z2744 u54 54) u61 61),Z6884,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4110 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4524,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,Z5373,Z1077,Z1077⟩,⟨(R Z1971 u110 110),Z6216,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3318,Z7220,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4918 u20 20) u56 56),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1228,Z5600,Z1228,Z1228⟩,⟨Z2221,Z6466,Z2221,Z2221⟩,⟨Z3550,Z7653,Z3550,Z3550⟩⟩,⟨⟨Z632,(R Z5060 u20 20),Z632,Z632⟩,⟨(R u62 Z1516 62),Z5792,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6722,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3806⟩,⟨⟨(R u65 Z849 65),Z5204,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1791 u51 51),Z6036,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨Z2825,Z6902,Z2825,Z2825⟩,Z4200⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38027 ok38027)
