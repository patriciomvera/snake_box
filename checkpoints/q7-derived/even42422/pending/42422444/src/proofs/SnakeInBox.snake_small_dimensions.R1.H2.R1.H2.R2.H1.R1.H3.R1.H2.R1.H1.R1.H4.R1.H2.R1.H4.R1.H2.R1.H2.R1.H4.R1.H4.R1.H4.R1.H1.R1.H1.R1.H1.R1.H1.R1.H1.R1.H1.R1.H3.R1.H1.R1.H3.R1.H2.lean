import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s38194 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 7969759136447480545306) (lf 57349)) (node (lf 125355869642884) (lf 1116978477548142616) (lf 125355869642884) (lf 125355869642884)) (node (lf 99739700883462732043010058) (lf 109963645616186) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071984270166769830) (lf 747682209665957914) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 42334217805837) (lf 123154362794008) (lf 7305676356389798494246) (lf 42334217805837)) (node (lf 3288719399) (lf 123152416636952) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573321) (lf 13422477384) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007251) (lf 114361558433872) (lf 2007251) (lf 2007251))) (node (node (lf 10403111059) (lf 1116987274648551468) (lf 1071984267011932264) (lf 10403111059)) (node (lf 1531963) (lf 954848890023739420) (lf 1531963) (lf 1531963)) (node (lf 103971162662587912732344344) (lf 1035947767908483158) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3227925) (lf 765688905285763084) (lf 3227925) (lf 3227925))) (node (node (lf 103914386137229) (lf 1008918476045942860) (lf 103914386137229) (lf 103914386137229)) (node (lf 13624729795) (lf 125351037157416) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738600517712) (lf 792714906532446228) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473723) (lf 1044916484389994516) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335429) (lf 3162479) (lf 972874282441244704) (lf 1335429)) (node (lf 1333122667527872548) (lf 11543085080) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 44535388921869) (lf 1008908577555529786) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282196222757367775272) (lf 118756383326240) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 7527046286980775231620) (lf 837755296490422283) (lf 8781541983078813581350) (lf 7527046286980775231620)) (node (lf 12819226791) (lf 1026906483658653724) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 116561923440716) (lf 14295916739) (lf 14295916739)) (node (lf 206716307161176) (lf 936857583271673926) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 116558702747794) (lf 981886979388424203) (lf 116558702747794) (lf 116558702747794)) (node (lf 846779546229620890) (lf 8412724189696705167388) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 52232909840411) (lf 1008926170412744794) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 7453232280287582666764) (lf 3277083) (lf 3277083))) (node (node (lf 6375858207) (lf 119852807929863) (lf 6375858207) (lf 6375858207)) (node (lf 97926681115943860034904068) (lf 136347495776296) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6778806307) (lf 118759604838488) (lf 6778806307) (lf 6778806307)) (node (lf 3227973) (lf 101165002424340) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 6494019616045590200356) (lf 2483200005)) (node (lf 26941055131661) (lf 1008916274136809496) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 136351925076026) (lf 1695823) (lf 1695823)) (node (lf 109412288176132714901618730) (lf 792724803009511462) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1302667) (lf 10470121500) (lf 7674755355251759988778) (lf 1302667)) (node (lf 864788446912544912) (lf 7527109337371195686940) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 134154714497172) (lf 123158993305676) (lf 134154714497172) (lf 134154714497172)) (node (lf 1941693) (lf 1044957168468295774) (lf 1941693) (lf 1941693))) (node (node (lf 1269787) (lf 981890277923356683) (lf 1269787) (lf 1269787)) (node (lf 106115691405471) (lf 11543085096) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241869909) (lf 136354743648356) (lf 6241869909) (lf 6241869909)) (node (lf 3260711) (lf 1044936278015803404) (lf 3260711) (lf 3260711))) (node (node (lf 87046201075363972919787536) (lf 1026943869403299936) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1035941177416278150) (lf 8043699245025388494892) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13134568226422340206628) (lf 972854494453497868) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3211601) (lf 936831191234117654) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1630343) (lf 9060024344) (lf 891813892295540772) (lf 1630343)) (node (lf 130303739125901) (lf 116555346771992) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972619) (lf 12885770304) (lf 14966972619) (lf 14966972619)) (node (lf 13503516619794991923246) (lf 936842190108885034) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5436219409) (lf 1138728) (lf 8560181059691454447664) (lf 5436219409)) (node (lf 12819308723) (lf 8043681221830785957916) (lf 12819308723) (lf 12819308723)) (node (lf 66526963769431) (lf 8412697198885266473044) (lf 66526963769431) (lf 66526963769431)) (node (lf 3449251) (lf 8191020978444014092300) (lf 3449251) (lf 3449251))) (node (node (lf 8043618172539944263818) (lf 109960491614280) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 175926223028272) (lf 112155958018088) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913148743045081579550) (lf 134703731507274) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3457325) (lf 693635711039127572) (lf 3457325) (lf 3457325))) (node (node (lf 8338730055520019054755) (lf 136348502524010) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119310502125705) (lf 123156845821996) (lf 119310502125705) (lf 119310502125705)) (node (lf 61029808136231) (lf 693636815114158102) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391835) (lf 101165404782618) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155655) (lf 3457381) (lf 8560262112390119358490) (lf 155655)) (node (lf 10847144907794660253702) (lf 116553870016536) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 113813212455107) (lf 8265060181606887161914) (lf 113813212455107) (lf 113813212455107)) (node (lf 57731273498697) (lf 891797397742075930) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81000834017453136398098442) (lf 125351036649483) (lf 7674638259462424887334) (lf 81000834017453136398098442)) (node (lf 4228243499) (lf 15301640216) (lf 4228243499) (lf 4228243499)) (node (lf 123709085524113) (lf 123158724870216) (lf 123709085524113) (lf 123709085524113)) (node (lf 1728691) (lf 130854232850542) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 900822189115768890) (lf 7674737351848366751806) (lf 14161240211)) (node (lf 11585104751532957909018) (lf 1008892084881113116) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 136904298930389) (lf 1035951066443415638) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211543) (lf 891789696731185164) (lf 3211543) (lf 3211543))) (node (node (lf 846763051944411276) (lf 1117004866834595916) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235375299) (lf 136347495612456) (lf 15235375299) (lf 15235375299)) (node (lf 12986944728738332016672) (lf 1103509461987557396) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3211583) (lf 828752501322055700) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1597575) (lf 3482023) (lf 127555697704992) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 981886979388424216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132727140421) (lf 12482953274) (lf 51132727140421) (lf 51132727140421)) (node (lf 136904835899593) (lf 765702105733611556) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 647185) (lf 918820094950866972) (lf 828759099868315690) (lf 647185)) (node (lf 1450033) (lf 6862963500321660567580) (lf 1450033) (lf 1450033)) (node (lf 981901281160872082) (lf 1026932871938097228) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 136905574121656) (lf 1071965572093034566) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1237015) (lf 102261695397899) (lf 1237015) (lf 1237015)) (node (lf 12685107357) (lf 9150593952646429409308) (lf 12685107357) (lf 12685107357)) (node (lf 104576584816600607743361050) (lf 126458467762266) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3391773) (lf 7453250294686092181516) (lf 3391773) (lf 3391773))) (node (node (lf 12819095703) (lf 125353386082390) (lf 12819095703) (lf 12819095703)) (node (lf 56630687883331) (lf 837764095804915756) (lf 56630687883331) (lf 56630687883331)) (node (lf 15369789603) (lf 675616919046504460) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 1044936278552674324) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 7969759141945038684196) (lf 10000343173)) (node (lf 59926672416781) (lf 954875276826345496) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449747535) (lf 7822338327135587500096) (lf 7449747535) (lf 7449747535)) (node (lf 7315742765) (lf 891803994811842598) (lf 7315742765) (lf 7315742765))) (node (node (lf 1433735) (lf 105562176487464) (lf 8560262121186212380714) (lf 1433735)) (node (lf 483379) (lf 8412553052910864777244) (lf 483379) (lf 483379)) (node (lf 48934106488855) (lf 9150611993433217990732) (lf 48934106488855) (lf 48934106488855)) (node (lf 1949886) (lf 666609712812425228) (lf 1949886) (lf 1949886))) (node (node (lf 85232590831888008332066826) (lf 1026926277217255488) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581247) (lf 1008908577555300392) (lf 1581247) (lf 1581247)) (node (lf 6510321741) (lf 134699570757644) (lf 6510321741) (lf 6510321741)) (node (lf 3424553) (lf 1044912086343778316) (lf 3424553) (lf 3424553))) (node (node (lf 2886000675) (lf 15033524320) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964805) (lf 112161729380396) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108474425509) (lf 693635715602530324) (lf 128108474425509) (lf 128108474425509)) (node (lf 3342673) (lf 7674584207470803320854) (lf 3342673) (lf 3342673)))) (node (node (node (lf 109960357789828) (lf 105562176487448) (lf 891802890871013412) (lf 109960357789828)) (node (lf 103915728511117) (lf 123151745466392) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040845519) (lf 918844280918343752) (lf 16040845519) (lf 16040845519)) (node (lf 1007735) (lf 101166882029616) (lf 1007735) (lf 1007735))) (node (node (lf 11879456905) (lf 918828887084204043) (lf 111063023042628) (lf 11879456905)) (node (lf 12819308695) (lf 918820091662532636) (lf 12819308695) (lf 12819308695)) (node (lf 66526426882073) (lf 8412724220483030745172) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244301) (lf 6493929530858903093260) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236565) (lf 1035937874518523976) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389105) (lf 112157300195368) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321423) (lf 134705073684574) (lf 15101321423) (lf 15101321423)) (node (lf 3260721) (lf 8781343814799604269076) (lf 3260721) (lf 3260721))) (node (node (lf 55528357437477) (lf 85764591550488) (lf 55528357437477) (lf 55528357437477)) (node (lf 128107132035209) (lf 9150611975841031946284) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108608643271) (lf 765694409152217110) (lf 128108608643271) (lf 128108608643271)) (node (lf 3539291) (lf 972862187813208090) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548875) (lf 3178857) (lf 1044925280483049504) (lf 548875)) (node (lf 15503581351) (lf 864785690750451736) (lf 15503581351) (lf 15503581351)) (node (lf 8043708269824413548682) (lf 954865381355978810) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 57731273269289) (lf 90169080578080) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 95118293049477) (lf 1105944) (lf 909828290939273254) (lf 95118293049477)) (node (lf 7449600047) (lf 774704900767809564) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322158224) (lf 126457259802696) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007253) (lf 108860778528836) (lf 2007253) (lf 2007253))) (node (node (lf 1946361877) (lf 954865384644313146) (lf 8781560015069509140550) (lf 1946361877)) (node (lf 103916399583387) (lf 10469687324) (lf 103916399583387) (lf 103916399583387)) (node (lf 123159866671304) (lf 125351439925334) (lf 123159866671304) (lf 123159866671304)) (node (lf 3326231) (lf 6125057699778824273932) (lf 3326231) (lf 3326231))) (node (node (lf 2214846487) (lf 1008922874092453972) (lf 2214846487) (lf 2214846487)) (node (lf 46734412161093) (lf 1026943867054456872) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709958062288) (lf 134705744511008) (lf 123709958062288) (lf 123709958062288)) (node (lf 3350935) (lf 828753600833699860) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3252619) (lf 972891874627551264) (lf 1335443)) (node (lf 102815948431523) (lf 954868679756480536) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724082829) (lf 119859250413626) (lf 114912724082829) (lf 114912724082829)) (node (lf 136355080093896) (lf 891802895300214820) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 647199) (lf 954848892238331932) (lf 891813892698193962) (lf 647199)) (node (lf 11215841098488869093392) (lf 7822194192156302082076) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544200349672429731908) (lf 8265123241897275113548) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1007707) (lf 1044946173352017994) (lf 1007707) (lf 1007707))) (node (node (lf 10256777031044682629126) (lf 1116994971229945914) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 864795044787617948) (lf 1116978477548781596) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 122610245001371) (lf 9150612004428334268512) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178785) (lf 8560054939110678544396) (lf 3178785) (lf 3178785))) (node (node (lf 35736342732825) (lf 1138774) (lf 35736342732825) (lf 35736342732825)) (node (lf 98531217821735768226848774) (lf 8265006130714777223212) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1876069) (lf 747674513084563468) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 909808493555908628) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074183301) (lf 3539325) (lf 792723698934480932) (lf 11074183301)) (node (lf 11068532857727317475340) (lf 1026932871938015256) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6375989319) (lf 116561118134336) (lf 6375989319) (lf 6375989319)) (node (lf 15906676941) (lf 999890385868931110) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695919) (lf 9060401192) (lf 936849889374634032) (lf 1695919)) (node (lf 1466531) (lf 7822284264148849655836) (lf 1466531) (lf 1466531)) (node (lf 103367511432038939215151126) (lf 136353133035596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162371) (lf 6493920523659648335884) (lf 3162371) (lf 3162371))) (node (node (lf 120407194837147) (lf 12885426187) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325087) (lf 1008911876090232872) (lf 12819325087) (lf 12819325087)) (node (lf 6241755165) (lf 134701181370404) (lf 6241755165) (lf 6241755165)) (node (lf 3195179) (lf 8781559983183671934988) (lf 3195179) (lf 3195179))) (node (node (lf 11476967587) (lf 15301640203) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745223) (lf 9150539918246993887276) (lf 57730333745223) (lf 57730333745223)) (node (lf 9003074085041039229092) (lf 792714907404861460) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473749) (lf 792716002353086486) (lf 3473749) (lf 3473749)))) (node (node (node (lf 221195) (lf 112155286503435) (lf 8560181053094384680996) (lf 221195)) (node (lf 6936768500368374268044) (lf 136347495612440) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750395921) (lf 112163608428616) (lf 53331750395921) (lf 53331750395921)) (node (lf 1007715) (lf 936845488643768368) (lf 1007715) (lf 1007715))) (node (node (lf 1204243) (lf 94563771711499) (lf 1044943977549987910) (lf 1204243)) (node (lf 12819161239) (lf 918820093004709916) (lf 12819161239) (lf 12819161239)) (node (lf 66526426865737) (lf 125358553464916) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162383) (lf 828747003226963980) (lf 3162383) (lf 3162383))) (node (node (lf 10477894764999764770828) (lf 13422911560) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115624304816) (lf 981901273039798312) (lf 106115624304816) (lf 106115624304816)) (node (lf 1008928926708908190) (lf 666609718919331852) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391797) (lf 792714901499150356) (lf 3391797) (lf 3391797))) (node (node (lf 6778298373) (lf 954848888546885656) (lf 6778298373) (lf 6778298373)) (node (lf 1044949476249747592) (lf 136350985551916) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 128108608413863) (lf 891795198718820374) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277151) (lf 828753601236353050) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359083) (lf 909820588183601184) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 94563771711512) (lf 57727649128487) (lf 57727649128487)) (node (lf 981897982089117834) (lf 954865382698156090) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66527500509225) (lf 9127362592) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 6346382602072256233604) (lf 85771235426332) (lf 1044936279760633894) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 954848888546983964) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 8043735291414593568844) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 122054918258756) (lf 2039929) (lf 2039929))) (node (node (lf 83418980732527781374738436) (lf 102263641784378) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 102816351084699) (lf 8486484144393913319452) (lf 102816351084699) (lf 102816351084699)) (node (lf 1117015867454554312) (lf 15435874390) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3522841) (lf 7969732107153134878732) (lf 3522841) (lf 3522841))) (node (node (lf 4228112411) (lf 14227767303) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 15301640232) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 1103509463061299236) (lf 1859683) (lf 1859683)) (node (lf 3522881) (lf 7674611227969055965204) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1089541) (lf 3449251) (lf 828753601907441700) (lf 1089541)) (node (lf 837764100167843978) (lf 12885426200) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114362968260748) (lf 125356808634426) (lf 114362968260748) (lf 114362968260748)) (node (lf 109412288176133265261609034) (lf 999889286357303332) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1187975) (lf 1008892084880637963) (lf 909820588183814186) (lf 1187975)) (node (lf 106114751766673) (lf 8412490002516081475612) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544200349672429617172) (lf 9150566957436944203852) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 893021) (lf 1071971069651173456) (lf 893021) (lf 893021))) (node (node (lf 48929945346069) (lf 954868683447631936) (lf 48929945346069) (lf 48929945346069)) (node (lf 11732417495893935505438) (lf 94563771711528) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122060489179290) (lf 136354475212896) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326241) (lf 8560081960708442816524) (lf 3326241) (lf 3326241))) (node (node (lf 53330676293657) (lf 1026940570868416602) (lf 53330676293657) (lf 53330676293657)) (node (lf 127007486173379) (lf 900814489246040108) (lf 127007486173379) (lf 127007486173379)) (node (lf 59930430971941) (lf 76974941306892) (lf 59930430971941) (lf 59930430971941)) (node (lf 3260747) (lf 7969930269934786052116) (lf 3260747) (lf 3260747)))) (node (node (node (lf 581639) (lf 9060401163) (lf 8191147092427720228900) (lf 581639)) (node (lf 130304007577771) (lf 981901273039798296) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448519) (lf 1008911876761583680) (lf 14027448519) (lf 14027448519)) (node (lf 1957999) (lf 101166479376426) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 126453166161960) (lf 936845484885573680) (lf 3288473613)) (node (lf 20669939748) (lf 105563585773596) (lf 20669939748) (lf 20669939748)) (node (lf 48934106603593) (lf 1035944469373567060) (lf 48934106603593) (lf 48934106603593)) (node (lf 3252619) (lf 7305577262904345001996) (lf 3252619) (lf 3252619))) (node (node (lf 102815008776339) (lf 918844284475113544) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564847) (lf 1116998268757737512) (lf 1564847) (lf 1564847)) (node (lf 53332690001951) (lf 16443179144) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326251) (lf 675621310113693716) (lf 3326251) (lf 3326251))) (node (node (lf 12013854883) (lf 15436177510) (lf 12013854883) (lf 12013854883)) (node (lf 57730333810761) (lf 1116987273641639980) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892455) (lf 936830095480979476) (lf 1892455) (lf 1892455)) (node (lf 3178841) (lf 936849887629803542) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1269899) (lf 9060401176) (lf 8560226089090658467876) (lf 1269899)) (node (lf 8707709974640019669132) (lf 14630469656) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396644407632502259728) (lf 8412670170690432434248) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 811059) (lf 104465953783870) (lf 811059) (lf 811059))) (node (node (lf 10134659219) (lf 94567328989228) (lf 1044946176573243466) (lf 10134659219)) (node (lf 104465954029718) (lf 8043735265026314502172) (lf 104465954029718) (lf 104465954029718)) (node (lf 53332287234073) (lf 1117009263874359380) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293455) (lf 7674539165976971395084) (lf 3293455) (lf 3293455))) (node (node (lf 10478164982626875768844) (lf 112155958018059) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 4765294659) (lf 14227767336) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 693635714730115092) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522869) (lf 891794094777696276) (lf 3522869) (lf 3522869))) (node (node (lf 125355869642914) (lf 1026906483658555416) (lf 125355869642914) (lf 125355869642914)) (node (lf 1663051) (lf 864793388808405050) (lf 1663051) (lf 1663051)) (node (lf 131407143297191) (lf 999881589775908886) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408225) (lf 7010528444612839030810) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155653) (lf 3375461) (lf 8560054946807259938842) (lf 155653)) (node (lf 1368103) (lf 94560953106456) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 9150485882748046737466) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071983720075411622) (lf 765696608175472666) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 80999653353768227677749252) (lf 123151744958475) (lf 8781415882289246978086) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 15033171992) (lf 4228259887) (lf 4228259887)) (node (lf 123709085556937) (lf 1117002666804428872) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007219) (lf 118759604944984) (lf 2007219) (lf 2007219))) (node (node (lf 12013723795) (lf 864793392096739386) (lf 891817184522174526) (lf 12013723795)) (node (lf 34638576050203) (lf 116558702215196) (lf 34638576050203) (lf 34638576050203)) (node (lf 103972048106303450790821912) (lf 119853881704534) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3277077) (lf 792710503452639244) (lf 3277077) (lf 3277077))) (node (node (lf 86321998758028) (lf 112157300195339) (lf 86321998758028) (lf 86321998758028)) (node (lf 14161600707) (lf 126450683002920) (lf 14161600707) (lf 14161600707)) (node (lf 106389051217826615441096736) (lf 134700107071508) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3506491) (lf 1071938082556870676) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597573) (lf 3285391) (lf 1044931877552914464) (lf 1597573)) (node (lf 1400875) (lf 1116987273641295896) (lf 1400875) (lf 1400875)) (node (lf 51132458688581) (lf 1026922976333447226) (lf 51132458688581) (lf 51132458688581)) (node (lf 136904835916005) (lf 122054918258720) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 139275) (lf 837755301926486044) (lf 8781559997477323096102) (lf 139275)) (node (lf 16040452263) (lf 1035913683047612444) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 9150539935839179931724) (lf 14295916691) (lf 14295916691)) (node (lf 206716307046488) (lf 972886380290703430) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 116558232961156) (lf 1008908580441292858) (lf 116558232961156) (lf 116558232961156)) (node (lf 855786745484361882) (lf 8486511165991677591580) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 104576584825608357357961290) (lf 123159932829786) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293467) (lf 828755799320117260) (lf 3293467) (lf 3293467))) (node (node (lf 10671579287) (lf 119855827861590) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 16643981352) (lf 1630279) (lf 1630279)) (node (lf 7181492323) (lf 134705745166440) (lf 7181492323) (lf 7181492323)) (node (lf 3260741) (lf 891813891221798932) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 828755800930730020) (lf 4630683653)) (node (lf 24741897609229) (lf 1026930672914726936) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 7822320312737077985344) (lf 5436465227) (lf 5436465227)) (node (lf 1941613) (lf 101166210940966) (lf 1941613) (lf 1941613))) (node (node (lf 1433739) (lf 1116978478555529244) (lf 7969903260431649685546) (lf 1433739)) (node (lf 105564995960976) (lf 7822257242551085383708) (lf 105564995960976) (lf 105564995960976)) (node (lf 134154915848340) (lf 8486529206778466173004) (lf 134154915848340) (lf 134154915848340)) (node (lf 16376496316) (lf 1071984263790706792) (lf 16376496316) (lf 16376496316))) (node (node (lf 50031738724379) (lf 981890281211904064) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575611) (lf 1116987273641295912) (lf 12953575611) (lf 12953575611)) (node (lf 6241869901) (lf 15435907174) (lf 6241869901) (lf 6241869901)) (node (lf 3309863) (lf 7453340366678639755276) (lf 3309863) (lf 3309863))) (node (node (lf 1335331) (lf 1035951068658057312) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 8265060173910305767468) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13134550210374361710628) (lf 999876092217769996) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3244369) (lf 972859988789952534) (lf 3244369) (lf 3244369)))) (node (node (node (lf 110510650499205) (lf 94560952975371) (lf 936849888569327652) (lf 110510650499205)) (node (lf 103915728511141) (lf 14227767320) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714443) (lf 1116998268758081600) (lf 16040714443) (lf 16040714443)) (node (lf 16040911055) (lf 972870987127914538) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731940489) (lf 136348770959400) (lf 8560226095687728234544) (lf 9731940489)) (node (lf 12416606375) (lf 8265042150715703230492) (lf 12416606375) (lf 12416606375)) (node (lf 53332287348761) (lf 981901274113589332) (lf 53332287348761) (lf 53332287348761)) (node (lf 3514795) (lf 8559955859918876213260) (lf 3514795) (lf 3514795))) (node (node (lf 8043618171440365453450) (lf 981894675969933323) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 175926223028256) (lf 981896874993221672) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025195727) (lf 134704134160464) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178801) (lf 7305604288900155785236) (lf 3178801) (lf 3178801))) (node (node (lf 1351717) (lf 16644104312) (lf 1351717) (lf 1351717)) (node (lf 128106595147913) (lf 9150593961442522431532) (lf 128106595147913) (lf 128106595147913)) (node (lf 108203214782563847118798886) (lf 82472499150870) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440987) (lf 84666959003674) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548871) (lf 3506533) (lf 747687700647411744) (lf 548871)) (node (lf 10847144907794593103878) (lf 123151745089560) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416455883) (lf 8412634134196832010298) (lf 120410416455883) (lf 120410416455883)) (node (lf 57731273498665) (lf 909811796251590682) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 95118293082253) (lf 126452897726488) (lf 855785095410728998) (lf 95118293082253)) (node (lf 7449468971) (lf 15435874328) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322191048) (lf 9150593976835685220424) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 134155586912434) (lf 104462732001342) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 7748434236364146507923) (lf 900822189384204346) (lf 7969885257028256448574) (lf 7748434236364146507923)) (node (lf 11585104751532957843482) (lf 1026906483659030556) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 136903762026697) (lf 15033172054) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227927) (lf 909804095509102604) (lf 3227927) (lf 3227927))) (node (node (lf 103364630315148) (lf 116554004594699) (lf 103364630315148) (lf 103364630315148)) (node (lf 1017928978064261315) (lf 1008926169741606952) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 12986944727638820388896) (lf 1103509462121775126) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3244351) (lf 7674584206371291693076) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1204363) (lf 3359091) (lf 118753161936928) (lf 1204363)) (node (lf 90068884532267570048622602) (lf 102261695397912) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388872717) (lf 8265123232001670463546) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117020816129425608) (lf 792723703497883684) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 253963) (lf 918820090991050763) (lf 7969786166841337839658) (lf 253963)) (node (lf 35737416605737) (lf 7084324429206577840156) (lf 35737416605737) (lf 35737416605737)) (node (lf 1744981) (lf 1035940071327055948) (lf 1744981) (lf 1744981)) (node (lf 136905573990584) (lf 936859782294929482) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10256524826167014998022) (lf 102263910383674) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953559213) (lf 125354795368476) (lf 12953559213) (lf 12953559213)) (node (lf 104576584825607806998102042) (lf 14630600794) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3440925) (lf 7674611223571009454092) (lf 3440925) (lf 3440925))) (node (node (lf 14966579351) (lf 125353654517846) (lf 14966579351) (lf 14966579351)) (node (lf 98530627489893313900199942) (lf 102266124582956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007363) (lf 693631317556019212) (lf 15504007363) (lf 15504007363)) (node (lf 3227975) (lf 1071957876316946452) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074084997) (lf 3441021) (lf 8560054952304818077732) (lf 11074084997)) (node (lf 59926403915789) (lf 112155958018072) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302214727) (lf 918839884214009920) (lf 5302214727) (lf 5302214727)) (node (lf 7315693645) (lf 909818393321357350) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695879) (lf 109955994943499) (lf 8781695107665167712298) (lf 1695879)) (node (lf 417827) (lf 837755299711893532) (lf 417827) (lf 417827)) (node (lf 52232641372183) (lf 126457528238156) (lf 52232641372183) (lf 52232641372183)) (node (lf 1818814) (lf 6051198665889813790732) (lf 1818814) (lf 1818814))) (node (node (lf 85232590957989897410068490) (lf 1035933476472012864) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953575599) (lf 102261695397928) (lf 12953575599) (lf 12953575599)) (node (lf 6510321693) (lf 134700107628564) (lf 6510321693) (lf 6510321693)) (node (lf 3457321) (lf 7453376395475658784780) (lf 3457321) (lf 3457321))) (node (node (lf 3422871587) (lf 1117015860944044039) (lf 3422871587) (lf 3422871587)) (node (lf 57729259987013) (lf 8043735273822407524396) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307497681061) (lf 81372987523092) (lf 130307497681061) (lf 130307497681061)) (node (lf 3375445) (lf 8560027923010472411158) (lf 3375445) (lf 3375445)))) (node (node (node (lf 109960827576454) (lf 105557411430411) (lf 936838887815807012) (lf 109960827576454)) (node (lf 130304007577741) (lf 125351037157400) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 8043699260418551283784) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 96766150606896) (lf 974947) (lf 974947))) (node (node (lf 14026940553) (lf 954857684640038923) (lf 114361557975108) (lf 14026940553)) (node (lf 12416508055) (lf 8043699236229295472668) (lf 12416508055) (lf 12416508055)) (node (lf 53332287332425) (lf 8486511196778003169364) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260685) (lf 7969669056758351577100) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236557) (lf 13422362631) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115557171377) (lf 13690830888) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321375) (lf 134705744773224) (lf 15101321375) (lf 15101321375)) (node (lf 3309873) (lf 738671705165398036) (lf 3309873) (lf 3309873))) (node (node (lf 2751766533) (lf 774704900767711256) (lf 2751766533) (lf 2751766533)) (node (lf 128107668906121) (lf 126455380754476) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108608643239) (lf 792716006916489238) (lf 128108608643239) (lf 128108608643239)) (node (lf 3162463) (lf 6125057707475405668378) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 286739) (lf 3228009) (lf 792724797103849504) (lf 286739)) (node (lf 1035923583015338118) (lf 900814488306286616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 927853687049044106) (lf 8043735281518988918842) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 66527500738633) (lf 91268592222240) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 112710479093893) (lf 196619) (lf 936849888703545382) (lf 112710479093893)) (node (lf 11879702699) (lf 837755296490520604) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229187940496) (lf 13422641224) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8121147495) (lf 111059801817156) (lf 8121147495) (lf 8121147495))) (node (node (lf 46731190542357) (lf 954865381221548043) (lf 8560262138778398425162) (lf 46731190542357)) (node (lf 105015911276715) (lf 1116978477548617756) (lf 105015911276715) (lf 105015911276715)) (node (lf 136354476007636) (lf 15301640278) (lf 136354476007636) (lf 136354476007636)) (node (lf 3408153) (lf 6493992581253686394892) (lf 3408153) (lf 3408153))) (node (node (lf 4228128799) (lf 1026937269984591883) (lf 4228128799) (lf 4228128799)) (node (lf 55530505183301) (lf 123152416636968) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101313240) (lf 127551604064288) (lf 15101313240) (lf 15101313240)) (node (lf 3408193) (lf 7674593213570546450452) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597587) (lf 3375481) (lf 999913472794427424) (lf 1597587)) (node (lf 6862972516324592599178) (lf 105558888153112) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886871693) (lf 9150566947541339553850) (lf 130305886871693) (lf 130305886871693)) (node (lf 136355080077512) (lf 909817293809729572) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 647215) (lf 85767678558219) (lf 909828291207708714) (lf 647215)) (node (lf 11215908654132681342992) (lf 774704903586414620) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544200349672429731860) (lf 8412697194487219961932) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1007675) (lf 972891877848842320) (lf 1007675) (lf 1007675))) (node (node (lf 10671546515) (lf 900825487650652224) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 136349911810076) (lf 1564735) (lf 1564735)) (node (lf 120410684874907) (lf 126458870415456) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211553) (lf 828759097855049740) (lf 3211553) (lf 3211553))) (node (node (lf 53328528777241) (lf 136348502523990) (lf 53328528777241) (lf 53328528777241)) (node (lf 98531217821735768159698950) (lf 8412580083304722071596) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731139264549) (lf 765688911594078220) (lf 57731139264549) (lf 57731139264549)) (node (lf 3162443) (lf 936830091722784788) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1105927) (lf 3383707) (lf 7305703376888051138596) (lf 1105927)) (node (lf 11068532859376786243596) (lf 112157300195352) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449731143) (lf 12885606464) (lf 7449731143) (lf 7449731143)) (node (lf 15906676909) (lf 1044926382142717990) (lf 15906676909) (lf 15906676909))) (node (node (lf 7600842271574581133446) (lf 119852807553035) (lf 972878686393663536) (lf 7600842271574581133446)) (node (lf 1466515) (lf 864776896133988380) (lf 1466515) (lf 1466515)) (node (lf 103367511405016791359471638) (lf 981901273039814740) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3187075) (lf 828743704692031500) (lf 3187075) (lf 3187075))) (node (node (lf 102814874558611) (lf 1116998269764829248) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564859) (lf 1026926274868150312) (lf 1564859) (lf 1564859)) (node (lf 1826911) (lf 134701315588134) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 8560226075896518934540) (lf 3244331) (lf 3244331))) (node (node (lf 12013838499) (lf 1117018060974129252) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852101) (lf 1008900880974135340) (lf 48933703852101) (lf 48933703852101)) (node (lf 1099005867797004452) (lf 101165002981396) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3490133) (lf 7305703369191469744150) (lf 3490133) (lf 3490133)))) (node (node (node (lf 352267) (lf 116557292929048) (lf 8560199067492894195748) (lf 352267)) (node (lf 8707709976289488486564) (lf 1008926169741606936) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 101553310987325458780586000) (lf 9150503904843137646664) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007699) (lf 972874285662797872) (lf 1007699) (lf 1007699))) (node (node (lf 1543675923) (lf 981879282806915083) (lf 1071965575314260038) (lf 1543675923)) (node (lf 104465954128038) (lf 112160655638556) (lf 104465954128038) (lf 104465954128038)) (node (lf 48933972287513) (lf 9150611997831264501844) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211535) (lf 693631312992616460) (lf 3211535) (lf 3211535))) (node (node (lf 10478164982626875818004) (lf 1117002668079775816) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115624272048) (lf 1008922871206674472) (lf 106115624272048) (lf 106115624272048)) (node (lf 1843297) (lf 792710508485935116) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 101165002129428) (lf 3424565) (lf 3424565))) (node (node (lf 125905692565667) (lf 85767678558232) (lf 125905692565667) (lf 125905692565667)) (node (lf 1044953874296258696) (lf 7379562422871689527354) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 131407143526599) (lf 909809597228335126) (lf 131407143526599) (lf 131407143526599)) (node (lf 3318163) (lf 7305658335394219212826) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3391851) (lf 96761587040288) (lf 1106053)) (node (lf 57727649128485) (lf 981879282806915096) (lf 57727649128485) (lf 57727649128485)) (node (lf 1679437) (lf 116560715481146) (lf 1679437) (lf 1679437)) (node (lf 13282196222757368004680) (lf 108860778528800) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 7526974222789667537028) (lf 774704906874748956) (lf 1071957877524906022) (lf 7526974222789667537028)) (node (lf 11745452199) (lf 85767678656540) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 8265096220299510841420) (lf 6107619411) (lf 6107619411)) (node (lf 66528440295513) (lf 127552476479556) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 117108525670547) (lf 102260353220619) (lf 117108525670547) (lf 117108525670547)) (node (lf 855787295844221098) (lf 981870487788011548) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1794139) (lf 868438) (lf 1794139) (lf 1794139)) (node (lf 3162395) (lf 8560027917512914272268) (lf 3162395) (lf 3162395))) (node (node (lf 6375596059) (lf 14227767307) (lf 6375596059) (lf 6375596059)) (node (lf 97926090784102505085681668) (lf 1117018059967332392) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913040483) (lf 1044925281758674980) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 7969759133148945661972) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3473785) (lf 747687702660694052) (lf 1409392645)) (node (lf 837765199679471754) (lf 918844280247222296) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1062963875027697804) (lf 9150611983537613340730) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 109412288176133265261609002) (lf 1044925282631090212) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1302673) (lf 1026906486007955484) (lf 972870983906525226) (lf 1302673)) (node (lf 864788446912544912) (lf 8486276978811053899804) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311307530389) (lf 8412724216084984234060) (lf 119311307530389) (lf 119311307530389)) (node (lf 208915397443676) (lf 999917873659625560) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 48930482233367) (lf 105562176667712) (lf 48930482233367) (lf 48930482233367)) (node (lf 1432179870104141854) (lf 1008900880973791272) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 120410617757850) (lf 126459138850916) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162407) (lf 101164465553420) (lf 3162407) (lf 3162407))) (node (node (lf 87045020344130017658339344) (lf 1026940568519524363) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 927851487757353094) (lf 109962706092076) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 57731139018789) (lf 891789701160681484) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293515) (lf 8191291198819703324692) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1122439) (lf 85770966892568) (lf 8560081973902582349860) (lf 1122439)) (node (lf 103915460059301) (lf 1008922871206674456) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966989007) (lf 123158187999296) (lf 14966989007) (lf 14966989007)) (node (lf 61030076833871) (lf 93467615723562) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5435957261) (lf 327687) (lf 1044931877553078320) (lf 5435957261)) (node (lf 20669939732) (lf 7527172387765978988572) (lf 20669939732) (lf 20669939732)) (node (lf 66526426882133) (lf 116555346788436) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260675) (lf 7453151215494289850380) (lf 3260675) (lf 3260675))) (node (node (lf 120409073868947) (lf 954873077803057159) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564831) (lf 1026930672914726952) (lf 1564831) (lf 1564831)) (node (lf 105784551419033653416149022) (lf 134702926200894) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375405) (lf 693635708623208468) (lf 3375405) (lf 3375405))) (node (node (lf 15235080355) (lf 1117019160754192486) (lf 15235080355) (lf 15235080355)) (node (lf 119311039013063) (lf 8265123224305089069100) (lf 119311039013063) (lf 119311039013063)) (node (lf 61029942616135) (lf 972858892500008980) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211609) (lf 1044936278686892054) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1400971) (lf 119852807421959) (lf 8560262117887677497380) (lf 1400971)) (node (lf 8707709976289488437388) (lf 1117012562409111576) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396644407632368042000) (lf 116561655005256) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 679987) (lf 12349145156) (lf 679987) (lf 679987))) (node (node (lf 10403094675) (lf 11543830572) (lf 972891881070067792) (lf 10403094675)) (node (lf 104465551376534) (lf 8265096193911231774748) (lf 104465551376534) (lf 104465551376534)) (node (lf 66526963769369) (lf 136353669906516) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326223) (lf 7969687071156861091852) (lf 3326223) (lf 3326223))) (node (node (lf 86322065875085) (lf 112159514869836) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 1117009263874179112) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 134700106776596) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359035) (lf 909808493555613716) (lf 3359035) (lf 3359035))) (node (node (lf 1026915284114751620) (lf 1035913683047514136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 50033081294923) (lf 864793390150582330) (lf 50033081294923) (lf 50033081294923)) (node (lf 1071984270166999238) (lf 1044917586049695766) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3440993) (lf 765696603612069914) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 286725) (lf 3391845) (lf 972878684917268506) (lf 286725)) (node (lf 10846892702916925472774) (lf 105557411561496) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 99740291233317385855918090) (lf 918836584336949306) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1908841) (lf 101165405634586) (lf 1908841) (lf 1908841))) (node (node (lf 81000833945388945089052676) (lf 123154631229464) (lf 828759099599880230) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 1117015860944044056) (lf 7449485359) (lf 7449485359)) (node (lf 114912724066449) (lf 981894677043822664) (lf 114912724066449) (lf 114912724066449)) (node (lf 1859795) (lf 122058139828318) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 864793387331960843) (lf 936853181466968126) (lf 14161207443)) (node (lf 32439015923739) (lf 9150539909450900865052) (lf 32439015923739) (lf 32439015923739)) (node (lf 103972048137830297449857048) (lf 14630469718) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3326229) (lf 101164465258508) (lf 3326229) (lf 3326229))) (node (node (lf 103364630364308) (lf 13690830859) (lf 103364630364308) (lf 103364630364308)) (node (lf 15235342531) (lf 7114244136) (lf 15235342531) (lf 15235342531)) (node (lf 12986944728738600517664) (lf 1103496267847827476) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522875) (lf 6272631656766815633428) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1204359) (lf 3309935) (lf 108863999754272) (lf 1204359)) (node (lf 58827831877675) (lf 954865381221548056) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 1035930175722405946) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108608659657) (lf 127552476479520) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 253969) (lf 864776894657298443) (lf 8560226090190170095654) (lf 253969)) (node (lf 16040583343) (lf 85769020833820) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 981896874993303628) (lf 14698569923) (lf 14698569923)) (node (lf 136904835801273) (lf 999907978054975558) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 954848892909928580) (lf 1026922976333217803) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953559227) (lf 1008892085552283676) (lf 12953559227) (lf 12953559227)) (node (lf 104576584825608357357961242) (lf 1026940568922259546) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326235) (lf 765688907030675468) (lf 3326235) (lf 3326235))) (node (node (lf 12819095707) (lf 123154362794070) (lf 12819095707) (lf 12819095707)) (node (lf 47834058006599) (lf 7084387488397454164012) (lf 47834058006599) (lf 47834058006599)) (node (lf 15504023779) (lf 1103509466550960216) (lf 15504023779) (lf 15504023779)) (node (lf 3342661) (lf 909828289731313684) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 765702101170208804) (lf 4630814725)) (node (lf 26941055082509) (lf 13422362648) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 900825484362317888) (lf 5436465223) (lf 5436465223)) (node (lf 7315742821) (lf 855775197792813094) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695883) (lf 94567060045864) (lf 8560199070791429079082) (lf 1695883)) (node (lf 105564995944592) (lf 8043618171436002656284) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232775721031) (lf 1026932872340865100) (lf 52232775721031) (lf 52232775721031)) (node (lf 16040845503) (lf 5534689831825006821388) (lf 16040845503) (lf 16040845503))) (node (node (lf 50031738740763) (lf 1008911878707740736) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953575599) (lf 900822184887795752) (lf 12953575599) (lf 12953575599)) (node (lf 6241869853) (lf 136354877866086) (lf 6241869853) (lf 6241869853)) (node (lf 3326247) (lf 891789696731480076) (lf 3326247) (lf 3326247))) (node (node (lf 2617548835) (lf 15033491552) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 8412634126500250615852) (lf 1646665) (lf 1646665)) (node (lf 13134568224772871192612) (lf 1044912088491556876) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3260753) (lf 6125057705276382412822) (lf 3260753) (lf 3260753)))) (node (node (node (lf 79174032212100) (lf 102263641554968) (lf 972878685588357156) (lf 79174032212100)) (node (lf 97318390243469) (lf 1117009263874179096) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 136352327729216) (lf 14966972615) (lf 14966972615)) (node (lf 16040911023) (lf 999892584892186666) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456909) (lf 837764092583575563) (lf 8560262124484747264048) (lf 11879456909)) (node (lf 12416606359) (lf 109961632350236) (lf 12416606359) (lf 12416606359)) (node (lf 66526426882121) (lf 119860995244116) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178765) (lf 8781316788803793485836) (lf 3178765) (lf 3178765))) (node (node (lf 8043618172539877081226) (lf 1008916276754251848) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926222913568) (lf 1008918473160097832) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101321435) (lf 134704671031384) (lf 15101321435) (lf 15101321435)) (node (lf 3211569) (lf 7674539170375017906196) (lf 3211569) (lf 3211569))) (node (node (lf 2751766563) (lf 16643981323) (lf 2751766563) (lf 2751766563)) (node (lf 128107668971721) (lf 1026915280154820652) (lf 128107668971721) (lf 128107668971721)) (node (lf 108203214755541699262988326) (lf 738672811387944982) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3473755) (lf 891797393312579610) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 155659) (lf 3539301) (lf 792723697592205344) (lf 155659)) (node (lf 11745419427) (lf 125351036780568) (lf 11745419427) (lf 11745419427)) (node (lf 120410282221763) (lf 918836585679126586) (lf 120410282221763) (lf 120410282221763)) (node (lf 66527500755017) (lf 936833394015862810) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112710479126669) (lf 7113736203) (lf 101166210383910) (lf 112710479126669)) (node (lf 4228243495) (lf 868376) (lf 4228243495) (lf 4228243495)) (node (lf 941365585509941392) (lf 125357748158536) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2040053) (lf 891817188951375934) (lf 2040053) (lf 2040053))) (node (node (lf 1220629) (lf 918836587625283642) (lf 7969930293024530235454) (lf 1220629)) (node (lf 11585104749883086422042) (lf 1035913683047989276) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 136904298930377) (lf 1117015860944044118) (lf 136904298930377) (lf 136904298930377)) (node (lf 3277079) (lf 936825693675978764) (lf 3277079) (lf 3277079))) (node (node (lf 1302559) (lf 981901273039798283) (lf 1302559) (lf 1302559)) (node (lf 55530236715075) (lf 119853881704488) (lf 55530236715075) (lf 55530236715075)) (node (lf 123710025179345) (lf 96765278027808) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277119) (lf 7969732111551181389844) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335435) (lf 3391859) (lf 972886377069330464) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 12482723864) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928820162573) (lf 8412697184591615311930) (lf 59928820162573) (lf 59928820162573)) (node (lf 136355080093924) (lf 101166076723236) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 385035) (lf 954848891969896476) (lf 8560081977201117233194) (lf 385035)) (node (lf 35737416572945) (lf 7379472334386467536924) (lf 35737416572945) (lf 35737416572945)) (node (lf 51133264076869) (lf 112157300277324) (lf 51133264076869) (lf 51133264076869)) (node (lf 1121530463204868280) (lf 972888579313958986) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 84023517438318590189256710) (lf 12482723851) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953559197) (lf 126454307012636) (lf 12953559197) (lf 12953559197)) (node (lf 122610245066955) (lf 136354072559706) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490077) (lf 7969759128750899150860) (lf 3490077) (lf 3490077))) (node (node (lf 14966841503) (lf 1106006) (lf 14966841503) (lf 14966841503)) (node (lf 98531217785703672605851654) (lf 9150422824656682041388) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007331) (lf 76974941011980) (lf 15504007331) (lf 15504007331)) (node (lf 3260743) (lf 7674701299961603538964) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000375941) (lf 3473789) (lf 828759099465662500) (lf 10000375941)) (node (lf 11068262641749675245580) (lf 981896874993221656) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6375989323) (lf 112163071557696) (lf 6375989323) (lf 6375989323)) (node (lf 7315693613) (lf 936839991085629478) (lf 7315693613) (lf 7315693613))) (node (node (lf 1433759) (lf 116557292929064) (lf 101166881472560) (lf 1433759)) (node (lf 417811) (lf 102265050841116) (lf 417811) (lf 417811)) (node (lf 65426780905495) (lf 13691076684) (lf 65426780905495) (lf 65426780905495)) (node (lf 15973728446) (lf 6124985642184786214924) (lf 15973728446) (lf 15973728446))) (node (node (lf 87421711769747) (lf 1035933476740448320) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953575583) (lf 12482723880) (lf 12953575583) (lf 12953575583)) (node (lf 6241820749) (lf 134700241846294) (lf 6241820749) (lf 6241820749)) (node (lf 3522857) (lf 7674737324360576057356) (lf 3522857) (lf 3522857))) (node (node (lf 6644097059) (lf 1035953267949748324) (lf 6644097059) (lf 6644097059)) (node (lf 48933703852103) (lf 954857686116761644) (lf 48933703852103) (lf 48933703852103)) (node (lf 130307766132901) (lf 738671711876317204) (lf 130307766132901) (lf 130307766132901)) (node (lf 3391829) (lf 828753600967917590) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1138699) (lf 105562444922904) (lf 1044925280483311652) (lf 1138699)) (node (lf 103915460010125) (lf 7114244120) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412365) (lf 8265060189303468556360) (lf 53331750412365) (lf 53331750412365)) (node (lf 974931) (lf 891809492369981488) (lf 974931) (lf 974931))) (node (node (lf 14027202705) (lf 954857688331354156) (lf 127555697705028) (lf 14027202705)) (node (lf 12819259559) (lf 8265060165114212745244) (lf 12819259559) (lf 12819259559)) (node (lf 66526963769429) (lf 123159530176596) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293453) (lf 6125012663782550487052) (lf 3293453) (lf 3293453))) (node (node (lf 15944730714125) (lf 13422878792) (lf 15944730714125) (lf 15944730714125)) (node (lf 869299194305118384) (lf 1117004865827602472) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14967070927) (lf 134706147426414) (lf 14967070927) (lf 14967070927)) (node (lf 3326257) (lf 747678904554356756) (lf 3326257) (lf 3326257))) (node (node (lf 6778331173) (lf 900805692213133336) (lf 6778331173) (lf 6778331173)) (node (lf 1044953874766045382) (lf 11543593004) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 131407277777095) (lf 101165137199126) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211615) (lf 6493992588950267789338) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 548883) (lf 3309929) (lf 101166210138144) (lf 548883)) (node (lf 26940786663461) (lf 918828887084204056) (lf 26940786663461) (lf 26940786663461)) (node (lf 981897982156300426) (lf 8265096210403906191418) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 66527500738601) (lf 96766150443040) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 112711552835717) (lf 1138712) (lf 972878685722574886) (lf 112711552835717)) (node (lf 11879702695) (lf 864776894657396764) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 1117002666804592712) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 114358336749636) (lf 8121147479) (lf 8121147479))) (node (node (lf 5704458261) (lf 954865384912748602) (lf 8560262142076933308496) (lf 5704458261)) (node (lf 105015911276699) (lf 8265123215508996046876) (lf 105015911276699) (lf 105015911276699)) (node (lf 136354006204616) (lf 1117018059967332438) (lf 136354006204616) (lf 136354006204616)) (node (lf 3424537) (lf 828752500785184780) (lf 3424537) (lf 3424537))) (node (node (lf 6375612447) (lf 1035944471588290644) (lf 6375612447) (lf 6375612447)) (node (lf 42336097181701) (lf 15033172008) (lf 42336097181701) (lf 42336097181701)) (node (lf 15101313232) (lf 792723702625468452) (lf 15101313232) (lf 15101313232)) (node (lf 3440961) (lf 6494019607249497178132) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597603) (lf 3408249) (lf 1044953867785797664) (lf 1597603)) (node (lf 783720904639398026) (lf 1035933474257109016) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130306155323533) (lf 123157785346106) (lf 130306155323533) (lf 130306155323533)) (node (lf 59930564976683) (lf 936838891574001700) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 81605370723245044590002182) (lf 85771235803164) (lf 972878685991010346) (lf 81605370723245044590002182)) (node (lf 11215908654132681310224) (lf 8043555121041219354652) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12544182333624451366932) (lf 981896876067078220) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1007725) (lf 999913475613114448) (lf 1007725) (lf 1007725))) (node (node (lf 86871553228934) (lf 954868683179196480) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356244511) (lf 864785690750451752) (lf 35738356244511) (lf 35738356244511)) (node (lf 122060489244874) (lf 15033253984) (lf 122060489244874) (lf 122060489244874)) (node (lf 3244321) (lf 7453277316283856453644) (lf 3244321) (lf 3244321))) (node (node (lf 53328528777233) (lf 1008926169741606923) (lf 53328528777233) (lf 53328528777233)) (node (lf 127007083520195) (lf 864785693569187884) (lf 127007083520195) (lf 127007083520195)) (node (lf 55531981545509) (lf 792710509358350348) (lf 55531981545509) (lf 55531981545509)) (node (lf 3195211) (lf 7674737328758622568468) (lf 3195211) (lf 3195211)))) (node (node (node (lf 188423) (lf 9059893259) (lf 7674638258362913259556) (lf 188423)) (node (lf 97318390292645) (lf 13690830872) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 119859653066816) (lf 7449862223) (lf 7449862223)) (node (lf 15906480301) (lf 1071947979906990118) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187857) (lf 123154362794024) (lf 1044936280431722544) (lf 1187857)) (node (lf 12550824099) (lf 8486367050803601473564) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 1008922871206690900) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 7010429357724455305228) (lf 3195139) (lf 3195139))) (node (node (lf 120407060603027) (lf 918844280247222279) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325103) (lf 105560230330408) (lf 12819325103) (lf 12819325103)) (node (lf 53332690034775) (lf 134701584023594) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260715) (lf 8560262104693537964044) (lf 3260715) (lf 3260715))) (node (node (lf 15235063971) (lf 1117018061242564708) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874309) (lf 1026915279752052780) (lf 57729796874309) (lf 57729796874309)) (node (lf 1099008066820260004) (lf 81372987818004) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3539285) (lf 7674638250666331865110) (lf 3539285) (lf 3539285)))) (node (node (node (lf 614411) (lf 116553869885451) (lf 7969930278730879074340) (lf 614411)) (node (lf 8707655931444491223180) (lf 1026940568519524376) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396576851988690042896) (lf 954873077937373256) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1007667) (lf 999895883427070000) (lf 1007667) (lf 1007667))) (node (node (lf 1812111379) (lf 981879286095626284) (lf 936859785516154954) (lf 1812111379)) (node (lf 104465954128022) (lf 9150503880653881835548) (lf 104465954128022) (lf 104465954128022)) (node (lf 66526426865689) (lf 126458065109076) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244303) (lf 7305604284502109274124) (lf 3244303) (lf 3244303))) (node (node (lf 10478164982626875817996) (lf 954875276826345483) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115490054320) (lf 1026937269984591912) (lf 106115490054320) (lf 106115490054320)) (node (lf 53332690051105) (lf 1103464382010146836) (lf 53332690051105) (lf 53332690051105)) (node (lf 3473717) (lf 855765297221861396) (lf 3473717) (lf 3473717))) (node (node (lf 125905692565637) (lf 981870486713761816) (lf 125905692565637) (lf 125905692565637)) (node (lf 8560262142083443769480) (lf 7527136375461634375738) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 131407143526567) (lf 936831194992607254) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342687) (lf 6494019610548032061466) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1138821) (lf 3441003) (lf 891809487940616224) (lf 1138821)) (node (lf 1333122667058085924) (lf 1008900880973791256) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 44535388921925) (lf 9150539925943575281722) (lf 44535388921925) (lf 44535388921925)) (node (lf 13282128667113555558440) (lf 111059801817120) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7527046280383705464964) (lf 774704900767711243) (lf 7453376409769309945894) (lf 7527046280383705464964)) (node (lf 12819226795) (lf 981870486713860124) (lf 12819226795) (lf 12819226795)) (node (lf 5839151123) (lf 8486457149184428113996) (lf 5839151123) (lf 5839151123)) (node (lf 1693419988264484952) (lf 130851011412036) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 117108525670533) (lf 102263910219834) (lf 117108525670533) (lf 117108525670533)) (node (lf 855787295844221082) (lf 119857237147676) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 51133398212635) (lf 136347495776342) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195163) (lf 828753600296828940) (lf 3195163) (lf 3195163))) (node (node (lf 4228112407) (lf 14228217940) (lf 4228112407) (lf 4228112407)) (node (lf 97926681079912863791333380) (lf 15435874344) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181475939) (lf 134702523793446) (lf 7181475939) (lf 7181475939)) (node (lf 3178821) (lf 7674638249566820237332) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483134469) (lf 3506553) (lf 7305658340891777351716) (lf 2483134469)) (node (lf 1417261) (lf 954873077803057176) (lf 1417261) (lf 1417261)) (node (lf 129756131049612) (lf 12483117114) (lf 129756131049612) (lf 129756131049612)) (node (lf 109412288176133265261412394) (lf 1071946880395362340) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1433745) (lf 1035913685531148316) (lf 7969885246033140170794) (lf 1433745)) (node (lf 105564995961004) (lf 774704904928591900) (lf 105564995961004) (lf 105564995961004)) (node (lf 134154915848402) (lf 8486511192379956658252) (lf 134154915848402) (lf 134154915848402)) (node (lf 2007277) (lf 1044953869933412440) (lf 2007277) (lf 2007277))) (node (node (lf 48930482233365) (lf 105562445103168) (lf 48930482233365) (lf 48930482233365)) (node (lf 1432179320012783646) (lf 1026915279751708712) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 999919527894007962) (lf 15301689444) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211559) (lf 909828289194442764) (lf 3211559) (lf 3211559))) (node (node (lf 87046200935750735069642768) (lf 14630469643) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8486430125394151096454) (lf 9150485875051465343020) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 59930162274341) (lf 909804099670196236) (lf 59930162274341) (lf 59930162274341)) (node (lf 3342667) (lf 8560226080294565445652) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1237127) (lf 85763786211339) (lf 8781442902787499622436) (lf 1237127)) (node (lf 95119232770189) (lf 1026937269984591896) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730831) (lf 125357211287616) (lf 16040730831) (lf 16040730831)) (node (lf 13503516619794991923246) (lf 891806193835098154) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3288604689) (lf 1105960) (lf 7674737344151785357360) (lf 3288604689)) (node (lf 169328146415636) (lf 7822320292945868685340) (lf 169328146415636) (lf 169328146415636)) (node (lf 48934106603545) (lf 14227783764) (lf 48934106603545) (lf 48934106603545)) (node (lf 3318163) (lf 7674512144379207122956) (lf 3318163) (lf 3318163))) (node (node (lf 6862900449933387776138) (lf 954873077803057163) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1581121) (lf 13422362664) (lf 1581121) (lf 1581121)) (node (lf 12913153249393756454942) (lf 16442785860) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3391789) (lf 6272586620770541846548) (lf 3391789) (lf 3391789))) (node (node (lf 12013887651) (lf 868363) (lf 12013887651) (lf 12013887651)) (node (lf 128107132035271) (lf 119858310889516) (lf 128107132035271) (lf 128107132035271)) (node (lf 61029942616103) (lf 999880490264281108) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227993) (lf 8560262110191096102934) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1663115) (lf 119852807421963) (lf 8560289139485441769508) (lf 1663115)) (node (lf 1433647) (lf 1026943867054456856) (lf 1433647) (lf 1433647)) (node (lf 114912858317001) (lf 9150539933640156676168) (lf 114912858317001) (lf 114912858317001)) (node (lf 13651140118577370775602) (lf 108864000294982) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 12013707411) (lf 11543085067) (lf 1044949475108126800) (lf 12013707411)) (node (lf 16711688377) (lf 8412670146501176623132) (lf 16711688377) (lf 16711688377)) (node (lf 66526426767385) (lf 1008926169741606998) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178773) (lf 8559982881516640485388) (lf 3178773) (lf 3178773))) (node (node (lf 103914386186389) (lf 981896874993221643) (lf 103914386186389) (lf 103914386186389)) (node (lf 5033746499) (lf 119852807929896) (lf 5033746499) (lf 5033746499)) (node (lf 53332555735073) (lf 81372115107860) (lf 53332555735073) (lf 53332555735073)) (node (lf 3391803) (lf 936830091722489876) (lf 3391803) (lf 3391803))) (node (node (lf 125355399856260) (lf 85769020735512) (lf 125355399856260) (lf 125355399856260)) (node (lf 50032947060803) (lf 105565599039546) (lf 50032947060803) (lf 50032947060803)) (node (lf 1071984270166999206) (lf 84671522406426) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3490145) (lf 7453250302382673575962) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 548869) (lf 3424613) (lf 1044936278955327514) (lf 548869)) (node (lf 88859811084653856798556166) (lf 109955994943512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385788735498) (lf 8043699252721969889338) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500755045) (lf 84671522701338) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81000834017446539126980612) (lf 125353386082328) (lf 7305703377987562766374) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 125351439925272) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556881) (lf 119860189937736) (lf 123709085556881) (lf 123709085556881)) (node (lf 1859763) (lf 127555697967208) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 864793392365174842) (lf 972881979022803006) (lf 12013756563)) (node (lf 11585104751532957909034) (lf 981870486714236956) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123709622493385) (lf 1117012562409111638) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162391) (lf 76970377609228) (lf 3162391) (lf 3162391))) (node (node (lf 103364630364300) (lf 13691347020) (lf 103364630364300) (lf 103364630364300)) (node (lf 14161633475) (lf 704552) (lf 14161633475) (lf 14161633475)) (node (lf 12986944728738600452128) (lf 1103500665894404116) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162431) (lf 6493992585651732906004) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1335431) (lf 3342703) (lf 114361557975072) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 102260353220632) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928551710733) (lf 102261695627322) (lf 59928551710733) (lf 59928551710733)) (node (lf 136904835915977) (lf 747687707224096804) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 385041) (lf 900805696709787676) (lf 8560262118987189125158) (lf 385041)) (node (lf 8781505959783715651750) (lf 10469310492) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569875) (lf 1008918473160179788) (lf 14698569875) (lf 14698569875)) (node (lf 136905574121688) (lf 1044943974328762438) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 116558702747780) (lf 1035930178205564986) (lf 116558702747780) (lf 116558702747780)) (node (lf 12685107373) (lf 123155772080156) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357895706) (lf 125358956118106) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3375389) (lf 7305676342096147333132) (lf 3375389) (lf 3375389))) (node (node (lf 14966579355) (lf 123154631229526) (lf 14966579355) (lf 14966579355)) (node (lf 56630687899719) (lf 7379535393577343860780) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369789635) (lf 666609719791747084) (lf 15369789635) (lf 15369789635)) (node (lf 3162439) (lf 936849887495585812) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9463472261) (lf 3391869) (lf 7453250307880231714852) (lf 9463472261)) (node (lf 59926672416805) (lf 1117002666804314136) (lf 59926672416805) (lf 59926672416805)) (node (lf 6376005711) (lf 109964048269376) (lf 6376005711) (lf 6376005711)) (node (lf 7315742797) (lf 91268592468006) (lf 7315742797) (lf 7315742797))) (node (node (lf 1302663) (lf 94567328481320) (lf 7969930282029413957674) (lf 1302663)) (node (lf 1466419) (lf 8264979100320919928860) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 125358016593996) (lf 52232775720983) (lf 52232775720983)) (node (lf 1949918) (lf 5682263784414951669772) (lf 1949918) (lf 1949918))) (node (node (lf 85231410240267290920763402) (lf 1008911876090232843) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953575583) (lf 102260353220648) (lf 12953575583) (lf 12953575583)) (node (lf 6510321749) (lf 16643981418) (lf 6510321749) (lf 6510321749)) (node (lf 3375401) (lf 936825693676273676) (lf 3375401) (lf 3375401))) (node (node (lf 2885984291) (lf 15033171979) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453701) (lf 918828889097732140) (lf 44535120453701) (lf 44535120453701)) (node (lf 13134568226422339960868) (lf 675621317093015572) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3293521) (lf 6493992586751244533782) (lf 3293521) (lf 3293521)))) (node (node (node (lf 900799099506311300) (lf 102263909990424) (lf 1044936279626416164) (lf 900799099506311300)) (node (lf 130304007577765) (lf 119852807929880) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 7822338331533634011208) (lf 16040714439) (lf 16040714439)) (node (lf 131407076245678) (lf 1044928581165973546) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14026940557) (lf 864785695783780396) (lf 1044939579503476798) (lf 14026940557)) (node (lf 12819308711) (lf 7822338307344378200092) (lf 12819308711) (lf 12819308711)) (node (lf 48934106505241) (lf 9150566961834990714964) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195149) (lf 6272568601973985820684) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 1026930672914726923) (lf 1286173) (lf 1286173)) (node (lf 106115691421881) (lf 1026932871938015272) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025195679) (lf 118756383613016) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244337) (lf 7969687075554907602964) (lf 3244337) (lf 3244337))) (node (node (lf 3020234789) (lf 16644137080) (lf 3020234789) (lf 3020234789)) (node (lf 119311039013001) (lf 125355869110316) (lf 119311039013001) (lf 119311039013001)) (node (lf 131407277777123) (lf 747680010642702358) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490139) (lf 936833390257373210) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286731) (lf 3457383) (lf 101166075904032) (lf 286731)) (node (lf 15503515811) (lf 327704) (lf 15503515811) (lf 15503515811)) (node (lf 120410416439491) (lf 112162668904506) (lf 120410416439491) (lf 120410416439491)) (node (lf 66527500754985) (lf 1044919785072951322) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 112711552868493) (lf 196615) (lf 891813892429758502) (lf 112711552868493)) (node (lf 7449468967) (lf 16643981336) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322190992) (lf 9150611991234194735176) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007269) (lf 972881982244192318) (lf 2007269) (lf 2007269))) (node (node (lf 1946329107) (lf 918836583665713163) (lf 8560262132181328658494) (lf 1946329107)) (node (lf 105016045559979) (lf 85769021210652) (lf 105016045559979) (lf 105016045559979)) (node (lf 1117015867454554312) (lf 1035953265466703958) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3293463) (lf 972854491231813644) (lf 3293463) (lf 3293463))) (node (node (lf 2214846491) (lf 1008922873824018516) (lf 2214846491) (lf 2214846491)) (node (lf 55530505150531) (lf 14630469672) (lf 55530505150531) (lf 55530505150531)) (node (lf 123709958062288) (lf 12349038624) (lf 123709958062288) (lf 123709958062288)) (node (lf 3309887) (lf 8560027921910960783380) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597579) (lf 3539315) (lf 936859778536783904) (lf 1597579)) (node (lf 102816082665643) (lf 900825483422728216) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323595) (lf 981886980462428218) (lf 130306155323595) (lf 130306155323595)) (node (lf 128108541542600) (lf 90169080840228) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 385031) (lf 954848888546885643) (lf 101166478819370) (lf 385031)) (node (lf 91880723694654925561987088) (lf 7527046286976412385308) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48933972254741) (lf 13690912844) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007723) (lf 999910177078231114) (lf 1007723) (lf 1007723))) (node (node (lf 10256777031044749778950) (lf 12483387450) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12684992669) (lf 10469851164) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066907) (lf 125359358771296) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522845) (lf 8191120057635816423436) (lf 3522845) (lf 3522845))) (node (node (lf 18143888220177) (lf 704523) (lf 18143888220177) (lf 18143888220177)) (node (lf 98531217821732469624815622) (lf 7527136367765052981292) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1035953273856082082) (lf 738667313829806092) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3293511) (lf 7969849205141493235732) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074117765) (lf 3506557) (lf 7010555471708161441828) (lf 11074117765)) (node (lf 11068532859376786292772) (lf 1008918473160097816) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449731147) (lf 954868679890862144) (lf 7449731147) (lf 7449731147)) (node (lf 7315497005) (lf 972868788104658982) (lf 7315497005) (lf 7315497005))) (node (node (lf 1695903) (lf 116553870016523) (lf 909828291610361904) (lf 1695903)) (node (lf 1532083) (lf 7527136358968959959068) (lf 1532083) (lf 1532083)) (node (lf 103367511432038939215151174) (lf 1117004865827848268) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 15973728446) (lf 6272559594774731063308) (lf 15973728446) (lf 15973728446))) (node (node (lf 102815008792731) (lf 12886007872) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325103) (lf 1116994970222805032) (lf 12819325103) (lf 12819325103)) (node (lf 6241820701) (lf 16442785824) (lf 6241820701) (lf 6241820701)) (node (lf 3162411) (lf 8560181039900245147660) (lf 3162411) (lf 3162411))) (node (node (lf 11208532131) (lf 15301927012) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874311) (lf 116559775957036) (lf 57729796874311) (lf 57729796874311)) (node (lf 1099008067021611234) (lf 747678911131074580) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3424597) (lf 8560036930209727168534) (lf 3424597) (lf 3424597)))) (node (node (node (lf 106507) (lf 109960223064088) (lf 7674737337554715590692) (lf 106507)) (node (lf 130303739076749) (lf 704536) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 8412634141893413404744) (lf 53331750395977) (lf 53331750395977)) (node (lf 974899) (lf 909823890879496240) (lf 974899) (lf 974899))) (node (node (lf 936845489248239752) (lf 94567060389932) (lf 936857586492899398) (lf 936845489248239752)) (node (lf 12819259543) (lf 8412634117704157593628) (lf 12819259543) (lf 12819259543)) (node (lf 53332287332377) (lf 9150593983432754987092) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326221) (lf 6272586616372495335436) (lf 3326221) (lf 3326221))) (node (node (lf 18143888187405) (lf 13422362635) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115624304824) (lf 116554004594728) (lf 106115624304824) (lf 106115624304824)) (node (lf 14967070879) (lf 1103463281961631756) (lf 14967070879) (lf 14967070879)) (node (lf 3375413) (lf 765693303332274196) (lf 3375413) (lf 3375413))) (node (node (lf 6778363941) (lf 918820090991050776) (lf 6778363941) (lf 6778363941)) (node (lf 972891882211819656) (lf 1116987273641803820) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 131407277777063) (lf 82472499445782) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244383) (lf 738675005847797786) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 548899) (lf 3342697) (lf 1044926379994693664) (lf 548899)) (node (lf 57727112241189) (lf 954857684640038936) (lf 57727112241189) (lf 57727112241189)) (node (lf 981896882577490058) (lf 8412670162993851039802) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 57731139051561) (lf 12349145120) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 112711552966797) (lf 136348502523928) (lf 999900283486847014) (lf 112711552966797)) (node (lf 12819243183) (lf 918820090991149084) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 136352864600136) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 118756383326276) (lf 7986798679) (lf 7986798679))) (node (node (lf 5704491029) (lf 102260353220615) (lf 5704491029) (lf 5704491029)) (node (lf 105015911211163) (lf 8412697168098940895260) (lf 105015911211163) (lf 105015911211163)) (node (lf 136354476007624) (lf 126450951569494) (lf 136354476007624) (lf 136354476007624)) (node (lf 3490073) (lf 7453223273088327909388) (lf 3490073) (lf 3490073))) (node (node (lf 2080595991) (lf 116555346771979) (lf 2080595991) (lf 2080595991)) (node (lf 55531042054213) (lf 1117015860944044072) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101264080) (lf 1103500666968145956) (lf 15101264080) (lf 15101264080)) (node (lf 3506497) (lf 7453250299084138692628) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 6494001601647080685604) (lf 7158066364012550996100)) (node (lf 837765199746654346) (lf 105560230330392) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 129756332400842) (lf 1026922976736215098) (lf 129756332400842) (lf 129756332400842)) (node (lf 61030076604459) (lf 972867688593031204) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187979) (lf 981870486713761803) (lf 1044936280029069354) (lf 1187979)) (node (lf 106114751783085) (lf 8264916049926136627228) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544200348022960848916) (lf 119860458373196) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1007709) (lf 1044949471886901328) (lf 1007709) (lf 1007709))) (node (node (lf 18143619768341) (lf 954868679756480523) (lf 18143619768341) (lf 18143619768341)) (node (lf 11732417495893935505438) (lf 954857684640038952) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122060489244826) (lf 1117015860944126048) (lf 122060489244826) (lf 122060489244826)) (node (lf 3277089) (lf 7969786150348663422988) (lf 3277089) (lf 3277089))) (node (node (lf 53330676293661) (lf 1008926172627337306) (lf 53330676293661) (lf 53330676293661)) (node (lf 127007486189767) (lf 9150449846254446313516) (lf 127007486189767) (lf 127007486189767)) (node (lf 59930430971973) (lf 101164466110476) (lf 59930430971973) (lf 59930430971973)) (node (lf 3244363) (lf 7674755343157132083220) (lf 3244363) (lf 3244363)))) (node (node (node (lf 319495) (lf 85771235328007) (lf 7969786163542802956324) (lf 319495)) (node (lf 97318390292621) (lf 116554004594712) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 8486511185782886891584) (lf 14027448523) (lf 14027448523)) (node (lf 130307430383788) (lf 792727002032767018) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 2214731789) (lf 125353654517800) (lf 891809487940780080) (lf 2214731789)) (node (lf 12550824083) (lf 864776897476165660) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348821) (lf 1026937269984608340) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227907) (lf 666609715228344332) (lf 3227907) (lf 3227907))) (node (node (lf 120409073885339) (lf 918844280247222283) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325087) (lf 12885426216) (lf 12819325087) (lf 12819325087)) (node (lf 53332690001999) (lf 134701986676784) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309867) (lf 5682272796012252938260) (lf 3309867) (lf 3309867))) (node (node (lf 11476983971) (lf 15435874315) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745221) (lf 11543429164) (lf 57730333745221) (lf 57730333745221)) (node (lf 1099008067021611172) (lf 891794099207192596) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3359063) (lf 7969786155846221561878) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1155211) (lf 116557561364504) (lf 8191291207615796346916) (lf 1155211)) (node (lf 8707709976289488486540) (lf 119853881704472) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396644407632502292496) (lf 8265096218100487585864) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 811091) (lf 1044931879700856880) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 1008900883859898412) (lf 972888582535184458) (lf 1812127763)) (node (lf 101167016493206) (lf 954848888681562140) (lf 101167016493206) (lf 101167016493206)) (node (lf 66526963769417) (lf 14227947604) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260687) (lf 7453178237092054122508) (lf 3260687) (lf 3260687))) (node (node (lf 10478164980977407000588) (lf 112159246434380) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1597507) (lf 116555346772008) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 1103466581033435156) (lf 53332690018385) (lf 53332690018385)) (node (lf 3506485) (lf 81368424120340) (lf 3506485) (lf 3506485))) (node (node (lf 94569074278532) (lf 1008892084880637976) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044953874766045320) (lf 7822284280641524072506) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 127008828350631) (lf 972859992011636758) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375457) (lf 828755800259641370) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204357) (lf 3457387) (lf 936845484885409824) (lf 1204357)) (node (lf 1333122667527872550) (lf 1026915279751708696) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 59928820162635) (lf 981886979388653626) (lf 59928820162635) (lf 59928820162635)) (node (lf 108807751456828358694338600) (lf 114358336749600) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7527046286980976582794) (lf 774704907143184412) (lf 7674737338654227218470) (lf 7527046286980976582794)) (node (lf 16040452267) (lf 1008892084880736284) (lf 16040452267) (lf 16040452267)) (node (lf 14698586323) (lf 954875278302806092) (lf 14698586323) (lf 14698586323)) (node (lf 206716307161192) (lf 909835985507401798) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 85771907383428) (lf 981886982408585274) (lf 85771907383428) (lf 85771907383428)) (node (lf 855787295844155546) (lf 9150566931048665137180) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 52232909905947) (lf 16643981398) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244315) (lf 7305658327697637818380) (lf 3244315) (lf 3244315))) (node (node (lf 6375596055) (lf 1117009264881107028) (lf 6375596055) (lf 6375596055)) (node (lf 97926681115941660810297348) (lf 868392) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778806339) (lf 101166210834470) (lf 6778806339) (lf 6778806339)) (node (lf 3195205) (lf 7969786154746709934100) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 7674593222366639472676) (lf 4630618117)) (node (lf 26941055131685) (lf 109956934729752) (lf 26941055131685) (lf 26941055131685)) (node (lf 129756332400780) (lf 1116994970223198266) (lf 129756332400780) (lf 129756332400780)) (node (lf 109412288167125515646877738) (lf 765703205245239334) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1695889) (lf 10469212171) (lf 8781541985277836836906) (lf 1695889)) (node (lf 97318457409680) (lf 94568469331996) (lf 97318457409680) (lf 97318457409680)) (node (lf 1098997070630109332) (lf 1008918473831350348) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2007229) (lf 1071975467697684568) (lf 2007229) (lf 2007229))) (node (node (lf 1261056276323049492) (lf 981890280943468608) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 12953575611) (lf 94565113888808) (lf 12953575611) (lf 12953575611)) (node (lf 6510321755) (lf 1117018059967381604) (lf 6510321755) (lf 6510321755)) (node (lf 3227943) (lf 936849886958714892) (lf 3227943) (lf 3227943))) (node (node (lf 87046201075363972919820304) (lf 14630871130) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1035937878814244998) (lf 7822338316140471222316) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13134568226422340206660) (lf 936825697434468364) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3178833) (lf 8560262109091584475156) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1368199) (lf 85771235328024) (lf 101166076166180) (lf 1368199)) (node (lf 130303739125925) (lf 1035944469373550616) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893198023) (lf 126456722931776) (lf 13893198023) (lf 13893198023)) (node (lf 1648378493358686254) (lf 909820592344612906) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 5436088337) (lf 327691) (lf 7969885249331675054128) (lf 5436088337)) (node (lf 20669825044) (lf 900805693153017884) (lf 20669825044) (lf 20669825044)) (node (lf 53332287348809) (lf 1117009263874195540) (lf 53332287348809) (lf 53332287348809)) (node (lf 3350935) (lf 7969660049559096819724) (lf 3350935) (lf 3350935))) (node (node (lf 8043492070650799079562) (lf 109960223178824) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356162593) (lf 954875276826345512) (lf 35738356162593) (lf 35738356162593)) (node (lf 12913153249393488019486) (lf 134703463071814) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3440941) (lf 828747003763834900) (lf 3440941) (lf 3440941))) (node (node (lf 15235113123) (lf 1138794) (lf 15235113123) (lf 15235113123)) (node (lf 114912455614601) (lf 8412724198492798189612) (lf 114912455614601) (lf 114912455614601)) (node (lf 57731273252903) (lf 1044916486538067988) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359067) (lf 765696601867157530) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1155085) (lf 119856096296984) (lf 828755801064947750) (lf 1155085)) (node (lf 3288719403) (lf 1035951066443415576) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573325) (lf 1008916274136924232) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007267) (lf 111063023550538) (lf 2007267) (lf 2007267))) (node (node (lf 14161191059) (lf 11543863340) (lf 1044953873154637912) (lf 14161191059)) (node (lf 16644571321) (lf 8486457122796149047324) (lf 16644571321) (lf 16644571321)) (node (lf 103972048137830297584173128) (lf 1026940568519524438) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3195157) (lf 8781343810401557757964) (lf 3195157) (lf 3195157))) (node (node (lf 103914386186381) (lf 981896878281670732) (lf 103914386186381) (lf 103914386186381)) (node (lf 5570617411) (lf 123151745466408) (lf 5570617411) (lf 5570617411)) (node (lf 53332287299617) (lf 1103472078591655956) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440955) (lf 972858889278324756) (lf 3440955) (lf 3440955))) (node (node (lf 1026915284114751620) (lf 10469212184) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979623499) (lf 9150449853951027707962) (lf 58829979623499) (lf 58829979623499)) (node (lf 1044962122311188646) (lf 738675010411200538) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3514795) (lf 7674611231267590848538) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p38194 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d2381c8230e054a461af81baa51f039c0c546f180e6485a369c0b50da61bc2946c41b0919491692281c0a5170df42035289850e473a943c0ed25054a163d487b590861ed2941c07b0526034a20ac07d082947a605a91e902594a06072927e883301f420c527f80be0a54069527d817e034415f527b8fe6209432f5279817e0b0a37dc6fb016949de05d80cd057d101e31b8406a29715ec8a5478d816a1bdc411878d066d49d605a86f710461e3419e52738996485a938c6f101694746181833c905b47441034743909220b433e46ed81061bb43a1526f87b61242936c051023d49ae1af82b4a4d315ec23c526790461e32926c0f7032e01cc1818147249a1c2c38f5265852e0bca8f0c019016a478436a47578fe61d5a931c05d026a06a417951e580f64792930c0f924b5497e0688490a4bb15ec223914aa4b701740d58134a4ab066403892548f4320c43d0525986e20bfa3d8c7910f61495e1b482c2a4ab0cdc0a3878f0fe61c8a903d20701690976027825d24a707440fb46f38de602d28f1c303016a478c0a3514b816a11e48a586f0a4a348dc1b2521f80a2487a927c69905fd493607b812a844f0c0c113524b8a7e126c2aa8524a4870334921524980e6089a923c0fb03151d2615583648dc31b843a4477d90921df2922c70b0e69490e05d82c2a2f7016c024917aa4830394918523f8d4a0bfa91ec7c90f221bba91dc7570ddb1fcc376523981ca099415d46f580ee039413286f4a46f20dc3ca46df8dbe1f2291ac2e706e148ce9198111022a2c02919ca61022e27f2918c265057d48be34f922d8d7620d44248846a4571dd43a5c8290e9548a605d80c723dd489e24c84f50a824702371c6e30fa51f8642487e0906f20e441b46f98df202d23e6c8490f99489616482daa4470b2416c522188ba034a901c0e32405487e0e781f6a42b0b2490a474f90821d3a8bcc04b22f148760e485e10415486e418873ea4330154095521780aa02d48f48130a42b0b648d683088ef7214c3bd521385b248468db869ea41f1d443b282b08dcf210c373520da39a0ac289ac67d0d7644d441551d78cfa475c40146f5809e026236cc0b50dea1b6439f8208a417210c3a851f980ae47e2904c18f02d602d404292078de22104372520581b20914158520380ee011c04c52018f621b7e05a86df0df547fe37a80b4a3fb02d41d686f50f5720c43d551fb8e861fcc3d751f98392081a8fbc37d09960eca8facb9f044a2d328f9c04b22a547c6373876590861d928f7c04900c947b603e845701a547ae8f480b48ed71dac05a470b90621c2a8f4c70b10621bd23b5c6f722ca04aa36ec6dd0ed51c1e42087068e43208c39051e7832e04aa38ec8430e3947960e8823a8f4f21043d351e38e3a478642186f2a3bf1c8441187b8a3bb1cc40de416180f205828edc0e300c91c3638688230e81476639986ff90861bfa8ebc8531055080603d8200a2b701f48ad51d58dba1d0a8e9c04700c9206e424881aa3a31d0c05a86dd0df1080614e823683f307e4010820082cb01e40b251cf839208120b2c10102c9473605a876310821bc2034c05b00d1472e02f82a1039e084a8e4c023006a07da422c8450d75471e03c8164897b1a4425e51ada35a1dea0ecc1d903b61a2a8e2c32d2319470e346850b0c4e1a9a8e0c4b30fa61a84371c6e3107946fe34886c2a37b152c0d98584a377023421f51b9828605ca8cdd19b0ef546de41a877190921dc2369c6d30f7e11d28dac697074e133a355c68d05fa1aaa8d9c1d5006d46c602781faa35f06e41b147738ee60d8c370c6e10f2946b6429876ea3570b6c8afc6bb22be1dca8d4c72b0f9f20e43e747df8fbe214c39351a7820e1a2a8d2c777027e1c5e3718716a347139c75151a18fce1ffc3c1519f8f96467642987dea337214c41951998d820dc23ebc8530fad465e18e831f05aa08d28cac72b232720e43b95191806200cc2d7518f83be0a7c11a518d811a061a8c5c29d0465462614d8234a30f194421b47fb8d3a1604249c83710721fea245c48b017e124a8c2c4d92307125c25841d383a607441905181863a0c8403d81d1053a08d212dc1d104b608ca8bfc343063945f602d917b81d201928bcc05b07d601a28bbc0fd023d45261c09148a2eb01f422f8381083145ce07c811ea2e3047c01881fc8e770ac439d88410ec545be1938320a2db02ec05f8570a2d706ac2b8433985060acc19c87630f0f21043c3516986561b0a1ddc0610775459e3d6916590461c328b1c0c5019600da8b0c6bb100e457e41c884a83ab074c0ea868aa2bb018422f83baa2b7118420c515988d2034a8abc0ff0951455602d80648fd721043f5515380b60fa403351518d1a1aaa8a7c45b0921453602d80e900cd452e42087bea29301f422f8410a28711648a1514780b611641ef83bca28b11641ef83baa2870f7c24851418caa1a0489fc32f0d8544f6340913b865a1b0a89cc5430d620ffc32391378a461aec3ef913590a62112899c29f046d44c60eb82328c7b1ac432383ff0c7944be34f85c1225b20d4402c849100944ae35d876110522132894c681224f195436151258d62150c1ff8528a247120424480d2a2431a5427486a0a23f04240af511da23a33b426d8d0aa23b13842768cdca23712842518036a23319245cf51178a7e1ac42aa849b0a45) (ReplayFast.packedGroup 6 0x1a829aac84505921dec1865353a45a1a729a8c2c906194d3e0e88234a69b01d40399340a6971b2c364831b053e11a43335349906e20729a3d22d0d414d16038806f036e05d29a1d24b0fc620dc35053418b3a18fa99fc4990a514cf602b87af0f5647548ff800f040d4cee03a844f0ffd4ce600f81f6a66f471419680d300ee061a99ac6c1086d4cce21f8414a66301440fe532f8dce1ea2421c0550996210c8b38130a65b00ec02a80d7265204ac995c7070dc94ca60b78082866f0a0c1af8336a64f1a3c0fe478d85060d7c3c6532581b2109401f80869ea30364212803f10a53d2e7a885e11e954c8e70e80d71b794c86023809aa63f0a6498ec45d0ccd4c6e03c85690aca034c012815ea633068c080815ca62f195421e53158a5e447a989c297057d1cce041873303794c4606d803f0856021a987c15d02c2042429a530d80960fac033530b857e0344246530987ce01aa983c0ed057d4c1628d8570a60700cc07e80ff07864c062f9868a84d309a436152ff870a0e0c34551e380e60a248f152fd852e0da497b52fb8bb20efa97cc459077909d613582748deb1bd41328185065a0b1297bc0ed05854bd622387fea5e701740d480d2a5e300c408f52ef86d61b0a976c01f22a94bae29f882aa5d30a6415d52e785320afa972c297035a4a62971c1ad22b14b862bf8472a5bf0de41d5483180b620c2955c1a900ba4aaa96ec13500660eea96dc1bd010a1cce3738732a5b3081c00b83ac85df0bbc34552d788ca0f0a8acc2a522b14b5623283c0a5a71c0437452d1835247da967c46507754b361648306a597488c8d68306a59310ac042515381d6454a963c45907754b163c98360a58715fc0de52c18bda0f0a95fc26f04da1b0a95ec2810bba1cec10352bb899604c28eec7ff23b94ae62578118a56f009c0fb4305860a44d295ac5d907854ace0ea81fea563012c8aa52af8bbe4a761bc83aca53711641e14275886a0272138c2750d8209c294ac7bf08e54a2e8ce8522a4e31aec3cc8362a4d7066c3ff5269889211d2907c27f047e071c9078228a43b01248aa5215909648263fe8580a3f703e49148134a3ef03e409a51ef878a145a8e9c6a50c611e269058788a2e347ec1d646ed80de1bb2429c06f252920b602b882c8db3015c36c485181ae482239fc0570e7d089e0398226909f111c934484d850649aa203c075080d212603a928a908f016490e4843889a47da420c05122e104ae0c8812a9073018494e483181d2474a414c0612535209e3599214904b01440fb46418d5e190231fc6af0c7d18ee357863a8c731abc31c452b8d6214aa293c6b10a4d148e3588522828f01c40a3420580ae0812043c06f010d08a60398228829301c40a4414b80e2052a1d7c059075d0eb602c83ac810701bc041440380ea100a1d5c05907550ece02c83b2876301641d8420b80ae082a103c057040d082602b820882630154098412d80aa04b2097c055025d100603a8400880b01d4202408580de0212044c06f011108b6039822c860f1acc18345298d6214a2292c6b10a490c36359830c86171acc18543098d660c22115c0730455208e02e91ee8e2b20e438a48079072201a410c849108d1d76424875c8e53212439446d790621b5a409c83110251f7641887dc8e0320c438047ff908249c2368c8410da11ece42088208f3721043d947998f361e623c2c79b0f091de63cd87788e9b1e6c3a6472f8f361cba38cc79b0e311ff63ff87fc8fcf1ffc3f347d38ffe1f4a396c7ff0e59207e414881e901f20a440748099052202236dc8530db5206642988188f231e4441348178f22205a3fac7910fe91f263c887c88f4b1e443d247f38fe6209240ac7f310291fc641187f08e6f208c39b46d590861b523cfc8430f3d1aee42886ba9097213c35d4847908e1aea417c84d0d7520ae42586ba8cfb20bc33e46db905619f200cc6db00311b5e36b80188dab1b5400c46d18da20062956c30303320a2419b528980ae4a228f3c0f700aa479a953c18f254d492e358924aa31f01ec8c7518980f646228c5c07b231545de028917684b701ec12d514580c245128a1c0eb2285104603e8410814301dc050409d80ee02722e8c68f0ba1104e03e8412882f01f420b421380be084a11dc07b047508ce03d8232846b01ec11a423780f608da898c07b226108e603d82388d4f1a3435343bd80c20ef2035c05b00d5026e03b809a813301dc04c409f80ee027a09ac05d0269173e34785ce8baf1a3c2eb45d38d1e174a2eac68f0ba9130e34884c2897f1a4425f44c18d221302033c05b00cd1aa634686a88d5b1a34356511f80f2447a0afc07902bd057603c815c82c701e40b143bf80c20efa1e0c061078145761c0915ca29b012c8a651f381d647ca955c2a524414aa632886c2a54f01c407a8169028d4a963ba876190521d823b2c28301ba0d7c15747518eca1d42893c32b224d473e32a8436878701841e1478b8e161e2a3c7c7f30f1d1cfe14681990606473c19e873f10621e2a3dec7910f791c6e420871a8ddb0a0406c91cf04821bb2095c0f3026e04aa951c27925430394161529f809645f2899c07b22651bde02d804b00cd02d637b80b4a3b7011c02d91daa49b015c926529d87c6019a94dc0ed08b2034a94cc0ed252f116c0694065804e00840325295a40e021a949c0d30056)) (q (ReplayFast.packedGroup 6 0x1a5468c866f0cda19a4335863d06660d641ad835318524feca3985530ad226c44d680d31852146c68d8751227232bc32a8bd727d215042a28cdd162202348c69459238d51ce4d889ad0d8e196433180d328e6150ca3dccaf28ef121c2ca54739a3619bc334866b060e2f5ca398caf0caa51daa39c6690cd651ca9fdc9b1135a1b049fd86c70cb2198c0698d1b28ee32bc2a1947387fe191c417881f0c714fee3608333136226b42a985690ea2034a9cfc08d090e10fa3a8cd1b227232bc243939f06121e0c3f385250a5615141fc8b11011a10ea31ec6950cd619b433786930ea2314c68c89b1135a19a436586c90aa615ac2b486590cca034c68d93fb185218f4193832917ae2c4432485450d7620bc42287990ef2207c8ce82d905b618ec292823f02d20d9231ec2cf1a36146c4d889ad06360c74111814128e632bc892863d28f3207c3f2547381a6121ca398235011e1954a2a53fb9a3644e465794770d8219545eb93fb0282050c8c68b10a8ef121c68d851b273e4fec5eb808f28ab4ccc21d539f890e146c0a081431622023499994548ea334644d889ad28be0d242b585690d92196433280d31a364e7c6148751065a0cac5888bd702864fea3a8cd190692517c2b586c90cca15a44d889ad01a6346c1ae857306e20ae45c38bd703ce192416c875128eb20643b7539f859e0c941b8939f057208d4a39c031041e51c609a82fa8ea3342c62989ad13623464a2f83490aca15ac2b486c91a0a196433280d31a3618e431d83ff044632bc3a88bd7044a30a4a37c325273d51b6a3689f9022a2bf2a36c111022e297242dc85b022e21ca456c111022a22b2949c05d252551ae02f8213005a034a661c59d0b46330aa34c3250d855176325945ca5370fcc94d83f6a8cf012403454658c5e1a9a9c6c50b097917161cb938d096a19dc33d85c5284e0b6a9c6c7d10faa20243bc938ca8c70e5ca30c59d0b7d5036336866f2819517e1a486caa8bb0e4c30985bea8b71b040c38185009a0272a24c5a52891516608d818aa8af0cbc32a809704ed5156243808d231a1b0421d54539056464c16c5451904219cc259544fa16e3d0412090d4a89b01f403b8438a897153c0899412a89318942e75447848a3c8aa22c1e90b8d510e03e80790a71510614387fea80b01dc015801d00f23d64a02543fa76a1612a1ec4830b2d50ee2a69346a87307bc91154378ae21b327afcf731ebe05ac7695435906a50ce3b89224a8630b6ca17c779107e1a82a16c07700f609dc138865327e150ae28384bca8531704a13c8090ee95096196940687fb464c91143fb87f60ff48f05423a2be488aa10c835283f1dc491148d783ce07bc46b541d8b3a1702a0dc07d00f2159429c4f5d80f63d74a0d816b02da3dbaa0dcf5d00ee01ec76781691e01506603b802b003a01e4a02541787fe148aa0ac4990965501609181889eb301f403c940490ef3d64088811710ed3d6642f811511613d5e7ab8ec502d63d62a09c49709ba12caa08c5491055503e1ff863ea81b12cca05c2db28131de43ea540780ee01e40c35405893e14eaa01c01d005a07daa00c5e70d154ffe1958077003a01ec016916927fb4c9c13c53fb8c920894186863b27f3207c3c053f7905e20242df4f5d80ee01ec03c8eef1fbe05bc7ae53f5903e18ea9f9c277018602dc16153f1803a00b40fe53efa6b618ea9f6c6b310414fae4ef864911fd4fa63598306a7cf0b248d553e58dc612ca77cc16f02d23be29f1c0c3016e0afa9b8d37110554f869c484b0a7bf201441086710b814f760b68f0ea7b70a6c0eb8212a7b30a549e953d78ee2208412582de860f192411288450ef60c1a9eac1dd03be1a2a9e9c1cf04254f469c5832f01354f3e076848ea79b036406e8daca79701349e353c98aee157a9e3c0e504ae02729e2c1a5062e05729e1c46707814f0622c848ca77f074411943a981ee065c02a86f323fe485c36a921b0752082a896d12d0d3d4ef62ce85c4a7774ecc069807906414ee6210841d1dad483e31b920ea477090491d53b780a2048a91dc083247649220a2c6370805002e22786370516036c21080850dca1d3c3cd8403080a002c00b933b028a08b29dac7fd10954ae602192b8a76701ec14e80d2a76303cc07b8ec6a75f041c8e351e980aa47a29d6c5ab0d151d4615c832b0caa023c13b42af84fe0abc3a89248a75709fc0e3823f04514ea622985db07594e9e06880bf04260084033539188be4e428f5c19123d604ba9d2c31723154e8e13582c581ca027215ec2c5017a0af29d0d1930f294e7e19f82cf06354e7604b818aa737166c2e05399892e135c259412781f60572090c127003e04829cbc49f09794e562849384a727039c247539187020ef29c7c80710394e3616e86790b894e2e073809ca7131f4c42553878a7e16129c2c49f097d4e0e322934ca703127c260537f905e207c31f537d8d0a173a3adc8190eb51dfe3bf919324494dee2a98536a383136c8e053798e5a212a9bbc1570a6d4dd60388075267e12649b9c7e326e31f3c259536f8f3e1f029b6c8350d414dae34792a8a6d3047426053678b52169c01b53458a964d129b2c4ed096604340c55363893e14d29b0c3270d854cfe2a0933ea46f48dc1b1535f893614aa0bbc11702ed4d7626d9346a6b7207c417535986660d8a9abc6bb0cd2) (q (ReplayFast.packedGroup 6 0xafa428c07110a1529e08f9435865a0bfa969c7b50e794a163b882dea47306447624fe5830202622c1c16f0b053c2691c8fe502da3c2291cc16f02d23bd22c4c3f50b1226ce27b84df13651dce02f806100b63924147828d1d521b14746458980c2162402d87731d45270e32a8097087d16261e683c7078a016c2c48e96934b4a1420049958d120bea480c90103de274a4b4c83512971dc416c493b83da488a499d4350d4524264568dcb1b4e23260b58dc8915b22b46d6816d1bf922b60b781691b551dce1e2858987ea145a2c1c08525a604621fac58307ea16243528773294e016c1e38e7a8ee722441fa85890d4a534402f805d004a006ca64810d05f20bdc0918333059e142c484893311161dcc91245898b12534405c889107ea032402f805d00b6009400d88c91bf6379c6f1888b0a16048ca588dc70432085c4568deb1bca0aec1319239031523262c4889107ea016c49d8e2300b638940308e1b00be384c2ef805d1192009400d89690a1626540918115297924ee2c494d1017222441fa80c900be016c012801b111604dc28581231bbe373ca588219058637422c4d4d11122160c030805f00ba26942c488c98bfe180434386c505f5162646485892962252a2c4c94b0372162449d89c29297018402d8e25079e386a49dc06100b65352464c06100b6232449d894b29ab18441d38ea692930ca44a454458c9a51128dac4972369534e030805b1bae0f1c6ea54c980b65322a68c3f5139e1a94a5154cf8ca645a24e7c2fd0d512696030805b1d4a0f3c760495f83fa235632986c287eb0fd4355889100b638844e281b9129d0fd646e858308d6018402d801b004e21bc1fa895f0c5207f446a495f88d6018402d83f50c52273a46ac1ed00c2017402d8de5299a38c2468c2151ce52206a1382d88b072244a6794d10b06017402d80250036220446888d5027604f46e3895f0245235602d8e1f134a1a9a468d4d3019202e402d8eb31c422694a588ebd04320b0c7394881a99e53442c180c900b6006c01381fd1102234446a8eb31c4252c410a92f71ce5235602d8e3691a3220400d802703fa017402d802511a253544af81231b9a04e46f248d191aa138c46854d5819202e402e805b004a006c10a895f02460b0c4e0cdeb027237424afc0cb018e4e5c2b848818036009c0fe94d312be220427188d503da2702a69c05f00b6393a4d2c0cb0172534a4b2c05f00ba016c6f3805f00b604e46e7495f80be016c71348818036009c0fe805f00b623444d481ed1c4d21be4378881134a13e44af488189c6139c4b2486f910221bc26f8878a9a718a424854cf85fa533aa68c9ad0b063aee030805d00b63aec6fc84c91d49533e2c19150a99b13244d654cb9d0604ec6f654c9a98a374c02e805b298f04dc6f654c580b6385aa61c20b0e1a04c2a60cdf5026e3762a5fc0250036048aa5dc05d00b637e471181371bb952c646a81b9119152be10a8e76a957006c01386510caa07fa9cec32f273925260ab8184919b1dc416d488b92ca21bc0dc89328b1326940dc893a8b0752bc352858305fa1622430c5df1b9d162606580b90b1225244668861092221bc030805f00b63a8475b8e4d0bbe185c44594ab110d2186030805f00b606e44b294a51d423adc4308e4c919b032c05c89330922018402f805b1d423adc4668e4c929302e40658491296123362ef8617129652ac4a448618bbe185c4e194ab1381162602d886111aa23240dc94a51c3d160ea5786a509aa142c2c1886111a22354466854705fa23240dc85890ff21f34a5054b99c26086470a54b3819202e4161458385fa160a4c7c343128b0c941b8485b915a216a2c1c0250036048ca5a94b3297a20042c18945297224d2400c911022a21922c1c0250036048ca5e805b0b06263c2c487f910021dc43cc922306ca086c71245838d66045444085470b061fe4a5d943ea97b016c6e554b3a96627142a394b9037221942c086b30ff21ff442594bb8ee2190c91181e303da175c44354b98a8e24ec4348903022a5284a5bd409244952d602f805d06a60b3c17d54b390e6263c0dc8934a963016c70f54af8d5252c41f294aea963032c05c8491295f016c74054ad8ca6175aa55c06100be52a62d285fea94f018402d8e7ca94b032c05c8490a947017c02e834905f1528608a9398a7fb1afc9fe549f87d601aa19bc193066d5276140882ca9371a1434481e0a93308ec11a9497859e5256193831ca927068c09a549186f20f241d5548f838a52361478206a91712f40915489808e516291dc023005200bc01a911b097d1ede200839b0f421eda375c4670779051e29791c680070c0c12086eb028e000c009923a8dd71c8c39087570dd6089c0028082a90f0ca436154858a42052a91dc27f2475520e0cb80f70261520602a819f0df151fe1c4868aa8fb008408f547b850e082aa39c17b024d51660718066a7f701442ea53f9a46e1a8a9f4c17d024d46361978751830e062c07d91c68c7b118c1c48412860f1a4c34a89ad1362346431e8d050aca1b2c363833306b20d6c1a986590cc630a40698d1b060e1ae43a8849f19ba1534a3d47518cde19ac29b853502820fe418493f90c710c1e34a866f0cd20c1c5eb87510c86191c6578487011e10fa3a8c66f0cd219ac35d88450f0a2064184863902820fe429c463d8d26) (ReplayFast.packedGroup 6 0x37d2a1ac05b004a006c34881231a9526a6a70859492ef0f1402e805b1a9a37bc1e383cb1bea37ec35294ec84d3017402d897704d2371c6fd89b90d4a50d24bbc05b07963754477c9b929d652fa134c4cb0192016c01388ef135253bc6ef8dc5137209a448683291cee08cc4bb54ef8d7e1b0400d80270d4a07dca74d16905fd26a600d802704da07da477c4cb0d820f14a7486c100b6377c71d85d7121a23bc0f789a88753031c02d802511de0cbc19389b902ba37346d38dc9038a011403783a89233016c48c8329137237341228da69ca74c6c0e683c500c2017c02e805b004a006c6a98e491c86379c6e78e4709960f1c1e58e4d1ca61a94a7786c1121a539c08f88c5123e0ca447789191c8153be02d805f1aa653b6a7086c2a9d71424a1a54e98d4a52f2a73c6a5004e0bfc8b48824a9c3032c05c94e0a9cb091404354e38d4a47baa6dc5a50b9d536641d86a2a9af017402d8195033e378a36fc6df08ed534e1b494b2a957031c01291c7294f0ca40af54a58ef20b7a8fcd1f91cf9527634a86a0a8671a7c8db82daa6370734030805d00b64c6c7518fe51bed4c6e98d81cc87a30f441eb8e90a637018402e805b263637c426389aca63713144d651f9879239ea7f2c4cb13593a960e4882c9ceb19340f782df0b8f509c2e34dc3850e47e2134c26310490736134806100b607346e18e5b9d463a841e98e909b87016c6e18e099d660f1c74b4dc380b6278e1e683c91d290736134806100ba016c0e68e7d1bda3a0ca6f8e16839b0f1406580b9039a12324d9c32702b925de733824111dd22a675383c91d3509be1e48e6c839b073413489b3115209ba462c0b900363f92454c06100b635941b5cd5f07923572137c8a908360f1406480b900c2017402d8053004e23147518df71c4238dc74b8191008a0dac36194e30caa10d475682bf046a37042258e7312ee035c137885286d7016c71b805f1c9e03241b58dc31ce5231645480c900c2016c4f18e31118a1b0c7048e6d06d70dac97b4e0980be018402d8e491b87085446e48c580b60184718805f1c92032405c80270caa10d415f82351b7639b413782151189278e1e280c90172017c02e805b07920f447238def1c3238bc74d81c5027606444f186c329c6194432a84351d2618bc15f8db900ea112c2ec8e6b01ae36fe10a949c93c7016c02e8def032238bc06480b9004e26e40b3832f03020cb419482c1046636e473580d704de00f439949b9804a006c08f48a9804a006c01394ab104a4c9c45486c292ef017c02d828104fe38fa48cc0c900b6009c11e823304de36bc11f8db2921b009400d88a9865e047a137c241048a38a2134d4a5039a0f14030805b04d216347428ea51c4609bc76083cb1d3109be02d8d6901921a941378e75099f4bdca5892ee84df017402d8df9032235a406580b9004a006c06e923f091a3a64a6b841b00b6017c728828100c23a940648053004e538c32a84351d5e08d46e1844b1cca00fc120885284d3016c26782691d6a0f1c74c4269839a133c48c83c504de0f1c02d88a904d239ea454c05f00b6391a134c2691152243402d802500363a6c36186a5294d22a605c805b00363a6c35286330ca2194c2e6809d1c5e00f46dc426980ba016c1348e9b1bde38640c880df0d4a111402d80531152396c03982870ffe1b9431980cb0172016c014801b0ca2194c2e6809d082638bc6dc8e930486108404348a98192009c11a86530c6509a648686c304d222a2486c02500362432454c0c900b6009400d8027023e0cbc19482331cb509a6222805b137222a448f897701b6037c6d68d4f04d126e622280e112ef0724143807300ba016c012801b0246047c34886c31bde05f41d48e06923f032405c82be921b1a4409148a980b639aa137c1cd099e246402d80250036358c7408eb70d4a5364267805b1d02246475b86a5078a534ca52856504dd0fee75584251b7d0e560ab82cf063909be02d81cd294a133c74089191d6e3a543528e1f09aa032c01484111d5622a4486805b019600a42088eab00ea01746fa819100be393405c805300360e4c1ca84251b7e05ec9d1809d1c1a39c4137865301ee0a0406e8e35137207141fd490d931225dc34a869d296a20d4a19890c9153032406380b900b6006c98d809b1c1a36fc0b584251151246602d8773879e536a267c06100b63a8426783d51d21133e3b994e500b6018473e8ea70d4a13544f186950d3a20d441987710fae133c24d9225296a247a3b9d4e500b601843b98ea490b31504a0a477380b6018470d80df00ba37c40c889191d1a016c030805d1be2031c01287730d8a216475494b50892471c90b80f71c11246602d80610192031c0128027296a24648e38e09060608ec72e54e580b60184a5285651d49538e06580b9085e1232a17d42f2449538624694d38ca218caa52c9b31389377633782da839b016c03081cd1bad21be1e294a4839b016c6ee83c5039a0fd443785171bb5073602d805d1b8e372ca6f8ddb0b1a534c6ec41cb839a072c36d54df8276132443c54dd8f5a1eac8b291ff001a04b24d9c5731365535e361832d023d26ce1fa89b329ad536e1e58e94a9b3529c36154d787ea16241e280cb0172016c24885171d6553562ce86450b8153462d285d0a95f52bc72954bd8c6618c42d285d4a963032405c86330ca6)))) (q (q (ReplayFast.packedGroup 6 0x52160cd9484a8c71914a3152c981b64b22994c03b2651089e1448226909f037c427484d81ba2132424c44b1091211e14588469573110c55c54e1834e0c3a4dcc03b1371537e0809492a733151c9cc53758a824dd213ac0e704e904ae02a812a907303a441c5315864a45fa0a3c1a7028d096e14e825aa363069c98a5131853644c20e9c1d32361535e9c08414a9a719dc29454cd82ae14e2a64c1570a6e1a2419054c580e201cc9a847618ec227729adc469053e034a9a6ce33042a39ba3b0d34d0d5e190c47e882f00de01cc3b0825103ce237a9a6c6af0c86194c4e8935b269952fe0f78250a963043416f54ab82ae37caa46c6230d520b9c2fe49678a1a14244b3839912b951ee16782f2a8270454a0954598a0e4e5aa1ac3490d914f76018801f03f94f4618e8323064e463a9e6c6870bfd4f1634482f6a77b0de41d753b588c64dbe14f8666a6430724a3d531b80a204927f4c5411fd14ade87c91010c6e42da939c399277948069008d3d0c963332900c6470c8a331a7f4c54f0a9a2baa36ac6d527ba3fa28f7ca8914aa0e6453151df8b4a17ea8dcc0e9058546267128dc51bf64cb46ef41478212051a8acc05b01c64562729c04707d2516270ec3e7291137f607193209be7127c29b4dd7834e049a6d6c545237136a62d6803695730dec20e84008dd717b437549b383ae46224d1c1090a66471a4bbc04507aa16ec1ce490d921a079c0f68ab8921b2a440f78aa091df0a54109486f87a610ac01f80db088a0de443794910f521eac3cf87c3073613bc239486f87a610ac01f80db09ba138c1cd936f08e5215626e84e309d233ba3fac07100b213140cd920129211626074949e899f01ac03480bf074b008c1dd43118c9616fa0e6c5e12919014e06580c90ccd00a60298029121a017402d8df7079237ba029c0530052243443794be80a70e942c6805d00b600a42c4890d039a35346f18df929ae133c36187f50622014c6d447f588a2017402d80b900364f444d98def083610c46f083791be603d40b485210802477c0a4405380ba016c01483a5121a16242c68df929ae11446f181cd078a00ec06b816f00a637ec1e58dee80a7016c02e805f1bce014c42a8deb05021bcc3738e530106379411e8dd6899f1b044bb43a5921a52fc014c3a5039a03cc2c4890d021a224409b91ef26360f1428a86910982127c3fa931b078a032c02d80290b1a388c70c84cf09960f2c70a89a3256e23bc36194ab1bfa148470e8411086236b49e69272a3df47bc98dc05b0d4a4adc1e58e18a5df150424c84b0a4e7016c02f8e13050201bc2c694bb033e114493952db8a6e106295bc05b1c49246601d89189b7f07146df4fe5a5de0bfa23bc7c908ed3bee8ea82069cf34ed42c54dab8b1a4c12187c53102bd096e187825a90f307dc2ea431180e201bc03980c9018e016c012802710f236ac6d9831104660cbc0ae487980e201d405c805b003626cc9e884311c15215606480b90d4a4bdca588633057e1a3c8b444cf878a032402d8d4f1c320f2c71286a5099d1b560b781691df50e961d294cd12190e964868e790daa0e9443c46d59cf2016c0e68e210b12243442a819100b6017c72780f3019202e4029812b0e123f943b580d701ba37047398e9706f2010c36a8e6304ae0afa7f2c05f00b6393c140828d1ce6534c7474e918ffa1e5a73cc05b039a247e09b8e2090a7265425f4589839a0434a64805b1d223a044868445039a01746f680531c2e215406f8589123e016c02e8ded0322017c7218053004a1cd48ff81bd051a0a1c0b381691cf2214c72c4e91878a032c05c849100b601746f6890d1c2e537c43c8e83099616347424e7d833e132c0964e53848a020a2c4c5730b1126ce06380b9004a006c0bf89b30131375e00d92b68b1315ec2c449b982de26e236ac07303921b524dcc0d7010926a6380871e923f1c2c095491982de4b6a486c05b00c201746f881cd1c3604dc44845838076035c2c148c58b9e09a634284c0839b0f1406580b9039a1244030805b04d21dce73e8e7b078e3a02134c2690ee51fd6030805b1c32387c1e38e1a8ee7018402d83a987523a4475083d51d4d0ea63b98e9b078e3ada134d31b29c6073698d81cd00c2016c72982690fea386c02d8e19286a154c1e2805b0796389435283a91c2a52cc4d492ee8753016c02e8de30996372c1e58e250d4a1144a1a83c5050223bc36194e7118a24649e683a891df154c4d447f5a98a09a67298573039a0f14030805b032a09a46ac8dd31cfa39ec22883c71d021fd44778fe51b6d23be37780cb0172016c029802500de035c01f86fb051a0a1c2468e791cb2106c042816702d6214e9e28e048feb016c0308e7d00ba37b426584510fea157a134ce53263607341e280c900c2016c0298027286a09a47488dd711de3a9ca708dbb007e214c360890d29ce26e448f8e3102ce0ca47368233042a1bb472e485380c2016c74894e11b7600fc06b81950aa6165442986c2a9c3154c462859529c21b0a477c06100b60f141ea8ea111de36ec7f2d4e10d86231648688c491df016c03083d51d4206541e280d7007e214c47786c290a7032c06480b900c2016c0298027091a106c32a842f046a3a7c72e844d050e214c12082bf1cd909a698d81cd04d23f944bb54e1819602e421a848ca97f017402d8def078e) (q (ReplayFast.packedGroup 6 0x338a049c6510046024caae563d85560d82a9dc031024553de16a831a99df33bca7b962b14ca215466f4cef99de54ecb1e4cef99aa33bc2728c76ac7b322c26c8d0cac7704d417c4879806a008c2d38878ac731054b1bc46108c61b1ab1ac517097958ce28b84c2ac630c7418f807b05a958be2a99614ac5b01e403d831e94f729ec2718d06ac5713ec27084f7147d586619495f502a65862b14d62909d213f463f5629948213945345619865257d4b0c814f02690b5e014896c85ab0b5416b8036ac4f01e403b8188ac4b055c19495f4ac3b0c7c03d961cac470d0c1b7562189c213ec5375357907e4d5aaaed55d0879587e21e80e7092158761a19197063e586e14f86c8ac330b3c1a995cb05f5463e18d918f0d15585e08c91d9037958561a186caac2721148ce9124ac2304349bf55e7abce191c3248bc8ab3f13e4acf54eda9da1492b07cd2b0c922f72b06cd470c922fc2b05c4d50985582624a867b2a9151c619f82cf28e1581e0f382d8ac0b19245f05603892a12f2b00c5ff0bfa57fe23383baabfb1944a2455fb8d1e1944a435549aa921302afcc1d503ed5496a92875eabef04340c255f5859e0d4c18e55f3859e0d4c18d55f1904257be3c98364abdb06dcae98178abd7169430285d2a0ef19442ea4fc99f9241daacdd46f067e566a7e4cfc9099641baaf4c24505bd579e666864f17d957962a5854915e1578e0d9943eabc334f43268becabbf138427d8a6ca6ff4dfc33486752861252e89788350cf2252aaeec66f1101576e0268098abb3043426a9523aa461a8aaebc1b302e557560f682deaba71cac39791930d7619d416d54ff8a9653faae8c1ef03da2ceaae7c5ad0d1557360f781ed1685572e4d9831aab8f1a14ae355c986420c7414e8234ab8f083c30155c5ab8a0b729bfd347105619bc9bf4b9183ce2e42ae2c10d098150a6a1482de96432c842a4854b15dd32ee2a88a9e964332ec2a88b20ab87127cae0c051098156fe34682cf0d155436a868234ab7b0b3c191512d8c8a44b4a3055bb8936337a8cfc541233d56e60f781ed1669467e1cc919eaadb55b434e5161a2c25182adbc7f30f5d56d608a84b2ab670454ab2550d8b525432ad8c7792b5956be3499346ab5b19bc16c55ab822a54caad4c0310469569e33f85fa902b20543d755a59b7e3b32ad1c3570d954d269a48638ab43509c16f559f837239e2acec7990e915666acc884a93db04544f6559b936651eaaccc7d32825565ea059412ab2b05040b954638c26518aac9c6c70cb218e2050c04f0141532619494c8a8ff0e1ca3f54a5a94a1aea5e2c645178945fe19282cf22fd2f965f2864d0c962f1a5f2cbe50c9e33125e2c6490c8e2f12ac8c4ed2b1f045ca99558d9892326c573854915f5326e2a58551193531262a685470a9e2bb2568cc490aa22b42ac5c4e115ed56260db9270aa675034a9951b781ce026a7c1d1b70d393da67b48f8302d63b92ac3c1ed2735561622b8412ab0701fc13d558183da2ddaabfc7770ef21f4c35d8673096d55f61a986caaaf753b425b510d859e4eb2885c38108be104a883d10d22160f1c88355798c8a2082abbc4db161155d69ee8272aae71abc2ce86452ae345842e0556f8942127c20c556d906a1f8488b556b817e1062ab4c4e11a05559e2aa86b1287d5596a9186a0aac7446c25e5561aa461a72aafc555287d557620c8457087d556e0db89fc89271614249869caab300cc20c555786565452aaac0fb023d4686a5e85d6861b468418654e78d2a539aaa9c2930475554601880330476034420c5541819a033caa04e919d220d92aa7c10d24494d460a09350aa9b00cc0118122aa9700c48e35549821a0b6aaa3c48501a5494692886a0a44f045491353418c8a4d02aa2c38908314d9641a87cd26c954b635785a30d261d0ca9652cd892e34128d6d1ad25994f9e35993e690171f4c40554d388c60a7caa04c95908a32548ce94d2aa870e242e741df83be07442e85541847600d420c553f89b613c4640553d89da54ee2788c88aa730bd4a9bc1a30202057aa9ac1e30ba954ce3509531906a1dc43e694eeaa5f19ec259496992d21a8aa96c8350d3d3776410882b106a464c6ee869eaa570ccc0a09494aa5306dc0bc54db8c46536a9c4d389096d549e3528e16aa4b464c16f54f589de53d2a91d2851069467e24c933f233e12c2a90c1171635547e0f68ba0aa3b45541f851c1892e47023fbd19d0fed546e01181fcaa33009c064823aaa2f0ae413d55158d1a1b0aa89c4930d4554469a891ad2445543e2d186970db554360e885d4aa170e5c8c25509819200daa83c4830a1a163a8e0c1170d2a4702a82c1f50ba94dfe8c982daa3d701548f54c958d5e4dfa275c4eb09da3252a81c117097312e4a80d40905bd53fe0db8172a9fb075c14d823aa9f70f74301862ca9f306dc63254f789d613b426b8c82a9eb13ac26b8a3ea9e72cbc3228b2aa9e3191467854eb8d5e1914a7554ef896653b633d82daa6ab1acc9aa54eb8b3a4dfa916d22d0d45539e270934680070a0c001473381ae1cca8f1c19923c51bd607286f48ddb015c37647f588a21fd248cc0d712314ff635e93fca9cb038415a53c9888e4f22421c19f1085474614491d0a607119c98152bd84324af29e8c68727a149ce3229272a2b301dc8ac54e3807a5392a50c5472941) (ReplayFast.packedGroup 6 0x18e2b4bc6452d2d326e2a78c9aabdf1954a8254618c8a51828acc1ad22b1538e06c94e2a653035c99454dd8ca65c823b5c0550ed51e360c9878ca2e30154a6e41cd8bc245c40e655e983225c3a9ebc04b23650926af486b504924f5caf755e9904220ac3c991932bd20d92baac2b9056e034aba9c5431055502ea0982c928155d4636382a50d955d3e0248066ae9b141c2c9574b8cca1b2298fd31f0d995d2608b9224a30b15348c257478ad61652ba2cdad232b465491257438d920a7cb61831f020e057a91bd2370d3d5d06164973f822250c2b9ec40b0a695cee1a6834b01a55ce61a586c905324662b9bc5650b29588e1929622ae6b06dc2a58584ae67351c3238cd0aa2f022ca8b573180ee01f421e572f80f201f429d57019d2e5c0475e572d80f201dc0c1572b81c60272b94c5a70b9d000e06c8002ae4f1504410550981865422b92c1371bd531b6196818a98cf319c2a3854d18d9539e2a494e6ae47127c25191c6ae4316a40f985d083bf077c11d54c78316061c07d93b6849f089412754759c2e531c6e9463b844a5beca3a863aaa97069c0c141eb83d6488a9d0c1e72741511e25084c09857511c61585431811303632786491819511e29f8549180d312e3278649189542ae03c807b0641410e85494472085415eaa58232a09306b418e4f199e3242ac79b824320ad3c6678c823f048a3cb278ccf190482412215dc0b701860aeab8fc293046d5c760869522a59300fc964571b83a208e2b8cc6870b9d5c5e0d291c6a67300c499c57158b4e1752b89cdf71bb55c46096800d0ffd5c3e079812c9bef247c6fb570d853a08eab85c63704515c261c38410ae0f130434484a32236073c931d26305ed5c1624f9634ac7b0a8410953a1ac7a4e849115703881a10dab80c3cb1d45458e253815522c6595429d51638a6a14dc209815522c55bfe0a88536adfb5bdc34556f183721d22acfc5492b3d58aeb788e2cac5358acb1456fb83ce488ab7cc2f721a704143455065a1a6419411f90b4adef0b44b7b519ba3361a8ab78d6f11cd15bde1698036adeb0a8c10956f3a192443c1819008ade3085472156ef8d120bcab31d4f52cc55bb607e80ff0d155bae16982f29887310c734543b834e061a627c08b030d3116069808b2319310e10c8e429463136ca1d4a2f946228bc27984d9146528c66278c4309ce28c252cd6dd14b128be51784dd18895ba62528412adcf0a6436456e583de50a2b6ec4db1a09298653084db09ea29b252cca5909d2334ab6dd6dd2db613cc26e8c82adc35b8421d56e399f62a3c26e8d1eadc34ccc204915a943313c427e8a569427284c5dc84fd1431284e27284e91425336eb7196e094c3336c2748a60adc35b8466e56e389b613d453756e189d2298ab6fc42f0d855b7666f8a6509ce31f2b6dca4709b229c22e3c5c705b151762ce945cadb307bc5f6463f844618fab6bc1352da918fe1fc863eadab0bfc17c46398b3a18e2309c6130c2a2d72966c49925995b4e672854319415b4630a8b5698e70e6463956cf82ae599ab66c56526ed59aeb358844ad971434b64c6270d4d5b1e286943c997332e42a08543194532e6673854d19715b161948357029e0c72639c39718e551161c98617288956ee24c95baad870d54b0d831aad83121c23f80d2ad7f138427d8a6aa8f318e4a3c8526ac271abc2a19612abbb57742e056bd89d22a0a6d4c5ab1b515aee0ab831cad730b7c08684c2ad6f5a6c92556b581be1b4aa6cd4d90b815ace2a38b70ab970d4cae5534389c24d0a533c4e109f6299ab58c15722fd5abe91e8472ad5b038423a56ab8f361b92a6cc80929b15aa611186590c755a9e111824ead4b06e471056a3acd61dba939c399072e31c2405c80b24e54a2e9458802a83b0b64302941cab970b3cae5947aad432d942a18b8aad3f1b2cb4ed68b0ae15a6e0a08184ad3313bc08a952f905646ac3e7952eabc35784324864517cd5a5e2ce863aaa4b07bca928250ad2b151c5e751618d5e4582a0ed42728395a4e0f7888191025072b48c6b10d5e34aa692c6b10d5e34929fac82f0b3a4fd2b47d1af27420b6ab46c7710e255a2e364968988d21b2ab43c56d081614e2aafc53f2abd5a162308570ad07118ca3f8418aa8f11f4aa35681a8f218e2b3fc4b710165182304c609273559f60f785c4943f06e450f567b8cae1b0a5f2cbc517c959e697f83c2a8170454a055667830a061c63fc04d02452906b338c7f09ba2902b3bc6290d4d4d0e34a9342a91b1694a4656758cb2154c363543781a20a7ca1b567388d215c2acec1b92b3a1aeab38c461082959be22b8414acdb1bfc3d4566ba33a1492b34c1b9287d599e26c84f314d154ee010953aaccb1ac43578cb4acc7337426f8c7aacc3154cb2fc3330d95567e237959eacbb26ccb2dc2e7063559662d296578ca2173ab0ec031006a12a2acbc1152b2d51461a1961c8b03151c2c087f90f9a5142b2ac461082546161c89184aca7153466056518a923282ac9c5532b251d4e0e386d70ea64922b27c4f52b5559362d285d2a6bb1a549ae564b8aa61b2ab17d62f0a455926b24864f0c8e2f32b24cc9f0c922efaafbc1412bed591e24c91249a431ac43578d20ac8b1a3c2d2868a98cf319c2a48c76ac874d5c3bc82d90cea19bc9a356418cea0b62b1fccf70c922f3a671c6b10d5e))) (q (ReplayFast.packedGroup 6 0x1d0e0218742a39b03848e654798c8e0ffc2a19478aa87550c209518f863246c48c757a18d2244fabcfc1e929a95e761c3852d08315e6eb768036af331a44bcbc2f305ee06a4b7c81349baf14ec6eb8534af2b4f5411a579383de252aa57c23122dd50e68c99438a91b07b44a550a18ca6472284fc6530ba1421ea4686c8a093069c8244f1fa95e38ea002d09f2142421c0028f1eaf23015402c8df0af1f1b040c35789839e4cc2b95c6c725ca1b223fdc6950aaa1feab0bc0f30322585aa0bc0472e552f1e2128243178d4a2e027938aa2ef096415e43118a8212642ce839906220ffc9454fe18936505a778c05122ee047c0ad831c8e775e247f08ef081b3091406c873aaf1b19442eb578b81f603fc29b578982de3bc2bc3c16f02d23bb2206c40d0715400e039807120055e1626495e8af0710945e45689ad12199abc0c29f04755dfe22c83c0aefb5df483390d5042a4262bbed77d0436085c842577da09a086481c577bae761b2a64ac6af0a7e3252888c3930621428e2a78820a13b14243534fe39fc642742ed90a29fc7177c2ee91109e0f3f8c0b681691e0d3f8e779816f1fc53c167828ed8aef34b1cbbac02300cd3d8e76f8f6702d63dfa7b0cf6102d63dda782cf7902d63d8a0e6ced71d9a3b6422981c506f20f240e64ef19e0a05a47784fe182da3f8269dcd3b2eea2e8a69dcd3b1732181c5ce4d3b8c1e185469d5777809657e2bbacd410c1635123b4c6171a8106fe0df87370ed15dce6f5813b1ce55dc671b813b1bc95dbe0ec8212aedb5bb408f576b83aa4cc2bb3c32d030d08ce9ea8232aebb075c2f78212aeb7146c0af5725a7aa462ab87c6990c655a961be844b0759597e05d80cf0919577628486aaab6f4a0ca3754bb834e0572a5ad7251ba152ae03980711ddd473614291cd29c90abe0e3823f055d49160c892452431524609b8ed2a83b1e94377530981d64c229c9c04b03fa07dc591c6530b9d2b5659189fb03722b52961c0df25854e1e0248122a657117c1c083c2a5c34cf41d68ad38022005c4164a33946606e40db89f2946728cc0d98ad2a5770f349705297ab6e1972330c4550cc1465e2b285369297252c33595dc9297252c34f4fc3822e3aee2a795329c4715549c34df9888611d26fbc54b287d278608684be93a71a1429b853b071259524e2c461082126b62ad81490e3a1fb24cfc545104126262ce8809103e5d742e0497788624e4a4a9c50d0d4d1eee35384d5104250fc3c984058aa6597c1b1422b8bc217748784229973e191c5b5400b86520c74341831f00f6521c32a9196800f195415e40058c6e0a142278421001609040038005080608a43ab87ba801710841208637050a0384227800b010e1b943a7879b0456050c202401986f6011400c493f81c20ac423a87c90ed924d620e89769263067c263970e92231144a484903888a1324a48490181d6016c0d69296912f01ec14d80d29117112c1be83aa90e703d40c7814890d30404a704865833e4aea3a1c379079215d6257839a825726e4995812a87eb039c22b84310136008c2084041808226b2065d22500a750249cc40418e86031c06580410ae2154c1fa89c500a615d4289849f296a21944a98df912052196063805f004a219449882c909820434bb3968e90cb448441f87992ece46ba3a1c0c7019601042b8855307ea271443485758aea52d43a1457580ba016c012801b09c65c4c9cb812280a701042a980c7019615c402983f5138a52d43a1805f00ba0d2417d868910ca24c489088350f9a52842ba891090cb2714a5a8743138a3f0c4329397133d21964e284e300ba016c6fb88868e87225c3a1886480a701042a983f5018e032c2b8805310d3225ca5a869510d22192029c0c7019601042b8855307ea144c24f80530aeb017c02e94b5069224c417d9121058e20d43b8954880a7031c06580410ae2154c1fa8513093e2714a1a83491bf20b243598691004a006c260810d023e489419691930d86190c41585491312014c32a86512eb62784480941d13a50106a2f8041112221cc4e285550052388c2ba81b9111624fca5a8903281624d42858eba9f87151ca054ebb9bf2254a711c04100c2016c711805d00b6378a711c4cb1c3521ce439945f138a138c2aa805d00b6009400d9713023e048c71181b9120652ac49f4e2380c201747114873938a138c030805d00b621cca2f8df7110e254c0dc8e239f86132c81648878d2a50ba439c8730d56253a439c9c500b65a923a1c2c90d66138434a949d285e20d408687710f9a4e14911887303c6151c24b935d23061d0c32185bd0b3217544434df98d2a21a626a8699285e144c24ec10d270101064e2805d00b60fd4a5d889709c21a54a4e945f296a20d4419883d10d221943b887d70ffa50bc9119735093a010475d85130956046437e87071c4604ac6fc54bb87ea271402d94bb28be5dac4a954bb938a138c34a89c500b6517ca5a94bb021a50bc481976b8372388abb4c6532891134620d8412893b03cc24e84d0aecf0cccb6b430985920c22b9fc4fb2e7d5d9609b8e24aec71a1c17b57618d660b2436d575f8ee21acc16496090db54f969f2869caebb5a5c0f1822304e55d6e030805f00ba17fc34382faaeb3194c13485d4aeaf17e4b7a54e5850a53928e8c19923a157a609b95e8ae43025c98b46398c8a) (q (ReplayFast.packedGroup 6 0x23e6a5c8e2491ef5c640fc48f5a61221da460c2171c7922d646088b491db3844473c2171c25231e24c93730a45230646081b903662a52460cb5103622a7a45aca0b140a06dc4f4487f9ba221fc6ef48b1820e057243fc2191b9d21de78f887f10ee21fc71548a781d65d3a451c8a315ee13cc56f48a389ce137456e489f8b7631e2442d5b916a521fe78f821b042e390243bc2191c4d21b60dc8e910b09219e074806a90bf191cb0946d58d2a28c231ac6b30d5e24aa190c49709b612ca160c6d51ec5092e088937e800b001444a885f0642001443382c104950c8603b8079021a060c31a42c19eb226fc03b80790a8a150c46089872f1e5cc2125c00510ce3d644df86b104961ddc3968561125e0b044ed93eb26fd0b067ac89bf112a02dc03b802b003a01e408f88c11ec6050c6d681b31392141c0338dc88497030c05b802b003a01ec03c922505be0b6c49781e3058e19bc72b832122de0b0419488ff268e047c12588c690cf225403b802b003a01e4091899d030613d408a8ebb1181217e27489b08c6b225408888c08be7141c261453d8a7a260429f897e8a7b150c2a489b6824b0bfc17a40c187fe191cb408522800b279c00280c5005e0f0c062802f000a0eec30289cf238603040028e5d00ee00ac00e80790c0a048c0c1812500fa01dc35383db0872326c62488b0824b01dc03c801d0056048c0c1887700fa217c09285f3059218d4491853d1255049600e802b024601dc03c818310ee21b409282c9123a2454acc886690db01dc03c81830d6635e46b88d7d02d6228a42fc93d10da24e4a0589068be701dc03c801d0056048c0c1887705b61ddc3b8872d0f2618d42f9888512462644a0589a68c6b217c45a88b12816228a2f9c07d036e3d74a7f8f7b06c618d4181892a8a7b06dc7ae86351ef5049603b8079003a00ac091818310ee46aa060c1250a360014017802b0c0a03042f986a70a1612a4adf40c18182031472e81250a3615c436341259cba229c29e89cd00fa01dc015801d00f223d447388f72c3223e47ac8125113e23b40db81171eba3dec31b8f688a7b229c72e80770056007403c86050d4e142c091818310ee23fc03e807b00f2277c8b783330d8a1a24163853d128626dcb47887e914f08f400280c3016e18141608e01047a007401686c10d4e0f84a2481ff114d397e12182411f0d397600280c5005e279c1dd96cb0785395e19290aa9c17195489f49d98d0e17ea4a6c54b2b11249e0d881111ed5218606280c11eb214242b846118c0a273a15dc49b0a490016493802d0186084c4a682bb00ee00ac00e80790c0a279c3c4800512a6427409189d90306218430840058f1203140618667000a36ce3289730800b00b40618213018a02dc24789d9000a36cc72a4e01859e42aa002c07b1c0201f47f1807700f217742ed80051fe5380670085dd0bb64202700d0bf0bbe420a6d9c5df1d51276e1979406939b01ec03c82cf22dd218603b8079115a218446c494d818602dc30282c3139e279a493c2bb0c0a238c00e802d0c0a07dcb2648e38b4a2c8a464c8c91b9523667848f04917b39b42ef8e40914f01dc03d88999b6622646d7823f1b69226612082431c55184644c88bd0c22229a463c07700f63b3c765823f1da11fbe76585bb1dad0aee15d8789816e00748aa456180f601e42b042bb80f601e415d856186a656f215dc8c705761fbc47185db0bbe030c03b801d00f600b403c86050d52084c0fe8e271c7e38046d88e55038e090c2b08e4523a21e24113456185d21b146f385611ca11fbe061801d00f600b403c8605139a276c49389cf129a084c46c81fd03da488c6ff8e291c4e1dc418182192589158603c8e01032e01f4725837d0896132c29085610fde1eac1d583cb1c8d26961be844b079610944d283ac9bd31eac1d64dbb80f601e446b48c79b76231c4f349df80f601e4193831e918f181435482fd118d235e192831e918f030c05b8077003a01ec016807903fa0b0c13895bd13be38a472b88d70436231a6ddcdbb0c0a1aa44f34dbb8576279c17e860500f636ec70580791c06176417382e90c0237a436280f710863992705c605018602dc00e802d05ce180436282c32afa07f44efc07700f609c447f89df044a24ba6ddcdbb05ce01ec03e8e5f00f2382c2ec80c3016e01b43028e4b0c020a1c0e486c51d5e066c228882d0432495c7374dbb80fa01dc9914db39b6638a41228e568577279c03b80c3016e007403d802d0c0a273c0fe8e31057627561618270857701dc6dd807b1cba090c15d88c7043639b2471c9d50c16238abecc50b098509a61349076afaf1abc323855110415f5635c948d8c2a5232be9c32f2f615f4620585630a692b1e2a48551158d54163299504af9f16a40f99076af9b1a3c329936086330c6434557cb82ae061a087c2cd021e0b6abe4c54b10415eee34797baaf8f10ac09557c584ae480abe1d29f06e95f061fc8638af471a3434897a319f55efe2ec862caf7b49fc2fe55d199e607b45bd4b91aba22e445ef57bb84ca07e2bdcc67905b15ede347868d0c655ed63d387d8af671a3c3488ce903da2dcabd8d75506e15ebe3269792a3af475c2df4efb8f5e07141408efaaf5b0a0410357ab8dce26e2bd4c7a70f3945863229160af4f045458257a589ea29aabd1c115151d295e4f9811714ad) (ReplayFast.packedGroup 6 0x3b447698ee5050a3b24094818d05ce3b541af884d0ec61e1c19d40658f5a3b243fa8ee51d8a01941d18ed101ba47ac99147ad8fea3b9476280bb019a38f476c87ad0bb2084c0108035141a019a71ec0cd1cae17c410947f5825202ec0668e3d04261fd4bab85d90bde3b646d388159dc63b148aa806b1d92012c1e2813b1dae1fbc76f930906f23b7422288149c7b02ec01093a49bf3033c05d8aa187c20e961d2806680cb02ec03241299bf2369c55085d91d9202ec09485ef0be23b9476c87ad154704ec03583eb1dbd1eb605d8ed71d9238f4229837901be0f1c8f583ad1daa1eb40d281ad22ca4ec44328ee08253083c0948ee307463b4410d92b11d952a8605d80cd00ca084a506cec907d642041f48edf1dae3b6476e812f22ce240a416c29126451fd606682130bde02ec6d38ee322aa012cb2687ef141906be76f8ec902763b147698f5d1dbe369c764813b1d8a068c7638071030602ec8aa804b1d96063414681c50fea3b8c3f78217298620b40d78aa12c9a2a8aa61cda701763b7c8aa8ec902763b140d18ec7051a1fd47718023019e17642ef83c31db1157e2af87f10f591fd66d38ed700d60f8c1f48ed91dba037c3fa54b987061302a41d1d11d9d47ae0c6829108a647ac2658ee1034e3b1c9d880710ed547ae8b891eb00e64fae0088ecf076617649ed53a984aa0afa9d2d1551b4d4dce26586c51dc14cb62fc893ca64736b476a4f1f83ae37241d1c0e9052a084c1d191549393269c3e4871087473b14764914b1dc6008c01c804b0fde59341d18ed71dc63b741ea8ec901d20a5403589c907c23b6422283791e3e1ea43d6879f0fe20e7420d89df2caa105c770851b0af6132c2ad49c99dba3b24771800500be3b7c1f6857f027617e41db8a7d1dca034c2c88449034e272476343a39dae176476480e91dc64c2476f83d7027601ac1ef8ed9099204bc8b393bc839b3b2406f83a3078a0fac76f8ed7039a269c962c37901be111402c87c30f921eac1d685d927b63b3c039828b22961bea95ec3df2eea451a944d2890e8a1ec426493bca50f0dec49a527b833a015400791ff242e486c009820a801f003400794c2a4af09f414a8ecd0392479e105870d2905452e0c8914aa31308fc15850d38206434a8a5cec503260bc61788ed498870aa423580ef217e310a8a2cedd227f03ac6d350bf81d23b441f190bf1dc608646d68ecca17f3b241f08edf0276283a841c7c30f7e1c2cb88508187c617c49d383bc9fe7007403e80b7000a3b6c771806707d23b741f18e6f1db13f8e02d80e901a53dee0c982830ffd3da6039828923fd3d8e14082871da24a1c7674f5f870245127aec2eb1d993c7e1d693a90bb2177c7728ecd00ca5bd2784c0e1078e1f0c4c34e6f9c0239ba782c101026939be7828e6f1da13c167828ee127723b5c07480df088616248aa8edf003e4aec3e187ab1206496c7624f05a772037c221857b08e61f0c3d5888b098a162476f4e6f8886037c02c80751d4a39bc7708195229539be7378ebb8322063c76294df1d8d39be752805900ea110c06f86f30f6a1ffc3df8e6f01be269c76f4e6f888601d41f591791d963abc76c8e6f0ae601ac76b80bb017e4c1455c4eafa5aa17642f895a49d4b09f413f8281050a3b3c766975d1dc93a46140844500b2038423484631dc23b6c03a8ec9032a15ec3ff8e6f8f7e38042228e65a77211ca72ec4491dc9395e0e78ecb03b6019259ececf1d963b44138823f1679076e0ed81d71d9e078c05f80e91da209c411f8e4107c63b8c2e987ef167b086c59e4e41806a0eea32ec4510cba3b8271ecedd07d201aa40ac815075938ae07084789c030f1c76b4df99d8a37261758ed2902b205430e4db588c25e726d6c2e71da535e61bd8ed69a6301cc7524ce9843208547718ecb1b4e2bfc8f98edc95ff178422980e116a23b8c6d391791dbe3b244d383cd15fe1f0a480c0dd032a096a32ec44b088a3b6c76e807d120108ce1198ecf1b861d143c8865d0c6e3b6c64dc53122e908ce23281ad00b635bc14e93b3062e051c76481911d8a4c64518823284b7177410c825b00e601c40078ecf1d8e4af418b829d047a08da12dc28100ae20b46df920d03860724765823d1d9e096c9d2918b0626572263cd11d1745310e7628c2f85d23b4a5cbd15d1db52e0629684a896eb471c5a9c32903152bfe3d58aff07592d462ed83cf050a111457f83ad24f61eba57fc3791dad1ece3b187b30cbd2b7e10b929f1d952a562f0837908a60eca3b2c77f061106fe3b2835f032606fa518c32f0116062a502c6af1409285e27a84fb19d11cee39d8f5e9417282c08881151561282e50b811713d5030624d80c0940b1ac43598c2e93d34ee47d949df93be3edc2128edc93bf10ac20e8eda9393037c09d857f07b211e43e1870b23cd26de1bc93a89363119cbab85f9006a0f0a097c191099204ba4d3c4450afe0f3423c499d80460ef24c8c41d130e18dc201c7c10f6a100a4c3c41d1bf12606504811713d125fe347868d12fe5ecc26d8d3103da2e5a4bfc68f0d1a1a4426b84e12ba1250e5ba8b9b09b62e0249ec467078524e691e847492571a3417f8d58924747a48b8891d802a0eaa48ac9fb022a2bfa483cdc51b6a08646d848ff98863a1a45ec87f11f2462445e82191bce4cb46d848bda96a22f46da816f13f5))))) (q (q (q (ReplayFast.packedGroup 6 0x115c76d852101521c843f881490aba06d4764422d9dca0404763819906663724766805700e2040c39280f1006600c48f58ecf03920c0c3aa822d0c6e3b6c91080b50e42052c28d915b0d9d4886019802500560194220844908a6104c76e8ed92a8e4b1a3aac0710e4a03c43aa920b0e421bcc0a58453089e146c76c91751db547ae11d94950469479e2fb868aa2930c0411d482d8062084a392c725229220b477251498e4a09f4018914904763b3c1449322a29300ac13e80250e4a00cc00f80311ade0b548a491d38426459e2fa868aa29309f4018810922914596a4a89b3064545261a994992b791c9613e802b00ca3b341408ed10e4a36fa7b1c03104751c9676682871d9e09f4018823b051e3b942318edb08d23b840128f631dba0a1c767828d1daa03c418083171d8e1484a4287250f7a2ae476b4f63851e3b94032845d1ec5451e09a8ec4880711242358edb13be37e431b837b080544360ca925ca1030a3c26585e123cd3dee14c80d3058611a4a2f4f5d88920a448ff4ebb80ca04d2757ced9078a3abc2f08ecd258a213a757ced906f211141e283ad0f561f0c4274e579dae3b641bc844500b201f41e2881500ca118472b8ee51d92369c02d80e91fc649fc94182971d9a3b3c76a85e1032637a47b44e5780ca118414c8dbf9fc6369a30ec8150c3a269c76c461d878a18744278ee08c3b36fc1e2857f09aa20542358d6f07ee38ac23d844908363b9431e91490c3a14b476581d5272537e640a846b1db6277c22184728c3b18746dfc3e31b4d1876771821b000a078c1e280611dae1fbc30e8ed518864b8a30ec57f102a11ac42687670eda204c3e4861d08f6176499589de9073119c03282991fc6007400288391dc524d614080dd038a081c39e91d50f3e24d4770844729022b7e03a8b96926b119c96a915d077617b476d8ed706ee24d47714aa18bb2177c77183eb23a528361f480ed00d5255614c92208f5b0654764476b85165c2a263c2990ccd0ebe8b883aa874b03ac03541afa59e008c0d78ee322a6008c41c8ed11d4a3b2406e83811db601d476b8383006635bc76e843913be110c1d28edf0afe0f4c23989550f821efc3da87ff1ef62ae40c78ed50a363b1c96a910d2e2d0e9676480dd1d763abc8bc8eca835f4b3c1c08ed7035e10e44ef8edd07aa31c20d7d2cf01d65dd20c6c06504fa0a147f18ed08167085c10c8ecb229a3b42056d1d5264101966d38065078a0ebc76c80cf01760e92032cda701663b7403284431db60ebc76c80ad1dbe04b61f0915c815b02cc76e8065088e3b840d68ed503563b1476481a7276220542bf813b15be4912032c0b31dba20540c687ad1d92369c0d78ed5035206940d68ec527623b8403280ad1dbe131c0968a0d0e2102b66d383af1bf23b62032c0ad01663b7440a83af1db20194766818d017604ec76f83e10dee219c7658dbf1da106be0598edd102a1eb46d380ad1d920ebc76c80651d9a015c0c680cf01760a3405a87370ed63b140d58ee10af62b7c0e08aa1035d2b7e05d80cd06ba0d7c1618ed0835f06ac0d78ee08ed70194766805701663b7440a80ad031a0a348ff921b075e3b6410580131bf21dac551c13b1dbd02b60598edd102a0ebc76c80651d9a033c03a8071015a3b6c7638381034606940d38ec51daa3b8493d84c707760f8476f4a0d8f92213a40ac0df1d911eb62ec83af1db202cc76e8da71d9220541f183e11dc63b5c76f857f0f5a0ebc76c932b01663b740328ecd00ae06340668edb13be0dec23987c30f7e1e843ff8935050e0a047658ecf1da2074412a8234902b0ebc76c80cf07811eb603a87ac875f369c1d788148abf0f1c96f43af81663b7422283af1d8a068c7638071031a019476680571d92037c0d48ed5051a02d43f891ff0f5606ac77089c91dbe13149e443af81663b7422280651d9a015c0c683af1dbe3b2406f855f09963b840d681a71daa3b1c146807123fe1eac6d3881513930f141f58ee3255e3b5a2afc0b31dba3b2406f844500ca3b3402b818d0176369c5068ed5034a3b1c03889c90abe47fc3d583b1078a01aa2afc9c901663b747648a0d1daa06b4770857b088a0194766818d05023b4455183c50abe0ec2551c8671b4d27266d383af1dbe019476680bb139128360598edd1d92111406f8da7075e3b7c0328ecd01760a3493d89c98bbe527c77143af9d9202cc76e80df139204ba059c0651d9a369c5068ee301663b4456f8da71d923d7476f83af0e222a8c762812f1db20f7c72b412f827604ba551c0b31da2369c5518a0d1dc6019476680bb03524a7c76a8ecb22aa0a340e280232102081a7aec0b31da2369c1f3886695471d141d7c7b11cae28347718da700ca3b341e283e707be3b7c76c8ed70bbe4ef426284c915463b82059ca0d1dc6369c76480651d9a063410c828101ba3d741e283e707be3b7c76c8ed70bbe0de497080b308a21d1477087b103560ebc2648ec4a10317642ef91471db13d760328ecd141a3b8c10c8e579b4e02ec37b8a0d1dc61fbcb2f978d173138f61f480bb019a0afc97b91272cbd2a8e0d58ec4941b369c1f48815817601aa3fad3d5047502ce05980651d9a177c10447ada6563b6a094c0dd1d9101966e48da71d8a02ec764806515461eb2032c7f51dca04a405d8ee3141a3b642ed881500c928363fa8e570746) (ReplayFast.packedGroup 6 0x89c76c80b51d8a1c94052819d1dca178493d8ed5052e0a747688ecf19d2370c3a287b1152a3b5a052c22d040a3b341138ed9016a3b1407880a502523b4414c829302623b94767870f0bc202b20cec22d016a3b1439280f1054a0a7c76a8ecf033a1bc2116c2051d9a003c77082271db202d4762806509923b7c14d88150252072c76e8ed101a2163414c82930ae23b9476785e126424b4c116429b816a3b143aa82271db202d476284c91dbe0154392872105363b940da91ff0f56081476682271db2007c19b8da68537081476682271db202d476280550e4a178414d91ff0db2486c674820b1da20714765929f1b4d0a6e0078ee1002e3b1c01980751db6118414d433b9db60a6e2988418840b081414d8ecf00e61c9414a8ed1025202d4762805505423b540ce86f90f1e3b241af819d067508b600b8ec7044e3b6428d853110923b6a102c20507463b941168da68747005c7638109020e00c46b791d2845b005c7638109044e3b6405a8033003e009401580311ade084cb7e85eb1dc60e8c5a88ed0840b003c77080250056019476e845b0f71072e012802b00ca035440a80d308b63b72007c00f1d9a072c15080b51d8a067c1138ed90996005c763872501e2081490b80731d9e0c5ca7e4205806220b42ec821283973b541138ed901e202d476288650e221ec4385800f1d9a067c26580550e4a072c90b8f6927d5072e00b8ec7021235bc0948ed1052a5dbc2ec882c801f072c76882271db2081477285e1045a02d4762819f09961c94078882d001e485a116c2271db202d476280f105263b3c3868864840b072c76880b51d8a067c1138ed909961c940788299045a485c0dac0171d8e00cc018807300ea3b3c0da8eda839702d4762819f044e3b6426580550e4a03c400f81291b4e3b241028ee5039647a437d813b0f620ece76f8337939201a20e5c03100e63b3c0e59780840b04a405a8ec5033e089c76c84cb0e4a1784674814a8397005c76382271db202d476280f106020c5c76a88650f160cda0dac4630476056c20c414ba67a2b4c1d940178296005c772802b00ca0a641168dbf002e3b9405a8ec5032e01c41138ed900aa1c94220846308d2117437d8edb1dc23b743d8837d099638041d5414b9da2052c1138ed9036a3b540e5865d1b4d072e76881b51daa04a400b8ee5016a3b140cb8071044e3b6439280f126e6485a0dac14b025200c40da87f10f1a452476741b5844e3b64012802b00ca15720a5c129002e3b943ab8ecd016a3b140cb82271db21c94078803301a20a9414f8ed51d9e0c0c10281b50fe1005e0a58ed10252005a0a5c1cb01a2089c76c87571d9a178405a8ec5032e03c40328293052e3b3c76a81c924ae0c0c84084c9108e005c7708edf0e7a205438e8edd1b56052a00bc2271db2114c05a8ec5032e1c9403880550df61ec437c91d50eae3b342f086d9041633a400b81c51da20eb476583c5229a369a0e5c2271db2114c3ab8ecd0bc202d40a08ec5032e01c402a872501e2009401580651ae20b4c0858495105a1be437d92170db247543d884cb099a33a41058ee11da2005c0e281cb25320eb43a38edd079e0882416c2271db202d476280f1004a00ac03280d5102a034c76e845b08ae3b844218eda8eaf00c43ab882d025223bc768482d941a20b414d82a1052a3b3c76a87f11da120b63ab882c9547116c2c68570941b089c76c8025005601942208453088a3b9476e82a30f7344fc06947579b5a1d5c77187b9102a04a476e8ed1141a369a3dcc7571dc617bc1138ed91dca114c05a8ec5032e01c439280f1242e132476f87b91da216246d349d99cae3b6a3dcced50eae3b8c2f78ee5044e3b6422987f11d9e1ee43c6c0b51d8a01c402a878c8fe302d4762807100aa0c0c3c6c78d1d911d5e76a8141044e3b6405a802500560194302875705461fc42aec441088a15723f8c0b5044e05043028757054608b4762819700e2015439286f90f1e474419e8ecf0f730c04a7e475793b217ec342810a8e4742fc07581af1dba111c7704227816a3b1402a87250066089c220846508be11647708edb1dba067c03a88150df61f2439183bf078a261c76b4723844e119477080b51d8a11040cf84591dba2054392845f1db601d402a86f90fe6119c77285d90cbd187625184c0844f00cc1dd8da70e461c443e483c507be0f847648edd1dae3b7c2bf8df90c3a3b4411388391cb91c8e05a8ec50e461d560c88ec88e4702d476280f12432369c1f08aa31d91089e05a8ec500aa1c940198723052a0a5c1498ecd1daa3b3c0ce8073044e47fc40a8edd07760f7c6d3470d8e1a4c82391c02b00ca36fa113d21b256a4c82102c7230f1e1d5c38f921b0392089c10282ab255902d605a8721803e02f49d240b5816a1b3e6178ed4836b052c225851b08323b6a081c065043236fc76840b582023b1c08180b524ce0ccc01891eb290502d60da822d02023b1c0cc8dc91d9a015c038810502061c946b780b50d9e11142218ed91db64c0499546cf836a0404763819900e21c946e48ecd00ae08b405a802b004a0194220855da28a034a116c0250056019406a881501a6117476e41b582023b1c0cc8333020603c4012802b00620194772822d01aa20540698edd08b2116c22b8ed91dc23b6c29081b50f7221248f58ece836b205476e845b1dc2)) (q (ReplayFast.packedGroup 6 0x3b540c9829f1d9e01cc41c8ed1014a3b8c1518ecd0432015c13e812901663b7442687630ffe110c76d8381127902b60528ee3000a016c00780ad0bb217742ed8ecd1db24f6c76780b31dba205422481b51d96012c0e793d3006e02f41bb8381031a3b5c76d83c5132106d60528ee3015a176c76c85dd1d9a17640da80bd03b6084a0dac0a51dc602b42ec85db1db202cc76e8449102a177476693db1d9e0a2c0028ec900ca06341e283e11dae3b7c2bf847908061f1c22f86dd24fe3b4410d9188831b019c9d3899c816703ac95e40ad81663b740568ed908a602947718ed707960de41d687af23aa0634766828f01d6029477182092642086410b8ecf1da23b2c14993a8831b06d44eb80ad1db2114c0528ee301663b7476b83cb06f20eb43d880eb00b23b249ed8ecf0516452c37d81291da20a549ec8213031a537415f41b5815a02947718659000a016c0078601036a012c0e780370b5617ea0dac659014a02b43008ed908a63b8c76b83cb06f20eb43d580591d923b2cb26818d1e3e3b44094821b11be452c0d7c28523fd06360528ee301663b743f78ecb015a3b642298ed707960de41d687a9241603ac00280651d9e2cf40e3927f052a115c76d82bf047a1daa059c0ad1db202947718b511da2219c0568ed9014a3b8c5a88ed1079e20547648ed703963abc3d58ee10f86395c4c38eda815b0294771818d08b2117c76e8edb015a3b4405983b7229a3b5c21c93b92c9a1fbc1ea8c6e816706340528ee308b23b740568ed1035e3b242328ee10af634cc2c883e101664e9c76641af973a117c76d84591dba029477183b7229a1fbc21c93b92c9a2d9a056c18d08be3b6c03a8ec908ca3b840ca84591dba15ec40a8441050a02b446d93b90dbd02b615480bf01a20294771821904363b3476580ad076e1bda0c6c0a51dc6001402d800f035e0634768821904363b34765804b039e00dc1c29392831b06bc0528ee3000a0634764805b00ca03a49418fe324fe3b3c14b8ecd00e6072476a80570166064c1ef8edd0416205490d8f5c835f0294771800500ca06d476681af1da203a493f41af836a3b3476481cd1dc236b476a819306be06bc76e84491dba237c46d91cc839b02947718005031a3b2499184550f6621320dac0a51dc600140c68ec9036a3b840ca82331daa096c7688129039a213212dc1b51dc23b240ca8455014a3b8c002818d00b6019407492831d9e370c6988745102a1e4476e86610c6e3d7c76d423388aa029477180051d9201944808ed1052e3f8a0dac0a51dc600140c68ec9036a02c40c9818f1daa08cc76341b5814a3b8c002818d1d9206d47688129039a213476a825b08923b740d7c3df035d073602b80a51dc6001402d800f0ece1d8c90d933b040e523c76d81c31d960e040258036836b02947718005031a016c03280e925063f8c76782971daa370c3a092670e7a1ed400780650e7e0cf47638301238e146c2988edb089e35e4203419d9d922134367414b850211141e785df1c561f0c3d5921b25b102960a58ee5014a3b641f186eb004601a2052c14b1dca0cdc7688ea5045a3b7440a8ec9014a3b140c88055088a06d476f83eb039a52448bc8ed71d960f1c14d91ff0f5606740e58aa11d990a6e03988cb1d9e085476685ef27b507361168edd1d9239bc76d80a51d8a003c03281cd09963b8414d80711d8e53842988b7485373b240528ec5045a3b7440a83371da23a940da8edf07d611140c8805523fe1eac14d8a07033a45e476682151d950a6e1168e011db9073676480a51d8a08b476e8815066e3b447528445032207347008922839b0cdc7688ea5014a3b141168edd088a3b240c88815002238041d741b5888a064409d83cd09920734008892282970cdc7688ea5045a3b7440a8ec9014a3b140c8805508920a6c76c814b1dbe04ec4d384c92105052e76c822d1dba06d47668ce90295073609d83cd03990a6e1f18adf07c60a6c1168edd102a11240528ec500aa0cdc7688ea51d9206441f1857b0dbe2e5c11693b91db90cee1f185f1274e0f0219bcec91fe60cec19b8ee4867708b476e8ec900ca20e41138ed91cde3b6a19bc8671dae08b476e8ec907c63b647578e6f13b23b8214dc1af1dc108b61f483a4844f118c14c8fe2840b3b24007857b24b63b820e6c19109920eba0e5c445078e4a720dac3eb1d9239bc76d84450b1201ac034819d1da202fc76b80230f560f1c3e184d12d59052e76c8b511dc6052c7668aff0bc23b2ca47921b0ece53941ae923f1da5052e5a88ee307d6052c3b387ab033b11140358069017a3b5c01083c706f2084c2ec83ac82973b24426932282633b2422284691dc238042bd8e2a816b3b6405f8ecd016a3b2c7488ee516a2369c77181cd00d502d61408059102a110405f8aff1dca118c2348edb1dc201d41be8e010f5a4b848ff85df0f563b8c1d584c51dbe4c346d340ad9da204a4233845f1dca3b6c10981cf03ae3b2c767821b241d02960078eba802f03b44aa400f8066089c76c80171d8e003c220845108960cec770400f9d9202940568ee5036a003c77081cb045a081476682271db202d476280550e4a03c400f819123d247fc6d3813b0f560eca056c01f015a3b448be8da6815b089c76c82051d9a17840078ee1014a072c11680b51d8a1c9467487550295029611682051d9a) (q (ReplayFast.packedGroup 6 0x3e408284be939357d416783532a71269e2a281432cd5267632a97a0930f1264a0a95f70a4925562d29076926b044c9f249238caa4d8246ac68f11a924561ac86c89203188c4e748ef822e153c0b948c18b82509c46048e788ba124206cc21501b1094e04085512256094a46fc5ad0475236e46d84e51431236e46d84e909ea31d246dca3d09b628fa465d663148231dc52d84e719a9230616482dc90cb152caf14855ab424e6a426c2f505ee0a84bb74303a0fe0c0c845484983da20ba23ac44508e9211e01f839b283a0212417c82f0d7620243bc97b90b81210e2a396989073052c2fe482d89c2527240ac4d7036920460c5818306525c8a3fbcf8f20223c6c7e5907320f2108409547f1a4e631ec1c98ca08fdf04ec6e047dd832206f23e3c13d25711ee620185af232251f233ec59b0d2e19f22e3c2c90b8d1ece2b487ad8cc61b1a0b1c15d02c6069c29a40a5889e02923c8ce9508423a4a3c7c07f0482410a01ec03d007e38ba3c6d2ff0775095648a81170222297a0e4c54f2a0502c612a81c8815314043ec87dd0f4e1cd41d580b1015206f23c5c4510af213141d597b50a010abe06e835f06060aba3b6c4570821156e22685790ab51d8e09e92c323b24ae23abc187009a06123aac051009e06223a3c82b0ce216fa3a0c3992cfd1c962e785a72ab91c8e07d815e8e4301348db470f83da1854a14470d8b0a1fdc29145678ace5bfa37dc035047113460f684d105bd1be67088e15042a384a378c317028d1b7e02580688dbb4d9c2e946d98712105a367c64527e9198676188c11ca9197632e86611c2238e42bd8e348cc3239c10b8e510af6393232eceb71c4a15ec76046218b4a18942e945c383624fe22aec32f03091346a1385c2899b439c85b8303200d12c64d982fa88ab56f4a53831a8883153c5704407860e348a201c0330046047a1d9c11502222c0a1d1c855074613d427d8cd48763115c2188414816b02d479c8f1b047e3cc21d7c11116650db6360836c874721541d18d0c874b120c21f43a390aa13bc66f4337996e192c69342f1834e5a1215ac1a7238d0ac616793ae85373a0c6f681391ba5096e34482f48467537c17a42278caa1232105c0ed229d0826a658e16840f4a9416c42058ca617520edc4db036b125c1cc854d096106be32a9618833b039c04c418d865246fa0a5c68705e50516a6f95bc82630484a3a412981ba06ba081c32d06e102d605a90ad0486416a05ac2450482412a059c1a5030502b606f92f4814b0dec0a24065878a4572008c58d229d003e6d381290bb2004400781b51da1003e00881290bb202cc76c80ad1dca0294771800500b6003c03280b51dba11740698ed705460a7c1e58ecd1d9e4c2410c8edf2512451a05ac011025217640598ed9015a3b940528ee3000a016c0328445079e02d415180d308c604c476d87c306fa37a2008c1290bb202cc76c80ad1dca0294771800500b6003c6b780e901d63b4476e8445079e040c766801104363b2c769804b039e0b8c01b916706ee0e1c76b83ad1db61eac784401182063b340528ee301d23b440758edd01663b641e784451d92004476282051c561f1c36e884d05e100460528ee301d23b440758edd01663b641e78445025217640088e2b0f861eac0e58ed6802304a40568ee501d63b740748ed101aa17640598ed9014a3b8c7648d710af63b8400882830d8a3b52008c191079e111402c814b0f4e1ffc00883ac829706441e784450ec61efc40882b5056211d431081b90c9e539c8b883b0820702cc76c80a51dc603ac76e83cf088a03a476880d5017e02f409485d9000a3b240818281033a052a094c0b31db2029477180051d9204a476685df031a02f405f80d501d203ac0818ed11dba052c1408445079e0676102923925c106360598ed9014a3b8c0948ecd0bbe02b477280051d92016c03280b5033a3b4205acecd016602b477280a51dc6001402d806504320634069845d016a3b720c6c0a51dc608640598ed90bbe02b47728ec9053e0a947678ed5031a370a0dac0b31db202b477280a51dc60014764805b00ca067600b8299044e3b740698edb102a11141e7846906fa3b841d6857b0f561f0c7324129815a3b9476482a327b65bd49e9914b1d9e0084765915500e602cc76c8059014a3b8c06a80e901d63b4476e827f047e086c222920c8167029477180ad1dca20e476880b301d63b740ce8ecb04363b2409487c70dba213476a81b508ce310c1e0419d836a029477180ad1dca20e476880b3017a119c76493d31d9a086409487c70dba21340ce8ed51d8a42fc1e04129836a029477180ad1dca20e476880b301d63b7409481db127906d60528ee3015a3b9441c8ed1016603ac76e8129000a016c00785d90bf23b341408219036a1d9c3b6921b0f92081c0e181c51d96012c01b81db87023b5c76d81cd87aa261a0dac1b51d9e02b477288391da2029477185f91d9a086414085d9016603ac76e81291d9221340ce82b11daa3b1411e8c43039224d476541c98096494a0dac0ad1dca20e476880a51dc617e476682190502176405981291d92370c90d8767109a067476a8ec503221c8c69840b3815a3b9441c8ed108ce029477180051d92016c03280d304fa0a8c14f82a51d9a3b3c76a8219039202cc2ec8207031b486c3b3884c81673b240568ee5054a) (ReplayFast.packedGroup 6 0x5dccbb89713042a25924afc05f0caa00a406380b9004a006c04d827128e2546247dc0290656006c013932712bd232644888fb0222006c014802502ce047c05c805b1192026c32a8d4b22d12326014802502ce031c02f805d11920574167833f05f5232600d802502ce047c007805b11914b4e34794cea58b528c014523f8d6248ba47dc167004a006c01381f7023e23ec4b6885b8be6216a47dc1e711f525b602d8dcc91db4d34725429b8a1a1aaa014c29b005248fc476896d11ba016c71b92c5296639ca768cde7042a3792476c02705ae006c0fe802911da0a6a4b6c2d70052224414d805d00b6009c974896d1da24b4a974d4b31122237402f805d00b64ab637c977302765dc410a8de692db4cc4476c62905fd01864768e2480530a6c014896d00b6018417f92ad07e50e561948394875711141d552e18a36104296cc6532f414b4e02e805b1bc604e46e552c580be016c10a8e4ea57b1ac4ba952b5865e025c32a827aa55f0cbc329951485370a6c44849878c9648ba4a7c541130d0a6e02e805b004a006c95a82d7129e4af402e805b05360434a65805f004a4abc16d82c724c54abe02f805d0ee21e4c95752bd8a0e010295ac12328e94abe9ac82f8a55b1434020426f9cd609bc739529da63204040d19470a5130a747045281a7b651ea462c651118949eeabf82db0cea19ec9c452738c52142c35344b98d7212e2935d461271e18e2786c18b0d8210fa0b6cf0d02da05ac7be4f0d801e05a478652679bfa1da68e792028c271da43098c8d0c322e623b4cc970ed22e8a11fc23f1e2949762fb86dea4af10ac01f83c706f2072cbd4839c9def01bc03a8ef6a4a714b42309708a48b0ac422a91c68cbf1124142865ea47b0c9c18d519f87fe467a91cc2ab17e148ae221842108e648f4043522180e601bc03a8f28a40b48145815219a23613028a7c4c9229d47f602c845323f9485e257878a873f12bc021839ea21b037c8865171894e129401b45f78096455405e93d3039e17dc2f785f5272517de8b8833b0bed45c60259155017a4f4c0e7917103f917de0259155017a4f4c0e785f72725483e32a83a4a40b3fa42a88ca095eb2b9c57a8ae91fd24d728f8c4db09da2dfa8f4cb2f0c8e2bca8eccc5d2da2319223cc44908f1322e97b80d11915475698d85d4a3a71b0432183532be65aa436451d1809e07f265dc5491975473627e84e514dd46de2748932a367447469c8d1f09ae33ea8cacc4715ca06dc64451898a9e045ca524eaf9d5e2bcc2a58cc0a2e318948ef516388c6104a0e6c0e10399453e2af932f2621452e03d935aa29301c49355147a3b6003a458c1a5062a22c28a2c0bb019e124289fd4210d3944ae92d82fa978f43e47a090b721da419c95b8bc69f9f015402b8fcea17f016c024979aa15b07bca1150838766045c4ff4e5f9cbe003a840d645042541ce15e90d0991703b42484a47ac52322c2718a469e4f01cc0378f26a0b70d0c0815057a45608827f9d4ff0a964de2641d62914e2320c27c8d0c9fc31a1c2fe4f8f812e1954aae4f83865e2cca7b4c5650d953d761ac974a9e731e343014f318946047a78fc4bd0d0a41da78dc7710b093c2635384d514c93b9636094549dc7069c0b04ee183660444912968d09f204fa76fc11514c93b767c192249db7538c8f89204919b0d9492887930cde233276cc5532e693b5e31294d09dab33dc3238ca08b0b1fe43c981b90b0a46ba769c5a504091616b3085849da304f46e3c13b1b8d3b3e03b82709d9b084c9ed829504e13b2e015811e9d9307b4a0f4ec7987a191c6074ec5880e50ca732c143022e3992761c1432d46489212dc25b05424f12375c3dd0dd5000e0b680029d7715140b9872b0e4e464c8ce94ec94cb52dc42c48ef8a9e045cae988ee9403280408897a69403299408b8a00981330242a58ac0875f0ebc5474eaf8a9215445934ea58d0e2132440c2c903da2202748d309087d39be34386029ccb46544774e5d822e04445124e5b9836045c5664c6198ba19146304e57951219145464c59847609c2146c28d051241fa540c2ff109928de51b8c59164a06c45404e55950628e40db89fe9ca334e4a7c8b328c7b18f429a4e39965633c4ac78d409c2705049bd4e098d061a243fa4e018d0e17f417686c89bf31a5464048c78a82231a127c649049d37a62a18fe09b931124b564c77806231da6e1c32d2a2d36fe328843e9b5b141ca1e4a7b819a29ea0bbc54f02ed000e0cc800291cf03b4473455f888a157a6d5c573080d369e07692e89af301dc940497788ae25da498c13912612446262891090e705a4439489780be225a6b8c3e7114d35be03794aa82cb068c0b24d31a9f618ca674c3552e85337e02d93d699ab0b4cb7c48818c8a220263bc01f22c531d6324969298df1934a5f4c438c9a549253dc34b286d299e5338a7a923f04e448f4c2f91b65b6a520d4f514812e5e192945096eb15bcad14b6785a2573a5a8c54f2b210bc629882f0967b01448d94affa72e048256fc317017602f4b8b905701f628c24dbc3cb136d278e72d89e31c112b5e284858e95a7047408d8da8954319442418436946f28dc0d981b915ad28deaad8a36952b13eca8991bc94bf586452dc655290d28fe34496150a5e4c5250cc5b10c592836285939683c3083c0f04a078a1212fa4ecc509026a)))) (q (q (ReplayFast.packedGroup 6 0xaf40759771055640324b9c9db1889242e28485928ff714fc3fd422b8c2608ac448890b03b6130c0868c011266325a4b0c1b92abd242e11585168fa30cbc3e848c3a54609ca266d4df030908ae30981db26e60434461822b26ca15ac08d86c9099a0a8cb6b44cd83b64d949b9810d118608ac31985650ad6046c8e381350ad2311417f82f921ce44c448584cd17e5242e814835f057a4352461c005121625cc4b082c90d2a50ca115c613191a4d942b585690aca0d6462290ad01a61b140ed9373023604740868633045612ec855859725ea039cb8482371186078ca4d82e7178d230e85693712f26325a115c56b0ad20d6406980d50aca311436291c703b604d434897252006230c17682e11fc24bbc81490991fb6440496a837703220a3c11591fd21e1230e0ed86910d16166446184d50979230e46181ef174e2ef44438bb8a6e74d942b581db05fe18cc30984c1102252247434f398d0a1a2479c537192962ef29b3c2ff1d0d4d96319861305fe164c2ca93091d0d300e22e8594918753644608c02860b165494780d283b7076c461830526b70bf4b1149ed822e27b2182c30518f548661a1969d2c291b8ea5086e31059448e2c985970ad6448a6fbc695245d25366fb96611299027e072809e8037006c90c514b8036452a59ec01b16792b4e00d8ad28dbb006c36e4da9803636a28f6c01b23d9005e00d80169ef7006c7bd535980365f4a9a6c01b2df94cf600d9366a66f006cadb533180365dea991c01b2e554c6e00d9562a62b006ca7b530f80365d52986c01b2e754c0600d9706a5eb006cb6052ef80365bda622c01b18894b9600d954685ab006c16a52e3803658c2941c01b25054b1600d93b2a533006c9dd527f80364cda935c01b25c5466e00d92e4a247006c94c40d38036034a88dc01b224500de00d8036a157006c88d4f098c9a42aa461cc7b188e230c182868d03b63234572854f022e3c244918bbb190207bc5229171aa02504a784c8c3191a1fc45728117148a04840d88f7691870c1434681db10b6230c52f8c67191a0d347848c70a26f21245ae48c383b60c14646868d14be31c464985231186321a76fc3991475323e11995f4860b32041828c8d1dbe36e46474edf8a8e3222647c30519de325c34a8c8e869b192c638430583b632341a68c811b723b7c4648304a15b19345dd50ab83de462276fcc970d2a136c647c85b268d0d3600d81db06520d3452f868321565b14b6196c115c714542cb434d83b60d34461c5652d9a230ca66434d9902480424b834d191a1fc4617885b27c10d362a0854d18d50b762b291972dd214e20edcc7b05ba3b7c0ed834d180232242a38c8e869b506c1a641dba26e076c5718c8d19122b9442d81171902125c26b8db926e12b8e2a7854715c5076e89b8edf1802076c3468e0b191a32245dd864d0a8e216c856513783b60b742b286cb06663b7c3468c01188e2914640913715ca382c5dd93a116b944de2a7940a9e374c3c29c4edf98023b7c63d4f09991220ac3e7881519013b7e638854d191f3204a058a448927597c2ca41db992e323416e8c7b03b6323c2b2856d0ade3224a9e8c810a8e1a541a48613003625c442d93530c9a2eec19597b083b731ec0ed8c8d05ba323c2a985651902125c34a86131912151ca9e885b0d3a4d4c249864d232a2eec197809726c9323e6fc861318f60b7464681db191e32242a3953d10b64d4c6dcc6451925323e00d897111361b2c152835b2d825cda639c85b2459259632c97c083b731ec646885b18e2325c4b2854d10561f3c0ed8c80948f006c3d9977a869b006c2b297510d960d34b608594888308ecbc0829d0d910c162a0844085bb31ec6398a47060a32346438c0119062eec2a08a45059204540f782dd0eee1f4ca098c8099071a348934c7398f6291c63986051802321c7848115148931ce5238305180231cc6438541191a2eec32681ef10b620ba639cc870d1a382c6238ae5148a06c47324a4798f6325c6008c87148a13d476f47d18caa025c13c4305860a31c234dc01b06de0d34baa8374860b321c6468305192631ec291c3ff0a860e6424c869b0c0a1a9c26a92ef0fa21f2c40f919d0c7259d4291469b87320ffc188967524d50c166388c7b2402216c6008c8d190e324c64b859d07fe12641cc854d27c2458442f94eb0d360c124b6c32b06e925963258c8c92bf013426048fb98fa31cc64748dd8a122002464c5652af9230e2529163113715943634891948e320a42dc6af192520062b285928f2304542778f1b05b50b5e00d94c926ee08c48b840c98d6244da063c11f024203fc25e40b9862e058202fc0ed24fd0176869813480531e446dc401b803600a417e92c480b719a433993e48083125c9b8401b80362372013c32d06e9006e00d82d6804b08546a9401b8082224401488c900ba032405c82bf00364ba4461401b804a043442d810d00be016c013801b03ee032405c82bf10ee1814014832d0206061437c896506660cfc0a0813d0a0e20048cd8308804b032405c82bf00524ba4013801b03ee009444d811f03ce25b202ec02900be017406391690d060d2417d48bb826e352a063c0290656232406380250036190c32988fb04b209aca3788bb18da061c0919723285522ee461948d117523ee01488fb12be4ba61a4810292cb017c02d86f900ba) (q (ReplayFast.packedGroup 6 0xdc2761c5451d85465616783532afa0bec2b594df026a0c8c0189498a26f13a426d8a5ca1eb153c8e050e98a9e150458b50e78a0e2bfc9c24839852e0a6441c4c738d3234ec0028c731eba344c34a86990c2642b42b18a890a0e349c9138cf0a15b165c2c9900f8ad6446a2b1c5652e6e1b2c1ad911a881f158c29a97d10b2a103cac24c7398e634ba7f0c2cf065257d41a98f3da9be0bea79dc20f0bfd3b26234935898e72e646398d130d2a1384764882d187220d4164942f0ee20434b038be718721acc9ce8cc72402539a764c3292bea05040ab93431a4d39e62a395aa9c23199433180d298e734bc595854b18e63844927917f02822a2427d8111036605cc3958715027d384663982cf1c220cfc119917e9c232cac5cc8c5d036e2a2427d81111ee62334420821b201d36e6aca949498e734bc5958c390592344c34a8c72986f1abc61b4c9581f20b02639d73f15112b6e700868a929b253456d8ae0926b13d449a4c71826e585a4c4c645131131ae1978097030d0c36112830c98d34f5411c4bb9859e06ac0d3916505f52786a9b82fa91830d0c192945f286a463ca3746cd8d2244ea186c3ff0936050c186852883b712544f041a18d9a2ee40d08c8d15ca29140ed811105fa0d244e7962306de1814600832b177607bc460859d19252ee636681a117722b942a585451912321c5f9c56528bd2f1e086960a977332340ed81a1192e2ee457241db8d9a42b419581da977329141258b5b89d232024b9d6890d91076e0ed89658c8646fa366cbb90d9a06840ed885b12ca1a9c3028973191a32245728b5b0a9644da4b9c6cd12ca1a9c5dc81db0c5e0b3c1a9957d0d9215ac2f789d905f525960d08973191a2b9464b8c89148a13ec6dc896492e7076c5dc86cd100225cc6468b5b192e29146408c87022213a42a2937e9773311c0d0885b177230046468c89148a2b942a582c902222ef66dc91aa97731b340d08801180229145728c870b2606c408881430aa63aea4b7c143224925362a2855118d51b3662381db12de32343668b5b0a12068426a885b12e646544a68c8896b7190c8568b45864e46fa366c6cd0a2d2596644854b192e184c63946cd92e632344b784d503b61a4442d8c9719020c1c5229121036220d441f881b0f320d8c1998b45268e1514643856526c61b344b28c92968b190c9b090ac95b7150c56d497383422b924b7c4d50342076c4b78509191a311c5728c01191229145ae854b1d9216124b7c4d50c2632346008c970d4620d43b8893b16b911c63489683086d0e562f785e72f31082e82d83431b760e54bb3814f261d068610581db0d22297c0d0832d03b61a4436186570416068419681db0d221b0c82d82592be50e56135905a841706841ca820b0d5510bebb88e1084170e540d081db085e320c19686910a1225bc08e84bb25662eec238976702822d1417884390416040c1ba83330d4a0b9c47a8972968b517c0d0497396b62d140f7882688e306841ca832d085e320c046847106ea4c4c1b7447183b606841ca9489085e02344b78c830d22047425d92b3065a2ef417386a506d211c2485c2c918e91a6e0a3890a88e321dc5ae442f872a068435581db034225bc196940702361a4436184bb08e25d9c4b9837506de5c5c217856d0d36195a217c42f0572195a4b9c1a105fa0e52238c1db12de04740d0832d0d2211c436143fb92e60fec210841d1e750fee874842b1e7900a601483fb083a10ac6de49739e7e43d421290ea92df068419681db0982127c251896f030911c69d192e8885f1a4436393312c6e198c4859191234d0e560d081db072a11c408d8bb9085e127c4b9490b92161b2a217c1db03420e54238811b085e58d25dcc1db03420e541968691224e02345dc8bbd8d924b9c1b84bb9869206823f2c29906e110be19686910d861f94bb3896b0aca5cdc217936292d75c5c8e3893f8ad61b2a3f2d425011a10d42ca85690ad65ce40694471865a1a443619633065a31b40c284350982051c2ca439583b6068423881db0fca127c1ca47e583b61f9408d81a1127e25ac4b9d76712df5c5c0a386ca92d7076c0d0832d0d221b0c13592e8927f076c1cac3952c69242e9b197168fcb0e54b1981da872b06840ed839508e11b3e8e3976688e30cb4348967a872b076c0d0832d0d220e54361446d8ad215ac1a58c44872b50941a4945f233215a42b5930e83430684623422b86520b3c1a996c52d765a7a0d0c1a11912076c348822b14be32344858a44834308ac0ed81a1031a1a4446e8509191a3204643859314be154c6388c930b3a37a43f2881f23a50d36b1380d3251e165a0d0c22b2c32311c11e822b0652076c42d8c8d192e29144b98c8909f606e40d0841b06a657d4af983950282088c6438db9192614fca468c950d9e57c49388e79287e1134148893e834325ac4b7885b069a31c4a4685492be249c473c943f050611c423681a1241925ce194869110b61b0c4b9830714b632043218c8718e213a42a19346974f04349ce4125859e0d4cafa94df0249276e2748c6892e7127cb66422b988e08ac64681db0d2230045228c890372242c7058bbb03de488c3b887930e922d72485c85b069a31c4640854909c620842c2422b988e08ac0ed850911ba323448585690ad627644b88a4528ca3d745ae89730b2e034c0f68bbb03f2) (ReplayFast.packedGroup 6 0x590c26a85969a67194c34786c304da483a307cb7f11c62b6c1b081e303b61a3c9ab860f218e20025bfcadb07e60d241b081db0d1e1a6430285a516462dfa5f5ce5b05bd2dfe00291c903ee4bbc0e782ff2f2d238e73c860503b6238c88e8adb06c2078c0ed80050c0a4ce499e8b7f1a662faa5bfc36115b607dc0e7800503b64ce499e91c903c61814b0095fd2bce2dfa56dc3f306b60d641b081e303b60014302802303ea012c56d860d0c1e4a6c26a96431a66446c1f892d70b292b6e0ed860506c20fcc0f1868f0b4a173cb2b864316fe2b6c26a90b495b7008c00f86051002164c36284a915b542d61f9835906b600141b081e306920d4c0ed81f50c0a1694b2b85cf0c862dfc3d980d30042462c15e804b009e1a6417f90b5223603ba85ac6990a2a47d485a4beba766173a1f9c36103b61a3c34c860507e62fac90286cb0aca1b249ab865329ba5c64b7a94e905e54d5e99c91c903ee12a40ea520587e639e285dd12b28bd2fae30681e303b6181401181f500964a6c3078beb0d964b5c2c683f097d7135469996428c1f2fac3078c9087e70d840ed80050c0a16941f990baa15b4c3c5c1c32b06e10fce5c186c90d96159449f8f5d03b616941b081e30d321814010801f03ea012c11a85cf2cae491432186c10eaa42f485696d71362590c26a83f3185d42b61b081db03ea18142d285cf0d822e0c49f86cb0aca007c7ae8021046a49143aa9657217a1a3c01184a90d16190c00281e327760b8cb0090ad218f1354b2150bd9fd248125c1c1db0b4a0d8434c80050c0a44742898b832177317c2e74f2d820a0bd262fc6530d964ce48e481f725de083c8954b8383b616942ec86990c0a007c011804f03ea012c2e796570d821b24ba58663269e57cc5c183f707e64f3c2478371136202ecb6b4b8383b616c424583bb23ea42ec79690c724ae42f25bfd11d27d6590a5b7c04f00a2062a1b0d42706921a640ed93b10c1a1814bc6833318be0d8417f835b000a0d6488d868f0ba6175c5b786850d0e16a40a586c10ca61354540963d057a537cbbe8b79141e061408a93d72a652dbe30285d307da169c96b859286c3350c5b78b7f2c864d5c3cc836104362de45cf86af2b5e4d745c15427a76218140ed869924b150864b9941d019a017292cc5d30bae1a1c36089730d920a64151925905e550764b9941d0d912fee35986af17f5507615182fa98bf2d5c3078c5e9a87332c30782289997350c3238cca8dbb046c08e86dca1431694302964d0b9e42848ec4d01995615242a18d0928b23402a0ac6050ca22314bc6811b19d54fd6546864914414fae9f5965119d94fae2a39652a7cb153465b51f5a3ea18646498c01044a2eea8fad1f516814f665bc84db170d4f5e7e1854d152d39e65b78e790dc54f46b2b814b1189213693b837082971a1c342868f109a03e409a80cd0352052a371cb95141e2de43718b86993b00cc01191c90ca632729e4c213052a09ca9ddc6c106dd34ce88c860f19ea151c6995373852a4c1a73cc60f151633d473c8d32a2332e542a38b78992344645a04beb9a8619245f5460d8c1a2d743078c908c1b18643068b9ca3e347c49b953b98bee174a9d9c6432c854ec6af581daa3b31a3c00291d886cf0d9c36153a98b4a18142e7539388d21652675c6052e521a3c00285cf0d0a4762456c8d9079e22b46ec4cbd8236130264ad4df192932760028605267a173a5bfcb7f193a151c2a4860f16bd2dfe67593930a9a183c65e4b6f96fe2dbc2708cea96ff13b426d8d090c1e2dfa0a5c5a90426052a675cceb0c1e2dca5b7ccd90c1e2dba60acc1109c2305257dd57715f529fe56a81b1036e29fa9d3d5f31366465289bd1912dd924fe1ad893e99af44dcbd28cd6993b151c2a48c9c94fb29f42768a5c8183150c2ce80c0986f1acc61b53a59be611846eb47b98f725db26ebc49f1bad4e4e2a3854d16c94e3e2a18af8a7130b3c19f961909614dfe34c8516896345fca37953709614a4e17982f5042204cc949537b8d22127c34553798286217a9bbc3b50d2242ac9a645f78bee0fc29b9cb6f09c22dca9b8c35901a50d3e1a7835101a54bce17982f7069e4bca9b2c0952ab908ce1678232a627128425e52e7859e51ec119c23322c94ace13991d104ed4a8ebeb92bd15f1476659e84c0a243153cb2750e7876e1802639d4df27a1185622c878c849706b406941db8d3234ec63991d90c2a1a64002861303b6092c5bc8507215b3d74a2f856b096b446c2cb424b98e618545c38a0f09d212d20edcc730d32184c8ec8615170e283c89088350ee220cc27483070d3212d417f8b790a0e076c5a690ad154e439c1258545171d42b61678507000a0ca4951821121594a8e002979905ee2b4c26645b39eba42b20edd42f03b616ca25ac497022a1a54a4e88350f9a12d42dd95648b67488c2d99760a3b31a648ec8d3aa51f517c2349434a3b331cc30a91d923fa2e545c38a0f0a961a54125c111049616e4ab251d998e618545ca8aa7170e283c8ec86e316f2185427086950d4220d440d88330d9a2e7c2ce91d32ebe2d328eccc730c2a2e5450784e10d2a1a6400291d9224206e441e87fd1c462e3c9478b790d22127c9c0810d15a61a2c1639430a51f31cc30a8b950dc6283a906d36925dd47f6b1096bd1a15470624d8ec284a7193c12951a7a61e))) (q (ReplayFast.packedGroup 6 0x549c71054a199ca1514581549da3ea5b4aa48c11d270129f66d98a7ca91f32942a28ae8a5474a8c134469b89461a6a58ac5490a86154458a52a39b661944a23955d009e006cbe78099017e039c20c918699334a8c64c8ae694372ac42a88bbe942b286c2a18a14a1d313f42728a6a9e373c6c2a8854315693c6e55785451781301e60385510a862b12603cc070a8a2b02670c6951b5615142a18ae882bb24fc464856511363c6c231841305ba00cc0ae4a9d953a150454c4afda1d233842a28afc95db15142a18aeca6834eb46d4934c8f6f4d04b4b837b089e1eda9a9c69509c24d4aa42c4831385520e9958436a8e351c4bac5481957a045c5e6547d8d3e20d441b88050e8d4fce03d807727e512de33b84b6a8f709a4be7947183ea006aa2cc5990ba9515603d807704f15146a448e42a887008c20c543f8b3a4d74a6a52a38c8e4a8a859c6b921651d4e9c1863926820a2c3a95437af020c4c36454318a922c52709d7351c2653faa14c8ad0d15509e99583eea8471abc2ce96030db550863579578a7df19449f2d4bd2f1928ee52584e514754f5e322864714a14f3e0f1810d04d12ec60d98bb0a79306c495d53c585562f5a9ddcc772d9d4ece13c955304f54ec6a44946703154ea60108068a74b047408d933ca71f09a483b811d023636cc99e53658a9648b25d7c647175d420e84183b314c5229e4538e86a6bb078c2cf5357892e54b298ac14129fd42d6855823129352bae85a8aeaa5772b640dc8b26a5130efc1c184bc82b300ac0ac4839852a20e25dcc35117710b5ea2182d688f3038423c47fb89c21fea57dc0df15f502e60d280b898ef00cc63b518f8b4e595a77bc0711ded0c4e1899288a1e30c5c8c740d9850203624d3c6b3134d33a635793ee9323110c4c847418c961d02386c53f0e1930460668ce8935b066c4d647258ca21c923c7c2a90f1d156e0ca855a815b065405641bf81ba06fa57dc4452575006603a80188c7f1acca1145bfac5a4c522cfc7d10c7e5c821c6c38d0b3e16fa513d0ed21e20f1c87e4a2595f613b4ac545d18ca2174227aca2509b613d45134a25944a13a4608531f89fa1394536529ba2ba10da8cbc02326c9016e0ed922d00b6338a093cdd70826033c09393a4926b24d491648ad8d1222b48cb4601af021802524c3970726292229ec53d2459334e81a835f221d2bde57b854519a54a6626a8597236532d61ab8355253124d60ed86b30cd219cc3578acb183224d45154b1b996a2c6c2a18af0996b15142a88cb4964b57945928551197d49661a18972a40b31b407d9766894b055c4a49667006203f4ae4432194c60c84537440d8b4a59bc20a93b908c618021dac5ab076a129420651f58a824f928ecc9dd27062742162c2650589462e30688208eab53c467b46198eaa154430c50c78cca17f285ec4ed1a6a191c66050b39fd242cc2a88c998a8a326285ac53f15d92c0685a8b010a9a2bc285ac54f0aa2327a859c6b71fd24e3c57a50b1a63e0dc2857c551165542865ca8e7989c22e1a677d5df1a6933aeb5f8d2e997b32f4581854b19d932f62a3854f164d0d861b08ca10aa22c0a65dc051098532ce08f801a98bf06ac0d486ca82b30c9c019801f262a4b8c117815901a52d96aa5857095a31acc3578b4a94fb1a1465e933c942f285c53e496f893225ba567cad10a9e15345674a9799762d942a58a9696b7014401b4b25abca2c9258bcb690aa22a9242fc14110bd27de34c8cee93eb2d6c52249a58caa46fa458c8b115e6150c58e48b18aa2151465b48ad8aca22c436544f789fa13dc5414755962e150c57746198a8a32ca306c6b30d5e30f22e5c1e716b91476090800e87e7324c3248bba86c3153c2a68af283b70d840ed8699000a181428e83f30ca651242eb85cf2e3207d4342933d0b960d2430645cb8d0a130407c941c87e7076c1b086990c320fcc2e5834906b20d6c9e9933923920bfc09a93c523b1172e30c868f267247243aa85cb28421a248ec47558c324ce467543f38d32076c1b0851d0c32078c34785a52bfa5124af386c126720fcc850834906b60d4c344849f05fe0174b919263041e497490f81f7098617cc027875509aa1ceca3a89f513ee14fcb2143f3a89257f430c80050c0a4ce462f90a100a2570c34485f307e51866302964d24b2174c1a486850c1b0bfc0a584c08a3b076c28e86532752183228ec1db1cf20d8430693a90d8218142d296572bce17640f1868f0d324ce48e490a12c021a2424f820f243e26cc20b81f7098657cc02784d50a2e47d43d9896b0f1a186417f8f23215e3fdc85990b12c8614744d2461983b639e41b0860d27524ce485086890d1e1a6430285a52392580490f84c30a2e1ecc3c6849f0d8226ccaf9896b041e07dc027818b2cae1b7ca2f858d216a253430c88aca16b076c1b0860d1cf218142d291c92c02487c26184d52cae579c0f19642915b22b45534e7983b657ac3064ba98d661abc5d44e5ba2b61b1a31ec6850aca18f444d4d438a9a150c5e548d5865e23525bfd38b2f1d2b6e49e88e3a5ae1b1a307d3db2791158e3498caa87e7169436586c90cc615c405d81ab091e0bec4d893b886c3183c0ed836111c62dfc306868f15b600141f983590ac64d5c69988d5065e42f2307cb7f07e60d6c002835911c6183488d836103c6076c3078d331a86) (q (ReplayFast.packedGroup 6 0x40c1a4834697071a147524a85a8be4a3ca9c8570868f027c5428621068e50d4a2f928f2a7225cc14f946f024e15c2542c347223a0d1cac6809f150a16943128ed7213e190c6049526950b0d1ca1a928f2b1a131c333829f06e251bc195955a868f027c54284d517060d141a38c670be650ac25191989707027c633942b0c421a141028d67013e2e0c633ccdb150b027c54285070be650ac2518c67068a0d1c8ccc11f003a12d2633c09f150a50ac34282050c42319c6b3d27d098e1b22633c09f150a2e0ea15868523321752542c09f150a50d494782990c42199a542ca850ca60cacabc827317065c342d485d4950b1a64af3834902ba0dc419290b32a4d146610a873e813f27d434786992b22027c1968349286a0a6428c92d92d120afc93b8a852c3231a4072836f1c6e127cb9b96348a331a3ca67851893d34a3c8bf814f266d146604f9591286a0a6434c89e911ce076c15f80e501d21a8c41a95e70d321464a1a8c6d2a9a57fc4f18d6718ce208271bc32d06d25d9c0c5811b2489027eaca85a5040a027a6edced5281a593c4ff409fab2a1694ac881db0d1e0d24a1a834b057e02ec04f964d0bde1a8c41a877100ba0bec34482c72a91027eac89595013e0d2c34c82bf01d2048428c90831bb53706b7691d4813f1a3caca85a51812057449f816106964a3cac8971f013e1a649f18fe30242145402e958f1b8238daacac6352b2127a628a89e88c6b0d24a1a82992d1114f6af38f590c6a14f2ac8c3490d3246648d0529d916248b20f0c2d103c131a64d98237226631a40688f3898130b3c19f946f22fe26cc94e82fa8dbb18c460486850dba1302093c1272701563e160971313d528ee19f970c85f35bac92d82f88d9f481436749db947613f44ed558b86920dba5c6c6af17192f0e5e185490a7e2f02a08cb950a922daa5d4d6191752579c5f0941117912f0e5ed92bd17855626197818304ae0dc2a98d6472bee2162a06c117281a54c434e5583822e3772abfceaf2459049e2018126aaf3194c3479468aaef2cbc61e97411519530e34c90b2a86320dc95e88350d5e5f5ca188820929b523c272894c95c32b842728b06990b20dc41a92bd2fae32142728d02a39b5994a61882093eb47344fa55658ad6034aab1c1a701a5230e9ed820d118527864f09494aabf4f6cb2d555babce549a604c6310ba52b1e5638c08981b30345d5555387520fc40d0409d830a062c027809caa975a545f05239a4722e8aaa3d2e5087d52f6a5e8b9eaa7b476c116843893ab01ec03b80b701862752a9cc0cd06b625caa93c1db1269549612d8212aa330d6c9b84e918d82476c74855178b1a5d4497a551386b604cc17d42a786b20a9aa81d1db253e09daa80c25902054f5672482151cd92ab65578ab3230a2ab291cd23918c9439e33190e6858b013c1624b1396265a825b8cb7117314a8e9ea844086970d2cba5438f871e1d4a5b8c64b16d52d8e9c092a296532d043278b6a962714fc2a48b62953b2a742a2854f16e12c165948b0509ae2c4aa7dca210c9e29529dfca7b277d1db6241876c9cc3398473854f9a5ea10eaa7bcd470c8a35028d4d1a92895289ea3f843c914f229c51354f58552560aa78c0210131328eba8866680cf02dc03348fb994623eaa76c2f529d7496c3654f618a124542783cf071ec2003a390c7210b2d53a635986af187d539689982010d91534628a8800a99b0584a5ac1a5034e1b2aa50c56f2dfd509ea5a8e14998334bc3258cc09fd329c45224c99aaba01340ce8099086e02fcaa24b0196023fa441a883719313e1672f8f8495df0e441cb8aee956f06e455b4d0f8d2a1a4c6874bcba942153c2a08b1c956b2ad42a785451795308641b8a051055307ea138436982b305426d84ed184128a635886b3145213a460f4ab59562150455a5109986a151c60d4ab783622ada300d4fd0c01432e2b380d29dbf336cb714e8fa1962fc26fdcdfb1bbd3a3651e8edf14853a2e7458e8d1d1d441e2a0854f160d3a361e48e8ca20b193455f5103a20e442488283cd220544261e483d3221102760c5809d0176471aa55c6892955532e6a0864b19a1328e65194cb19e52c7e58f8ce70a8a2c12a65c391072e3322651c393072e328aa64ca550c962a22a61c5451963152c6584a3594fe28d2879c3c307dd30b635886b318593ec67d88a20a19719346a0440988120e2a7dfc4e909f6329a7d8c64d15113d563fa82709b9f438c852821520f1256603e807707f62562143c28f050e432a4f4c5970b2603b422d848c9153148475843d9a98643cc1eb83d91d290f46b8083d11151000e87290092192443c7df80031ea9277e4ef89e91f6137366e682151b9d530e8798e9b07a63adaa5fc43727220ea2a5ec64517313bae5ca846f16d51fbe77587ef1e1d52de2d2814aa1e73a5c75983d51d7937eebb28dfaa1634c348584a71a1e62a0a448ca71112147e625e8db3215543ce2378a5494e358a45384e83a3f23a0a723ce490792391a2efd4b70bba177c87954b7a11e176c84d48d19c9e234471b4dc19b82090c731530b8bf24f0a75cc6c325ea195a730ce6b078e39b25ecceb91d5618dc7304a239446139c5ec4d0d88b6164a542c0ed261529c654284f909be29c2542ca8509ce3432a59c651237d52ae343838aa94f4b549e186c6963f153c2a08b1ea947) (ReplayFast.packedGroup 6 0x290a524ca491d19286e50d854d0a9e2aba60bcddd0cd219d4a194be581d612325e1c11522e108ce2d8823295d72c5457541dd83ba50da5dac2d32a2507862d681e095db14fc5764471a6f611c2206c62508192ea6169929295bf02dc856499186f6264253fc35d14fd2b461a490ba918323048bf49e9a84a448a3a0cadf01711b3e2a68740861b027c0ed830d065a517c5d48bb50d9e2f94bd0826b2876027c0ed830d286a2ea414c8bb50d9e0ae44f4832d28be2b445e1928f0ae12f969478ba9013e076c1868bb50d9e0ae4a1a82990d3227a4196945f06922b445e1848f082a059ca0c9359034e06ac28991b317ca443c88a8fdd201240d488980df00aa03dc22191e31d7a43248bd958897cb17bc17d82d32ccd2f0e9479425127e3112568c56f280a3dea367d4350532076c34c82bf0cae49dcb0c80e50d9e1b34a1a83491ed244ec5688513236617bc6d24bb5a86a2ea494784c697530d240ed810306192b461a48c7722761a0c85d49a7a3e248b2186c09f061a2f0c5b889a7152e2f04568922f0d2a2e1a58bd1670639269e04f8bc316e2517c2a9928f06920c3449f8f69176a2ea450289a70d3e48bc58b8c66934f19b434a8dab1536269c5a34bc3813e2f0c900948c97870c3404f8bb516422f045e18be50cd233ac9164be5986e48ba5e1ccc128be154c5958a9529912f06947945f06920cac4e68bb9234d2ed6a2f8553251e0d2449f8f690c322ea49008bb4977f04447614bb5985a48bc33686951b56308c4d38b0a975327348564b17906a20cc6038b1716ff1674baf430d813e0c345f28b3ba91a5ebc5a044b186923da42584b3996762ce459f86af26a50c3604f830d16fe2e6404f8be5164230e431f81e717cd2dfea2f94350d320c94a37917f21e21a4450b812128da144c6c3430d813e05742588c39059218645f38d3d198e2cac689830d1a4d12c61a482cf09612b265648c171846136ca064b138b3a1914a6c4a15906a5d7c4194959a84a103c86546dda9aa3332307c09f24010d360c6833f2a0251ba119c393034108261528370813f049c76981270c4227d409382090c42076c35188350ee220dc2d2868f0d32027c17f823318d20784af385d50d820d345028c210dba24fc3d988b10c1e589c03c801d005e519c5bf83bb0ee62562307c60f2e462ed2307c4c1175259121a6c1270412076c35188350ee216945e14233859e0d4c11997988413049c31088db0d32027c17f8127057a579c2d281db0d1e175436095cb18d214546d09065245a4fac6138f5d127e1ecca68834d00ba2854a33820885e73bac5ae425b9a862efc2a08bc0840b0ca4af94127824e096c1978653013e1a6458982050c1e1a1c2d482ff05e60d64b86827904e6022c1614b1384b6027c34c853d85fe312212dc25b23fa14f24b7c1e7209914f658995e704b6049cb0c81db0a7a1a8c31a8835106e1dc44b786a3106a1dc45e1d38126f62ea608682c705b52c4e589825b024e076c35188372c32579c5d493eb245a590c0f38ad09627096c88e496f940a1b724a6d16d22951b769168c2b17865bec589425b813e1a6449f86dd129a141c2f9942b23ee0bfc344825b05ee084c01684b4929b1a6476f812711aa579c49f81db0d1e31cc5868a0512991b76093896f0d321b7403c80772f1e46825dac75721552c96363931d0b2925be09388d5127e076c347869918e653446178a0512dd2c3644d8f692e6e0d6498e48c3a4b6164a18ec2cf1e7a0c72307c8c30c1d2b8606d922a945314546b3496fabce2536a4e922c8ac7303c2a18c30829734342cb412792de049c26a9397024e158c514814b03b63abc4a64a298d621abcab48d20929b48bc34a8d188ac7049c0a5896f013e076c3478699127e05746398a290ac617cca1580ff023e47dc17f868924c60084a92456395c2253491786950ac52b86570869f0cda1a543498dab161a30949bc8d1695c320dc64292bd15c1049e0a5896f03b61a8c6658bb5024e2c925dacccb03b61a8c0a5896f013e1a645da8b25964a32aa5dac2cf0d1e2ed49bd4b259daa312c5928ed7ac224e0276ac83728624af46954ccb8296076c347893f02ba31cc502929c98e70b3c1a986c9283a31cc02e414b92de052c66586932bce190c34793611daa191cabb4ed5a3d23b1cba08a549acf18c417f90fe99575994351922d1ace20d20a5c4d5013e1a6432185d50d0a12fc17f814a98971abcabf4bb593a6537c6554baf98962ebc5da4d67a39a2baa655c2ff170531261938353250257ca4b7c1db0d3225bc6138ed519b21abc67b4c2795d25632587c6b30d5e30624b7cd6703b61a645878c0512de1a645878b01245a503435986af1595301619383532be608bc4b94b0f98922ba60ae90b292df136c4b78cd90d661abc613496f89b642f4602815d15d21dbc3bc919d107e1a7c3498dab1a2e2c344b78caa95d32c3c323974915d12c3eba48b0e9a331a4c68c4c05980a191c6134ea5892e5d826edc49b2ec12c0635c8dda80b71a8c580805a9acf076c6b3958d2bce336433486750d5e1a7c41a94330ee25204b038b85154e43d45bb4d6783b60574af3869921665a4466cd22f0d2a1a4c586958319b1016e02d922d0d621abca908ce298cf1a7c580922e868f4f54718409f813e18841a34c098a0e12d231ac685274a13021a3c3490c6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc03e843a9c0b39fc74285211c090f661ec92f907a13f4e70c83cb1c353f46270956c9c6315944f44deb8bda4f0a6f3c1211ee511d61e38474862b0c549d7491d80e65102228c7070f4e132c228891d1cf93796b0e81d49bc7407c7e88a109b8f37ac6e3821527aa13246f34dc79c6213246f2491fae26371c48f813d1bc5371e6e38dca9fa30aac5104f03979e0aac6284ee99e063f4c7ea8ee910de3f42781c13b1e05407e1558a38a03b4bfc56d4deba36e13246f5501b89c62e1a781d01f1e06406c437901ca52728cc5345281a55a234285dc267057918563c68615217549e65c39245a78a314a91fc749177548f68db83c91cd5228e0d888a2a457034493c520fa8fe56128f8d2d52efe16428f4c22d0b2d4756a3f8410a39b01ac0758596a3970a5c36451b7a7aa414a8ccd4271bf621fc47c8219026e379a8c8c8e7264545c607691ba97bf11743634a1f9766287c5ef516186920be4a2f4127af1a049a891c269024d447616492250ef219f288ac3eb0979444e8478451212d43ce7d38fa1078e3e8a878c4bb28e9432e31186a8a17b2e641558be6a17711942ca50b19f2a3cf4a1550af84620782856c50b0d55328e65186c69df33c1c46c83c702da3f9c0b68ef91ec9429eb1e96f50d91419678382c10792236218dd3db2c7a0c6a82dc629139d10261dc84089f2b194c2d481f30ba93cf6342950521553cc63468e0a9e5b3cb43454e61a5363982775c099009e5e3276ac90913fd3b3e995977f086d3b26196958a9d5f127c7574d098d2a1a4c6844eaf8d22570cafc4e8da3964f4c15186c8961306c45844e5f9022130271cc2132c3a5dba6fbc1411bbb0c9cafa4da1a72e13547094cf99662045c67c4d679a722e2e2a38cfa96e7359c5b985411715359e29f96b29a871f4495a829325ee270a692c1ed2ae519de9f0867727ed348604780ee9a330cacac54d1798b6151c6284d0d83de07b45a042f5a4c6472c9e982f5019a04d2670c689097933663268b40999717acbb14cc1801e397c1228f94997f47dc0c54a0383de07b45014cb1880652e2655c03105a253b2184c14306110dcea1a8349251e131c1b94c9f80ba464409a4c8f8806511a642c6c106e931de947857128bd31ce2b7945e98d334e42a48cd094571acc3578a2a98cf1a3458ac6850d125e5a0cec04f03392bb68ae843c95d72c5457541d985a200c40ec8ad095d72bac5768cb098970d4c9734c49900215945c28594985b0b3c1948353191d30ae05f848521e5309632a826700b5308e46f94fd0bfd2f6ea4486f7171b03ac21f4b85927e545a5bec6831c152d7e04a920e968f01ec7674b39897a3cc42614b37893e2c862b6973c963755648e34af98c5652fa57ac3432d8a585476486c88f5b15b43d64af195822cf2574d54d2ab92b261f289c2948f41ec853821521c927a6a12832d0b2a51dc523847f216111b623682b713d12b0601a951a88db50942c981031002416c2364a9fa57e531a249c1a709252a5e0e8844094a307e41864a15a9e634d45a88cf6934f045c552485fafaa2a72336c1ed154919ae3cd92948c1f183c29f8545164d183e691854b163916f6019815e80b7027c02d8cc70b6b027c02d85b51642076c3078b2b182e044454445b580b6027c85785b503b6183c6fb85bc8b6b016c04f86b30b6a34922dec1db0c1e016c04f8d110d5e211491788190cd630922dac1db00b6027c4648c231591127634c8cd71c71016e24e805b0b6a183ca468a97291a076c60b810d270259940ed922f0d2a2d822dac49d0d22016c0ed809f0b6a0b3c90097af127e308c1a996650d922f1c78d832713c252546089689223e459a2dac49d00b6076c04f9201184628145e38ac719c2285434f8545106a20cc5788b7f1581127602d81db093a56342da86af0c8a4584916948d182e12bc5af45b595e2327c5a88cbe893b1a64574805b03b61a6424e8af102ba1abc3228af4893b1274a468c17022e2d7a24ec645193e43d465643ed822e0b7c2de957a80b7016c24e83530c960fb42a485510b6a523454f45b58a86152432581db184636ac3648b1b0b6a1a7c32c859d08464d221f6c05b093a0d4c167864b03b6027c52883930342523460b810d270217cc1f6885f292a050433694e726862e32336c64b03b6305c08693810cda1ac43578d028cdb192c0ed8c17021a4e04a46922f108a19b48ce8b85224a2df242fc64b03b65ebca468b3887db192c0ed97af291a0d4c1678d2107da48bca4a866d0d2a101c42f8b8487db2f4c5ed8695247d016e24e805b0aa2150c2a6958d11922be202dc1db0c965ebca46849d14a20e641198b3700b62ddc35789a680b70b3c1a9923d045e52542b081db127e232488d815f0d92016c67189e100664cb426a8cd90bde0fb22dacb1b080e44b224ec1db0b6a2d1c2a18ac7142a2c549cb84d5093a24ca50ac1db02ba36ac58d869f0b3a28525a3c5b50c96076ca468c17021a4e04502922f0cda1a545c28b4715364de45be4c27822246da2dac5b50aa2150c2a6958d02ba2be22dac1db0c96252ca468a51073216d4587922f108a48b440c8b7723e23096336857302ba101c1ff95932271308e3488c22958f1a446038ac71847127c31e9428934f076c4d34c218c962f1e60b8bc724592946a3e866b0cd24fda2e3c3930b8d290e5288a5d0722) (ReplayFast.packedGroup 6 0x2b843e087b50dce02e464bd08501d2390a05ccc7921260a0c13f908b20fe164478e908d15724b2428d852102ce02e47f84ae198f631e484980d508e6108478e80e51c564212000c00113973c742c8c0e31c8502b663d8c791c56424a000d01500de31e48499097088e31ec05e8c97015a000472180e9210a16448488ae1047a09141209039269e41fa2c8ce4318f245741f083e30b22426435681db1395325e63d8c79212603543df8473191b10ac8464c7b98f2424c63d8c89a12a0f4c8464c7b98f2424c63d909907aa423263dcc89078a37ac84d8c792126112464483c501aa02fc05d915d211a42441dd8075083a00cc72180e901c604d480a90851e3a3f3463d828500aa06449034c8998f2424c84783c7211931eea719179207131e60758e42861f059c0b58ff101f60c3a5c5cff116e7537c7e64b499b121b0a54cc68d14bd1d368e493390951081e65e8b49047a58641034547a2561b2a103d1092232151c1038b49252a345a1b6c1e70e9a20fa103d3eb22320db410397d515310db60a98cbc840f081c65e868f065a4aa49f54207840e2a62127d68724fd081e65e832d040e54546b342079ace2d240f7823d197a586488482c90a8e089410383332595081e10382a905fa0db2103c2c9169207bc103824e87fb093c1fe875e8a8f33dc2a38d3496932d249f541898312088c9a84b4998f62dcc5c58b4896e7552c64686b9291a44625a4cc7b1a72552c5a48c8d197a1ae4b12948d16e52d26aa58c8d0d7231e4a468b4898f331ecaa58c8d197a322435c948d18f22e9e5d38932991b32f44b48a989913076c6b34c7b98f6552a643c6a521bd31ee65e8f3127d52b762e081e31a852a6667885471a5d28f615e81f920991d36155874d044127b64f68a3d02222b723c8c6610f2221da504ca990222282253fcc5b1ca928d653f8a34988f13648da4c01a58a452c36442af9f5e3d9c7c68f7f1f3e0abc7cd4be9836e1e64397836529ea54a225bc7d3096d212e29f884b0fce5ada2e2c6af19d219e48d544b9822a12e42e24a9f953e07e25e3c5ef05464f4a5dfcdc711a12ef62868592938b14c44e2424b88b6092a085c6850d0e042a5ddccc11f092d7601092f0935b14844d64ae5802e4e4a4fbc1f90b8636624b8cb6f03ed170eae685c28b97278c08945c39736079c5f443f3a7de027a0a9c32d26d5044e0898c9703b6044c64b815318020fcc0f192230ef220fc6fc869e87e7054c600811303420fcc5728c97013e172c2e18969865e4daa2e5c09f0592488c4b4877909aa20fc78f869f060e27da2e1c5cb1775054e0d083f315ca044c64b897116ba027c19495f52c4a054c2e14b5d87e62b9419481a10d1e57cc16786c30ca65b0c9a74a45a0ee027a2e1c0930ca24cf42ea43f382ce044c64b83f300b6078c2e18a45022227d4a91485b8d7656c491747cb860e1a7a1f9c113192e0fcc5ae45c38226076c64b43f38226325c0ed81670f9632342e1885b0d1e044c64b897107e62d8cbe7810d1e7a12f426a8933124630022e1c5c3066615142a58c871ed2322242dc113192e216c5e34b5d83b6044c5ae8c968b87044c64b81db0b862d7663d854f16b9170e0898c9703b61f2c646816716c604342e148c9a35a48922e1c7cb191a2324328868f0226325c60b85450a96321c6449397060e1354522942f0b863004a348c4691931f2c64681670226325c4b883f303b623245b197cf021a3cf425e84d52a46078c9f74b5d91b65032464c113192e1ae463d811711b654ca3e5c5b103411e4691584c68227044c60081a12afa0d4c1678b5d0aa64d6c6238791127e23246408a45190e1f2c63d909d13b2188c17d90a727b600c422a47cb893613742a095b517861f2c0f3919d177637dc2924791948a32240898c010f2204441158ae48f23044c60081a116ba13bc63d879103720b7c3bb87710e5a1e4c91f92d91bba4c545724791859e0d4c0d081e303ce2eec1938ed3269513be2a3811509de161433dc7710f9a19ea089c2c9177e32240898a4519262ef46238c7b0a8e1e42089ca4515ca2efc6448bbd18f6044c0658c80977b2efc644885b177a3684572854b022248943bc83f30d7536865de8bbb05922efc6448b5d2c0e1dc43c98c932de2311a649c2fd1d912ef65de92d903412ef61648bbf1912216c572854b03660444ba29225190e1ddc39687fd19262ef46464c93893e2b9432995571b42311a5dfcc9318f657745df4c9383422d745228115244a1ddc3e98c9309aa29946408c8728962fcc7b48ae5188e0ccc46a93a11775324e52281151002321c53284dd19012efe6408a450a1220042c98c870aa6126c6498bbf15c9324e0d08b5d188e23545dd92951925428e3e6877121460fb62a783ec8c77192431d467b85b619ecada529585564a5294ec1e3283d4a6e167955f063917462e8809ea52b079c12792a52df542f685e8c5ca36f280c5444fd597ba0aac5c74ea78f6624fc7ae80d280cf00740334b0583ea07cc01b4a25944a2c12724ce6d1d4e08647244c5785465dbc1719166838b0f1c0e24a198b924f720e2c6e90f421eac1bc81cb073a176450c40d9838a036410a97ac9767062c0c380fb270d2b565c881b9110b56e444281e7176529fe56a8a7f0366315a62dd2bb03664f2462d4e858c46427a3ddc1b90f7539fe0fc81e08877)) (q (ReplayFast.packedGroup 6 0x106c23c8f910112425c08081950af606f423981690f863fc43d586070abd066e05b8431212642341e38445202a037c20d84791f220224230840b212e04040ca857b037a11cc0b381690f7e3fc422895371f9906668ae812d87c2390a05bc0b708f2390c6fe94170aba14c4b3840b7a02a02dc84980df0112425c0ca857b020206f40b38dfd1c85040601d8e43020204b484741018e620404044908d0e6a390c3d59097202a00ec23c855f0c0e114405cc0b91f99040684683c5078e457484740b7908e00ea054c51b0831019673e84cb0e221ec496f403ba11a02dc0b381010702117c0328ff10152425c0cd84791f2203d401d8f1d212a022495c86fd0e36052428d84110862424c3b19014816f040401d8f1d1c86011c054909700ca3fc484a84791f220224000809b0862130c849908d07a615dc25781990a0a1a6423b80b71449066623c8f9101ea02243ed86ff016e4ae2080c03b1e3a390c02380a9212e425423c8f910002423c26281010136106c2189093211a157cbd48742820302a484b9095211e11e47c880651fe203d404481670da502a623c8f9100ca3fc405480b782d24052054c03b1e3a02a405b8097060502de23c8f91212a00ec78e80a9211a12bc021843121260f4c20d80651fe203d40448001020202640b392b90e0a1e941d085b103f211e401d8f1d015242340008f9100ca3fc407a841b0862424c080809902ce022484a92b91c86010c1e984af0e0a1e943a1908f074240e42dd909907c602da080c0471c8502a605480232ca902a6846925308c211e47c880651fe203d401d8f1d212a02240008d9d0136059c95c86fd0e3610544e9851b0292065c0cc8fcd05de422a032c065212e02a40b38768815302a4849909500ca425c84684791f2202240808fcd01e64ae437e87a71206326c847410180ca425c0d3853108c201f4000810102ca0d3cb1d42978f421f0c57d40658152424c84a80890aee0a5c80a819501be06f439c87c900ca213a181d09508f23e4484684c3095e2c0a14bc03b1e3a02a48498e43008e42542bb844700fa11e47c8800102ce37f420d908d008612bc1e9829708e61f0c3d5870b0f422444498839b211e3f341bb845f26324bbc97942978152424c06f9014815300ec78e800108ae10c40548167104502a601d8f1d052e425c2188457212a4054209857908f23e4404483770702423484784af0792131405442978a620ec201dd09508f23e4403f803b202a035c0b783cd212e0a5c7f8908d095e0c0c7e68c710ae60bc2181c531127221a214bd015079a425c23c8f9102de005484a87dd03560a5c3808302852f1cd414b47698a625384019915a879b390c23c8f91212a022406b819502de15e400a81bd0e6a42343d589110ed101961e68065211d02b62378112802b424c23c8f91007601fc044908d25921ba43808015078a0f1c84780ad22ba046421c84ab08ee29c200ad093211a022472184791f2200ec4e59095002a12ac0cf908f07c22b8623b8510815b11e47c880f301ea2e2a00ad2c90dd21c0406d803b015a005408c49cba5921ba438080db095e4ae400a80ac833f111421583c7033d24e65a981648e1311e47c895e90e121b9c4dc84252119211e22b80011c860f9c24648238136008c209430388f23e440b480f50112425495c908c852f00048f6845708f23e4438f92a71046421494182970605208e23c8f9101ea063c38f81490a3600048f688232136211c8ba908e908f063c038805908a604a2411c08905320a94842871321151f7672184791f9a3e4407a8089211a4ae437e87072f0a1da67af908e8e27037494846d3a11a19ae488966d2571181e2658b7288ef181c80a8e4308f20f848ae84771f9a537c05c4477a11a424c848841d0886037c2b984791f2202240c889191e3a499c0b387dd08ee1ce2303d08d212a11e47c884af0112298a2c8c769087111ee3038a8e88f3390c000921c8113022480a430fa7e22bc20cfc0db127202120b5c713027d02260008e4301123f3409b921d1f2102b621588468113537c7218001015a3e4409e8089212902e60008089a5da42347f88f9102d2496c84b80b7078a0f9c1f090932226037c2bd808923b63c7205bc00100d502b672180011045022621596af259100067218089212a000463d8c792126035405d80e31e3a40542bf908d085602b40b3816f02d63e447f8830f0e46424428d84430cd62ae2056c0e31e3a31e4849908d0856022484a90150afe31ec06a92c90dde1f2423d4089800231e484980d50112423c02c84450b223c74721908d085602dc84580ad07d6426423a87c30f56072c36285de816f4054074908500de31ec63c909301aa0a0c0c986d2815b31ec08940899396325c63c807f18f60aa408983e101dd00060008c792126425c2bd90148003425c000908f0b223c7480a806f00b231e48498c7b221a02dc63c9093088e390c0749085050609fc845907f015a1f043738c792126035405e8c8d29c640e40e8934f2f0208f418b8ae1011102de84d8c9700de016463c9093088e31ec06a828508f21efc3ff9149033e2e2a000c9cb212e31e4849844700021bbc3e480ad192d000684b8001017242441c080b71c8603a48429015050a09fc84d907f22c6106c8ba94e3137240e47c8978b03a22d6a570c16b1fe102e663c9093088e) (q (ReplayFast.packedGroup 6 0x1ed4847840108b24a3204dc1a30aa600ec6ce84c5211e116496383c107064eb429a82b080cb00ec848908d00121134721837b00021e9c3cd87eb122210042ad908f0836004c9e0404781ea05a429087c7135221ca008c00900020044721801300325de48474019801211e42628607099602e484a401387be0f9c84784c521290046721803b212242341bd800908f23e440448011078a0f7c1f3908f242e4252008c0111f9a11e47c8801301e203d4a498ff0802700447e68013210a453481c80af014e423400481950076424423c8f9101120004023907f051a0a2c0e3908b2136006495588e70e6e01e403b85732f0e06f2023c0111f9a004c842827d211a002401d909108f23e44044807b008e426c148908b035220a484780650cd6425470e8f1d0b12109484c89b9265e26da032c4791f22059c0b797c51e39011e01d90910012113423c8f91002e239c0d185731fe205a44d6401380020a0c13f8285211641fc84d807b2555004601d9091211a002472187091e3a522423c8f9101e600ec848844d01120f141ef8065211d0026721801100764244004844b211e110c849844f2136004c84a84791f220f7c84684af258e37ac356923b2132076c63e401588f23e4484a84af007642440448fcd01e652240cd8f1c802742541e2908d07ae0052004d08d0026426c008909500120f141e483d7211e00566f590988013390c009909b014a422c0089095212e00ec84884791f2200046ce804700120054141828d210a452c05881a720723fc407a8169013638f484c908d0b760dec3e3839f0f4a1c1204dc4791f22425c009909b00020294845804700120054146914b034e3fc40b480f50326004484a90930ec64232004c011212a00ec84884791f2201540048fcd0136424c84684af083a046204dc059211e425423c8f9107be4b1c846923b095e256a023d0970022425423c8f910112037c06b80dd21263c748428077008e005c7298275034e426437a90390bae42342dd84c3095e297200ad0970026426c23480a52116064c00890950076424403a84791f22022400091ff0de61ffc3d086e70e62005478e8077008e02dc0b3816901363fc420d81a701a60a64842835f038215cc2bf90932286423c3a1908c816f064c01d909100ea1bcc37387ff0e62005478e91ff0f42022438992c3210a424c7299099016e423200ac19308f23e44044816f002a4ca438981bb047a42141ae8da68027423400890950076424423c8f91011212bc721801300aa002402c8fcd211e066c78e81990232107484984c307be256a08cc03b21220dec23c8f91008602241cd879d0f461e6c38184010232146c0b381692a6e3fc20cdc4250b05004e01d909100ea029484581930522390c23c8f910026066478e80d7084a5eac3794199878a5222009c011212a02948458e4308f23e44257801301be035c06e90931e3a42140238e5304ea426405b879d0f4e26dc84783df229a40e42eb84c3113d02de01d909106f611e47c884af00860e7c1cd85bb08360b1481c40138076424403a81930522390c1bd84791f2212bc021808923fe1bcc99d87010f42482c398839b0836109478e80471bfa505c0b3823d0e264ae48428013278e1dac83f40a59c8611e47c88011212a42342579097007642440448001014a426c8ac926b1e3a01e4212858301ea3fc2052c4791f2242340219097035a000405b845b258a41fc008803b21220a2c052919b00f201dc7f881830e763c7442b842510a1029601d909120fe18dc8468001210a06641f491f320724eac3ac87bd251a02920ccd07f051600ec8488637212a423484c83d70332423c1ef8112833326dc2ed9296816f005478e8011212a424c06f90970076424423c8f91191202dc847908d083a0a5c20e8742816f000403b926b213606b401d909108ca4b1483f89912119004684b80b70022040600a81008023425c05b80010021005623c8f9102de00520acc0d70203514478e40b7820211e47c8908d00860f1401d9091016e423c1be844b011215cc2c6850d2126037c20e84731c861f0c1f587ab0f4242640e5847b07390406080812d87ce390a080c0b702020fac7214101a11a00ec8489093083a037c1e2908f213204047f881a708ea1f0c3e087ab0f6a072c55c85df0a3659ca080c00500764244849841d01be11e47c8804306fa112c02c8075011200046cf80f502d2005478e812d039a49a40809085213640e414c926b250e422c3ce91e30da241fc0e18257046904b60b4818f01ea107406f804306fa016403a87c30f821f143d587a10dae1c7439b888b03960e7416585a10292126c34b85b7037a15f489a41018076424420e8001039a49a4842909b053248c205bc12d08ca0eec0008479016e511c57040b788ca1634937403b816e3c7480a84791f2205bc00a803b2612390a05bc0b7211e066401d40b7a02a02dc2189093083642340ac8ff100e2063c18183810202066c03e800104fa034c0d6908b051a0a0c842825729e208d21c0c479202a05647f8818f00e204040cd80b70862424c20d908d00fa00044e1818506520c0c13e80d3035a422c148828d2266426a181c3c7088a0164b5a4159816e10cc6ce815902fe1b0a0acc19b000201f408081a701a614c4a708ee3003e02641aa8158820302dc2189093211a0f1c222901501be) (ReplayFast.packedGroup 6 0x188c12743cd8c8a50fa1d8d2232ec2078c2cc8a4487570bf468c43a18c8e503a1cfc3a723450e6e19283432c460b3c1c0d65d06390c668d8831886fb4e5caec9380869f378c5074305a9122e340354303a0ae488a17ac1e720ae581a16ec1e300b50b2eacb86752b310a5e83b829185fe52da145cfa70d4a3ee2142ce690d4a39da0aed41b189205741488285161a226c332880128365cdc14b86890ace0a2a14bd41b2e6e20045c28297161a5cdc148889b0cca159436587b328360b7490781a50d7e0c1214bcb0d100215949b182852e6e226c332941b0d9614e40d2911b0a290a46586889b0cca1594365941b05224d8c29c81a52e6e446c14b4291961a0a442d2868f0aca0a1444d86cb10021ecc5f9941b05965cdc46a8d711b4e2e1449f957d05ba483c88593e905c20bb49e686c30b9a291491c8e6885972c3414885a5115a4dec0904291961a226c332941b127e5cdc88d8291052f0a14a6842918aca2c3444d8665127e506cabe973725ea1ecc16e93e91d4e039c148978b0d22127c75c830f1ea90a4e8418dd2850b2c3440082930c46226c2f786a5127e1a34a0d86652e6e4bd431e805d0f66159406980eb0522237463385352b0a5534560828485272c342b2889b0cca24fca0d973725ea18f4400850d0d1a1b2c35482e105ce18542ff429181da5cda146c1831da90a2e88d93810a290a16a3a962b141d09fe1d4811284171dcc08941278a16049c6964125864e0492093c12709aa142c1058d1f0a7e559a105c0a70a0e142c09381b3037209fc7c1828518ca1b341058c410a7e1ac416491ab021a212c68f420b98ee033c105428583662cca13fc0a7024e06e40d9850b1666586429f86b11056464c285850704fe2edc5ff96fb16b109fe63b834924ee040a093c5070a1634e2053c0a70a162a3a053c4d504fe29bc34a828505162a240ed869d106a20f439487fd059e0a344ff80a714f2127c9c09645021a0a447098127013e28e41f28651087e026c8bf429193fe135408684bb1c2628e4192833f1de1029e34a869d106a1f8435880a70ff6445c52a841f26c90a3614284d514de09fc1458a8903b622541948635148a078cb8e938114f25a6c9a1428b89aa29bc34a827f03b61a7441a881b0fc2201414283c509560a2ca37917f151a088c0a0946129aa492c02281e314f21edcb58841b0b690a2e26a8a6f0d2a09fc0ed869d107a1ff41428301111e224c2838a39051627fc53f854b2e6a162c92893f90aae1564070828324e90a2e26a8a6f0d2a09fc0ed869d106a206c40285b11cae5ebc5108a8d0d5e50fca738a54850b29bc34a84d505162a24142936c851728b4537869509aa076c89f888703c604343109122850b28b4537869509aa076c351883316fe2a3213fc50715050416adf8353059e2654082854684fb127c29b93812b86555213bc6230d4d09d62f9850700a2031a12bc48304ab10fc8ed8c1e849f254c84e86a90d1a169484381cd2c9a4ce48e484a918ae58020e6c65329b50566a6f80bd053e05620e0c11724f506ee34484a305e906a64f68255074e295a0cdc2171b61066616789e0832b193c4154189868225120acc34f2b7904b62a7940c8233595c6d986348203280428e40f587aa3752008c1870eae039c00840f3a82e2eca05cd489176502de0ed869e81630c1c91740af83b644b2053c69503b61fec7e8846b07f2461a052c4d5272d026e02680fb02f6047a021d27d00850226197809703121f42032c3530639017e0fc805f17ce0bfc032405f8112017c68695e1129502260ed805e80cb0af485e896f1731017e15e923903f2170c17f904c808f11248ee403bac0a34d200cd0372082413c9268fc6802700ecb988013003244f4590832d008e5cc48b88043857e4c34b73403b8d7a195401d8a5f0d12129c974927724fa4f8c568829500be35e4021824e808f0d241b840439e1a51cc2998438807700ec8e2808d25d203b421c853128bd00ee649972f00262c84a50972f261a38c4069974b0076054c3168d3b0d920a8c263887722aa524428991b3148d00ee59094a12e5e034c986974b1926054c01d8d3b0caa190c59d8b988077195435e81531a762d0c5d08b9b14be242c5a740198fa24ad432a97211386370c8a08293294247b2009c153065a07e404b86552e4245045be840b29422bd49878a9704ed002605e82992f79000680a800900020402004c0090002424c2bd80df0076424422684791f220f14009908f211a010c1bd841d08e6390c3e183e10f4215d484a4013878a423401d909106fa002400090930af6037c226841d08e6390c3e180190f560eaa000c013025a000200ad6ab0801004621a82272715000604484791f2200ec8488009032a4234000857300223c740098e1d1c85004621289188003004c008803b212211e47c88009089a065403a80010916124420d8459211e01640ac86f30dce26e47218e1d1e39004e84a908d0076424423c8f910012011c7f880651c86005404d80130a3654dc0b28c8107ae42641948e530315019601d9091211a002472184791f2212bc1bd8089078a0f7c3c5908e8027423400490951c8611e47c884af0af2022403287d9014a0f140098500814b425403287d908f23e4401d9091001242340238ff1089a390c257857906f6022400080150136156c28087ed0792)))) (q (q (ReplayFast.packedGroup 6 0x10545d1868d021a2d34912877510121acc1248b9511c22e640fc8cd91a1a18245ce8ad308b212ec24f86ab171e25845ab4459969a34345a088e1269a1bec5cf82251c51107e124901b172910565a683ab021a09245ca81db1cf224ca1d5c415075609245ca88e108de2daca08841f170e11645b884c3270213545c786b10aaa2e7c6f487e3106e20b45d1935b16ae59a4507441f970e09245ca83ab083e11bc594832909be58945c744df8d62212a237c3ab083e10c620a869114bd107e0b883ab26b6091e1238b56875710541248b9507562dac2188ba3083e2e3c9c2850b0226122c507846f09be2a9c0d981111ef9137e2188ba3082a107c5c79385141e142c08983ab16d62d343598249172a324c5ab959f16e24b64594441f970e126c1248b950aaa0eac20f443187562d3421882492822076c359922d0d462dc441a929d013d0eae5a6841507562e8c0ed84310d4620d43b8877d2446078c1348b991a1a02240b84431849242821d5c415169a0b241248b952fb2044c5c384df0862078c16c87770ee21ff41d58b57141e06e42c28e230a962e3c5538f311d5d0eae17e83ab03f224040dd84c0886310545a682c904d22e6428089cf0c0a0eac2188b408a0310541348b9916ae14049ce8247954e091c507450184922e5420a8b4d19b2343431f853f27022e3a20ac41517460924371441596f209245ca841516ae13bc50744fba7322e1a20acb79082a324c55344f19c462e3a0b8c171141d1036afe840c89b31a0479c405780ae2472204c5ab081113161978c4e895f327456044a782ba25aa23dc5ad1e7511de2d28e8488eb36cca3d4315834a0c52239c3c5114d11b6b2c93d088c35cc4aa3440da2ea103222fc67f170511667ca9470888f02ec56f444588ba4e4a1d0c1170932050c76196610ec90926507818d154e09245ab82478222091a0cfc03f033d06360ae8b8f031a2e1c24d83a116f25d3428385530b2e120c20fcb6b22722e7a1d0c3a1031a107c5d1830702ba2e3c9138a0e831b05745c78113088a2e8c183818d16f2150427886a1106a2e1c3b887cd2a1646145cc8b6b27de57ec0f1922316990636124844517460c1c089815d171e2e1c24d84e50d4220d441988370ee2063432192bd16d619541d8c65100bd06365d1818d2f422d341d8805e888b05745c783a11ec22de42a08a0f170e502c6168b4c883f14348a843a187422de420f8a0f02ba2e3c2a08b87281658645a6441f888e0e845bc8a0f11aa2e64a5e841f1e622daa20fc1150a9a0e6493d43a1888e107c2228447173e42743028509173211645b5845f09862e1c24f8b8f0d1212542ce86af065e2384086811d0742535488881e30226470c5ce8461223a2d32230c6892abe42d21d0c803101a467440c8779224a0e849128141044645bc5a6445f8a1212f222ccb9f17321674a5e832f0d22092456e912914b620345038b4d0ef2553a223c24905fd11161248b4105fe4274302841f1732343466c844516d6111c0869395171e1ac42a1882e888f39d416f83930eea044c40491c327362e72222d09d0c0a1a4452f8b4d059210c663a8b9e883f42743118b9d0a1218a48f48113141e2e1c27383a70a12164c96a8ea28493107c2238ba3088a13541248b79060e076c34e88350efa11445a68edd227e04340f1830d04d202242184451869a5862222c4471746107c1248b7903b62e1c50784e90d220c1c261810d1dba44ec2228b4c888f1aac284824916f111162cb846d2e724c1c4c7441f941e107c0b84249970e11445d1844708a22e8c124832d088a2dacb63811309b2283c08a8c8326d62d04b3e8b9888a312ac9ec84511f862a9a228c4ab27b20c1c0ed869d106a1f343f08b9f065a2fcc5c7894f2a62154c4f48b6a888f2a9c20ac54f082911162a6841487230e440894415a6b62d3420a8a0e849352f49698c90848f05c455381b10492091c5bc8445169a14240ae86a70b262e3c2a9856b059e0d4c75d89d90d92050417d85ef27b60c8a222d7450889091e1248aa70362091c5a68e65088b05745c74247954e11143c9854f048e2f0c5c34445954e1f34a258b86848f2a9c0d8836506c60ccc5c3854f2896565c16587d5058e091c3978db9168109265ca824909de2de2124caa7172a152c0d88171049211443028b4d088a0b7c3b886a709aa1612124caa7172a152c0d8817108a22d34167844505be1ddc3b8872d0f2653fca9491af02820ccca4a8b4104921ac46c78d931afa2e3c3528afe888b152c22283650f261ca43b8952905b619d4124882116820c9c4b24445888a111c5a04451954e152c912877120361612223c54b059e0c9c5cf86af12ca49c4a958ff2888b152c12282472bd905c65538ba30222111c5bc81db088a2d5c0d88171172a152c27d86a3182e24cca9188cd107e190c1238b4d03c62d041938be882e32e8c0b888350f9505c65ab8aa717461ca43b882df05b648940f182c70cde2d3402d869f246e106c41f83330f320d941418edb02e20504a4a805f1b5a4fba226c1110a96575a222cba3154e076ca2f8553152a11145ca4447954e44845d14445954e2e8c5c384e9060e076c34e883502223b743b887cd169a0b7ca25832503c62de418689a526d610c66868b98883f2a9caee935b16f22d342a78415a8162e1a200c6232c990f9e0f1913e87af) (q (ReplayFast.packedGroup 6 0x2960f38bd4808b47f44fa80b1014a336c6d68255071e1abc02281db04ea0b7442d438fa7ae191c2748ca884eb0e3c12a80a50d5e02c466d804509aa076cbd0864304e90e3e12a8cdb1b5a029435780b1008a13540ed8bc504eb48bc34a8d0f135616ca12accdb1b5a0294357804509aa076c28081e304ea23541c740a58162336c052804509aa076c677931f0a72095408986b10a02130c0f184bd0d0a128c6d6827504520e3eaf3885a816302c498f811319de336c6d680a50a721ac402281db071e13a434a898714a50e3e058931f022633bc66d8dad014a14e4358804503b6308465640b1816247f2189c3272bea0d4caf9957d034e253436440b18c8a1abc02281db01610296052869904af05748d942559a2213a4543404599b6029402240afa44a28b2022c255015e01142a1825709aa1ae418984e9195a1674261810d0e1e2d82189ca530b3a130c086870f04910956057825709aa095418981db1b5a4c4c7c797af142502be12b84d504aa0c4c0578dad0a3e0e92057c0450a86276c022854304ae135412a81db015e140426181e3021a0b7c3bc883f0d3e1a54349897b0b663402057c0450a86331a022c25504ae0c4c0228dad09b6076c6d5869f106a206c40286b90a7250fc2688a12808b136c12a81db1b56095c29c80af0d3e20d440294d5008a135441994230b3a206c21184e9194a2684bd7838e88472014a6a80450b3a206c268887b149a0e3ebaf82cd08460e3a29ccd0309d229da26dc25704aa076c26d8cff09d229d226dcdab0d3e20d43b884d50a0212b60f196b884af29642a1854104ae328221dd1d30d85095e21d825509aa1a6466b8c2f0ca257f412b443b94c209540ed843b095a15046d5912c887752742ce83130d72076c21d8cdd0d2a1a7c897883503c6206c2cf443b83b65ebc5e74313862610ec42f843b062609540ed84db09d21a54272869f106a201429c89fd29aa078c02d8dad022514e62a284e914f1136e18984db0a8a341226dc43b2faa2a6a21dc31309aa10ec26d8551160e2c2c2a18539291d154626d85510a8a329429c8cfe89b7441c57b443b8626135426d843b0a8a33942a288b10a72349a21dcb03116214e459543a5a1d2044a189c15d04ab095430784d5272e081a12ac20709aa4e5c34c8891040e095426a81db062613a467e85431f7e4c4c2618f8f021a58645e98c352f5e0b2467594332bfa3422189c20703b629cc53485430d2a1a7c52788352626130c3b88f8f021a5864143d2251869095626a86990a7e4e5c5334197991e3262023c4830b2a120c023859682d3234412440478ad2095428684830be61a0cba3868700ba34ec316816905c2011c0cb80c312e505a60b48fa8832f1a0c17f82e305c2449c0fc80430b0e3a441b841698bbe270c84140478d0605742b980bd01aa38e44b986671f9e0c54189900305c23f6c7d490fd0002401c8149101032e04dc0b48287008d09561d2843b09061b042868254874b10ec35f901d0d8218b424183a523b6554a21dc4832e8e176c21d86c30caa327c02f83492839177e0fc8fdb2052419c7d48137236d10ee241843b0ad2165221dc4830d7a10ec2ed97470bbe02f469d862d1b460bfc1a483711fc635aa2efc0d31a7618b46d182ff06921f94a1a45db8906057434689530a1a541c80e85690bbe1a2caa285da8bbf1a34241850d2a0e254c80e8db50bb754f41f745c5845a247a27fc8d1068e2efc27f87d90f4e222c47645b58b5a270409c8ed08b5b37346e845ab8bda4b3c36345a196aa2a940db8b928b17415484482171b9d162614c91ca8b0f21dc12445838c521aa22bfcee920423f5c09b8f9e8af31be45df92928aef0854717455f80920fc22aec55d0abd15d62ba85772026086c80b4577842e08548114575a01a402c10c90108acb38fc10b8e668abf27ac50881b71439157655b8bb11555156e9118c3484430aac0dc82210dc21d222acd18f1581155e13681812bb514e65b18f1f00a22ce228fd3130ca2130caae818126d51476b1b841289a35e7c12444b7822e07b416f84d1096e1dda282c1ed0491140678f809e89f70caca5944f18c96152442444df822a282225ad46d078a0e4c1cb8a4902222b9a237d62b0491116628485930ad6276467084b508630d64a0e442d8a1a59da213d1b70c7d107e8db922287573f4c712424982e2091c0658aa7075604341248b9526b61aac5a684d5244a1ddc38b8a0f036604fa0b8c0cb02e110560658aa704922e5420a81b3141d105612380cb0756043420a9225169a4d6c0b84415875604341248b950eee1f4c20a84fb16f110561d5810d01962a9c1248b950a961ddc3968173028205e43fe876f233a091c20a8b6b083e109c21685870aa637cc5c781430a3e58bc5a6441f8ef2032c5538249172a152c35d86af173d10563489127048f032c1234229a5b2194c9db85d4819710545a68249019650441d5810d06a608143648229044619642e28b9e882b092406594110756043435982c9045246aa065c431075604345a68249172a10545bc80cb170d1056218841517460eac0868b4d244a1de416486b3170e107c939938d23862e6424a867d1739107e50783ab170e044ca33841f08620eac0868b4d244a1ddc3fe8249172a23844ce84590ca218d436685d516ae3abc0dc84f088b30eac08e841f0862) (ReplayFast.packedGroup 6 0x22c34680a3031a06f40bf817b034a1b0c3b082072e4613020dec08b00e201d403981bc831b022c038807500e606340ded4e51ff90636365808b01461a340bf817b028e1b0c3b084c1040d028e03a806f00e65394794408b80ea01bc039808b014606340de82591e523bdc36597511ec65c5a12cd637037a028c045868d04b235bc79886cb062a475212cc1bd031a028ca6986c6837b0634051808b00e201bc03981bd034e06b477b8eef29a61b220dec0a3031a022cb4281bc83df0b8436441bd8d1a3bdc8e393af028e00c4345857100de01d40398f2901a211a423288df037a275a0c6ca99031906fe197818a831b028c045807500de01cc0c68f291dee0c5c0a7969e837b3d2c1098f20831b028c36c8417070e56fa051c08b065e5f2c798832f0d1a028c10387488147022c24f868d00de01cc9518d6f24420bc428e86cb28fe0b84791408b865e1a34038807500e6025c051808b0d8609843b08ffd040e25dcb1b8fff29ae3fec08684290e16243a075c3c70225022e036868d014603ac0458091065e2dd4a4382d704c215b418f835501a503ae19780970d1a01c403a80732c723ff413086c28157531448240a382f6025c197868d0d86098405580eb014613049c084a1082d03ae245807500e6406486087610afa271a055c0ab0a16028a055c4c30147081c3b0400d82ce028c00680ab00e201d40398573031a0cbca8a80eb04c207bc7fe817b1f2e40640df90c3027a06f439a87010f8e42e20dfc32f037d07be3468e0b03a503ae3468e0b255e01bc03980eb1ade48848858f2703de14c479794df1dce132c4d741efa442442c793806f00e659c4b378f251e56163c1e3850d12ce255a0e9c15d2c7103ae19780eb037f142439c40eb8b2601bc03a81d31dee0cbca8a825f1e2e096479a823d03de3d0c77b81a700de01d40df8f210296165c44b80eb1b7906fe2b9816700ea01bc10a81bf1e1507be34686f1053a0c5c7aa41d3865e061c197868d1c16074c0ab96712cde2b5c39c41d382ba5504aa891c6831b0634286859703de074c0c684890a1a164ca2d85dd02f60fa42f08531138a0e2492980fb2b7e0ad22f0c07500de36f22eec50d0912516c360818b282e4e2c00f8593034e04d42ee41ef83a6063428695150b2e164c0f7817d034e3c142ee83e987d21a9a0f7c50d0b260ca4b6581ef0302505c9c5801f24b6177648f889283df275c038806f00e63bbc77b9131276a3bb477f85e10bba3bd41ee8efc83a75b1c0c6c6470e3a54543b0868d031a1c3c38881d314be26120e9c07100de15342a188eb132625744c681ef0726055c7f781d31de51c469b587368e1f1a34387871126d64e5c4c2854313791c464e8868d0e22297c9cb898300de01cc637875f100e150c4b1944511a51c3e52f88e9272e150c479418d8c8e1c74a8a876111261c3c395818d0e851c3e2a6870e8e3b0ca438e83290e561cc43a1c07100ea23c447294c50e161e0c08687e7272a23cc9af85530b251cc6194818d925a01c4039951103ce0632323c5090c8e0ca4395871d91260454385892c8c8f1424a8a87610c8e1cac2a6870f10c621c49b5871c8e1f045438588e5121e4dac387472b80e201cc47589132a22079c467471d8e621c3e0378073022a310c38589248c8f5454284868d0ec2191c475871d12ea150c9dd898c8c8f0c043b0854d0a82297c39544a58c8e279434686ab0a121294387832d0e7223ac43181152a2a1c2c3b088e50a9a297c47447398d1a545470587610e6f266c2a689848e1f191c4f2870f094a1ce41958c830e6e1d0a39cc07100de2274431873911e11d263b086c28e8701c403788ab10e225e439cd1a902ed1c3e32389e50d56142443a88af02221c2c38744a58d561424252899a8e3b4dac4cb87111325129635584d50e3a129442e832d2a2a1d842a6887126d61cc644687111111129635584d50e3a08f40378073022a1c2c62193750e620cb425287378a9a1d84a8a4731a6b62282252c6ab0a120cb43988925094a26ea398c32d26d61cae48784a512f91c762a7871b0e56464c3e7811729dd1c6e038806f02ed1c4e99f87df02ed1c46037807327061d6c637470fa6b6244a385c77f29891c260388075267e445c4c5464793ca4d6c32347038a96152445546478e1201c403989c7117e24b44ee854b26aa1924323870311f91c26346832d0d86271c49687610a9253144c287810ca2207c8ec47058bde5bd2381cc8313091bfe4a0815d128d108634c805e81b7076cbd74087803a3b2a00ac0db0842005404346fda982387a2dec5bf0b7a0c7a37dc655232d1bd601b82d5295d1bceae081fc8dc74a8c1a986c88dc3590491646d7a9564bba369c6bb23561de416482df169e079c5d646d1ac7e593c9fa46cda36e51b450581e909bd0dd691a83748d43073c8e8469d9516182c544467d87c6133a2e5c48b0b9519ae5c891b70366243231ec4c300922ce2304c609259d066e6e2819b1b5d0f661ec811289bb13742718cec8c6f1a3480e4609ad924b5a303c63f1459177e09085dba3b62eca2d9c121276e382c99c4551817a497a29cc1e703da2f9a28fd1db24525c8c0c344db89e6044a268c1ed0c162152211c8c914590e96468813d0b5902960f680a4871f4f749db42dd9c8e393a13acebf1d3a0f24754425583da2a22058ccb10775))) (q (ReplayFast.packedGroup 6 0x349cb4b8d2a86471a64092431f852e09a213cc69f106a1dc49118ac504f2304a18cc68f148a027c34385a715425a0c72d4317817a02fc622430b859e2bd216bd61911810a161a489cf05fa189c13ec6cb1956429c17c4279822e2d4416f8407242109661428e7284a30ca4a8a4243813e024c53e8a448453045433d42119b1a5672102d0430f1e090c82641df853e5e520dec3c90225035e19597c3040a09241e291db139e0cac11e81df057206f48aa80210046012410886430caa062c1868229140204047c48fa101ae07b4ac28cc9084a3e92114d381024e130a06bcfa91ee63e247d0800f1f4e34ec10b85bb2622035c21585d90002495c3778fa30f925d5c9348faa8423476c195827903be0ae48aa802114760dba0efc32b03bd08168ed832b10ce1b7c0efcc8504f506f694f94ac831b07b469f4189a0ee18b20bfc9e307de044a029c05305bd05de5dc969e82eb585490c83252091053e22d956280170cb40668341029e06240c2818700164f2c46b4161927e50d41a4945f251e0c94a3782cf2d86452c22393a682b705840af801f0b79038e3059586811304340444075814e130a039cb5d00a20bfc96981f680e30c1cab0406f89761634328868f090e11fc361855700de046413e872480df194421e85c900de01c413e955c80e305f496d406f8066323c036c22923910036037800d03b627749c1881d106e01b2037c07100e6038c41a877d00de0ccc1a9830b125901be03789d701c620d440d877d02ea056c03a86590d9105d603789d701c620d440d87e10efa1d7439489dd037a05dc2d188fd23a62d1203ac07500e605fa037c0e3106a27440ba806f059e59140ef8205031a0b3c8b291eb05f600c4a754205859e591424a87e100e201d436585530a5e14ac4de420184623cf20c6c2cf040a0c8c0bdd1b10d9501be006818d06ba1a640bd964505fe5bbca7e806e83bf169434780d10cca084486386030c4a1e320bdc00d031a0d7434c82d302f653f470480cd2dad05ee006818d06ba1a6417f806f80de01cc79191db1cb105d62d2868f0efa01c4037807306a60d640ba817b2c8a1fd417782e11e463fdc04d91db28e905ee1ac835b06a616940bd800d031a0d7434c807100e62914b9191e505fe3fda0bdc00d06b20d6c1a980450d3205ec0ae82070ec2094417381df0a1e096410082619f2a5c3212cc07100ea01cc86189a32001077e2d2800d03b601d403986252cae439c0ef954321890946006804503b61a6403982510a1e18940ef90b684a301c403a90f7134640120bbc07100ea01bc4cd89dd037a4cfc0bb94c511fa26f445f892d02ae525a126d1c90831063600680ab031a25420bdc7e10efa01c403a824d298a05ea126c77d298a244a0c6c18d106a1d744ee81bd178223f20dec00d0d3201bc039864904a206960f38170831b24b441a877d298905fe2d1864082f74cfc4904175a98a28b20add4c51251055609086912ed9038e00680ab83b601b602286a2801b12944a8806d001a23f2036c06d03ce0922036c06d01470aac124406d80da01bc039824d0ebe464c16f8111112500360068075014602ac0718155116e22e4459853f222e1d843f48785298a2d1445041558156028c2528155136a25049a287270ef65314189892082ab12944a880ab138e15140388075268a06dc393872d233a1e5c202852681c7038c05580a3094a0c4c0ad811702aa1c2c490415b931a33b449b87090fbe4d120aac07100ea01bc38940e38156028c006807100ea22dc457933f0fd21e14a628313114102ae051800d0156038c0aa88b70a8222ba0aac5450a9e2632071c9e5015614242c9855301461a3400680e302aa248c45841559142151449040e393ca00340388075298a1c2c3c1810d0fce281c24a852b02aa22da055c9e501461a34006807100ea1d84071850926c2164c2a980ab0fd2149c45b89210e160556088887c81571d844f2868d26c20034252872f0f0a02aca62807100de22840ba81b11459038e038807501c61c9c8ce877b02aa2794051868d001a5314490832718222724afa95f32afa46548d88c570dc5038e00680e3117d055699f85290936262a071c71b1335028e05189e50d1a00340ae80e3186a0c9cafa95f306a60b3cabe815b0a5e0c6411786e30a8e17d44b940e393ca038c051868d094a152c3b09361123624149a28729145a138c2c240e381460034450815d064e22e407191bf134a1c0c3b040e3894a0034452815d117222bc277885c814701b4051870b02ba044444140a381464d14393877b2989028e28d800d094a01c437f88a5298a1e0c396844d10d501b645f800d93ca1294006806c81170454676406d80da022cb0c406d8116028cb1b815502f61b2cba894e506b601b4069807100e635bc0718e0282f70554045807100e653940bd8fdf00e601c47fc807100e60af47fa835f12a105ee0aa808b014653946b781ad2c6e01b42b8817b13a602349b8417b9b6a1a3403880730d160b847fb415581165394051817b01160554178868d00de01cc36586c7034a19644d18f2305d20b84773868b0b321b0c0be800f1e0204dc4318a2d111a18ec1244155814605ec3b0820705e258dc346806d00de01cc36586c72ea206944d18b1b02aa3c8c17093692682199a0bdd6370d1a05fc0bd86c30ec210cca6b82068147) (q (ReplayFast.packedGroup 6 0x2762d28a4503e602ac41a877103c6488c4978f3d0b4a1a3c04e868a812702ac41a87710b4a29140f18699067e52c43288eaf0d1e44ec049433f808a02ac41a87710b4a29140f19223181a0cfc2b19642867f4dec04ec689058e571201fc5a5015620d43b881db0d3257f45229769067e5124321845908d200fc34482d126d207da01fd4490d82169401f95fd26f65914251809d05fe04742194469948a078c91182d9058e4dec226cc0708250cfebb4844d0b4a29140f1803f0c4a57f405588350ee211541679645067e472499c84a908d246040ab82d90cea2b3c0558835175e2082234c6c12891116601f9769249e0cfe167833f064a0e0222ac0ab106a1dc40f1922308b213d422a4459a4462e945fb8bf517f20b6432786750da9115605588350ee2078c91181db26720b649db8a2d0cde56cc0f19223145a0b7c72e8ac3065a03cc0c294df1bf511361ae924f007d10ce99c91c9280607dc977820f15a110960fa95ef013d107691182df022a28b2049d40316c60bfc04993008827216c3348675242510360af95a902b50f7e3478dc082530bac741400d801a04a21cec00d23c10dee00687fe807f16942d885d9078a57f4312841d03b6188459185cf0d82432c219971b2b16103400094a9221648e485d90cd2152433c990837b0e7a1d143cf88170c3e23fc1ef941707f63ccc01f839c881b169431285cf0d821074ac586211646432c0ed95fd041e472491c90bb03ee43340278f33084a433c20687ad082510962128cd08867169431285cf0d822c8cae5441d8c42189420e8433089a16942ff8b230b9e4dcc36086a921aa562c91c444d8b4a189420e85f70bfd10763128433089a57f488590f908aa43f42fc85a508b20f8459190ed083a432c5b688ff22c20af222cc6250d5a10ccafe910b21f2115487e90ed083a334222ac62507be3a1a226c4330c4a57f42d285fd23be442c22683db0d5a59345919373251626cca2792b717dd113631290fd0b4a17f4afe910b0c4a43e4afe85a5164643b44d9841d256e432c66744338866169452286252bfa17fc59190ed27724dcc94589b3289e3d048e495852f0643e2219c625008a43fc1f08e8687e71694167868f2f2d08762198113043a18cc1f98432843b17c4101860503c6497474184d50d4620ec3a5821d049110ce5f8959b24720af40b881e7209a49747344003816a000c0228a22885354241094407aee63852202c56918010f9e6eb938087af1a943b9439f8fea587411d4393802e4c8a182cc8721c1038e0718d27060a24041a0c2fd06e50c1653c8075171e0c1462a834117ba0af47ea81e71a0a139c5e18ce50726348c284909d23d239ca1c9c58510da1dc42a996fb2afa30c21a0ca7900ea038c69383051a0a139c1a08c31180a0f5c18943418592502c67292d9163a06c408891a505b50c1653c834119ca038c6938075078a2e3c1c98d230c1e152427c92d9192632dc5ee82bd18aa1944a0a8305055609621c9ca7900ea0d0467280e31a4e0f14284909d04ee47a46828d29294e0e7a1a0c0e31a4e12ac8fa8bcb255e054cafd8bdd18aa30c45c792951a55038e03a80e319ca0e5c53c84f30a0a12e219bc4b704910886831822d1c5905de2f782f881c701d40718509171e185c0f68d2b29aa20343bc9223186255f41a9817681c71aac62a80e31a461a9c302807514f22e3c0f6822117ba0c4c5028c3109e23b8465b8f311639038e682807514f2139c4df86a70b620f14a3291e91eba038c65b83931d2d038e2c9856b25ea165a03ac0751a5a044c19b80e319ca5b2c4df845881c70cdc2168d272d9634a45c781ed14f204541a082df0d721dd440480e286830cdc2168d27171e07b453c8bc31a090cde69183371a4e49cc53c8ce509de416c62a43379a4634acb4883410a16470c3538d29066e18145c78c3109e2349465b8a990c1d0d0669586452d22348c672884314f10cde164859b171e24ec682876f0d2e1b6c24a938c84f3202c40a41759a0e30cc673940b151d02de0238dad024101d603a8113016e05841678174816f02dca2f81db0aa609e46918337163a2a5453c433782a6349c53c8b8f01b65f54b278bdd133a339213cc1db016e30c46d58a791a0a13a46138b8f227e2c740f3948517b902de61880b7061a10a469140b7986236ac0ed8d0514f20c3427483e680eb0d0403a8c310226101c6d58279080a027c0f192230ef220fc05b42799b5626fc65b83370c9e027c5ee81e3216223540ed8278880f30c46918407066e027c214c1e324461de441f882d1a09101e65b8d230a9218fc0f1809f080b349ca46824680eb0d0420281a11862105c16481db00ea33942038b1d2dba2e9a203cb51022e3b1203acc31059236b46828d230d2a13844438ba7021a2c74b9f8074880b0d046188113059257f469481db0d2650cc34f810d106a1dc491181e304d234ac67292cd2a590d062038405068225a419381132bfa3e541a982cf063606621a0c341080f101c20bc1db07d1101e20281132c3257f4694869303b61a7c41a8b1d2c1e5a44be488211a4636b45e544058646108404f81e306a60b3c5ee8cb718aa193c2028dab127e02dc41a875d26723f54b538454880b348c2a48d0509c2590a1f4cbdd2f5e349a1c4c04524590d0619381db06a657cc3648223008a196435188351036) (ReplayFast.packedGroup 6 0x4efc196933928be562c15a8209008e027c9db92e9058a060a0b0c0470d1e0b5a04ed3dd0619011e023832d00ca4a3c1a4945f286a0274a12810302c224fc0ff930f032a294204ec287013a011ca2f8349251e0cb4032940702064d640d38c6b061a4f749db82c507f90a1e04e945f008e50d41a4928f065a019452896192832040c0ff8195865a49dc021927f011a491c15a409da86a011c032809d032a58648998209a86a0d241969407020649dc7bd80e51c6d0656348945f065a01944ce8c77061a069c95f8186813b3b24023c09d008e056e0328a8481ef2e442ad409d808e02741a4943512e602dc528832b03fd011e1a48065013a0f1403a86b10d96056c2b580472bc202ac41a860f1041011e02281db0d320cac35188350ee2011c02d89a501ee05c484195d481ef076c0ee40478d96056c2b581ab0aa60d2c02391e506560dc40f1804503b61a8c41a87710d92011c03294cd013a0d7494f884101ee2f1c256836081ef1a6407b8dfb014e144a0adc6c902b60cac10481951c210826a1693f1184a51520cac6c90cc6111a0adc15b0d822944b9886c90d960d2c70895e1008e076c04e806522da0114604819482b71b24365834b03b6019404e84551c2245b40228c090d4620d40ee90831a1a4a12023c065064a0d0c1048047069658545cb81a70819011e1048343064a02740328b9714a20a1c0ad815f0e4600c411a804714f50a1e1048343064a2132104c065041208c41894209864a01946089258813b0274a1a41dd965604b4678409d813a077419581ff251e199a0ffc29904110776b87869903b607749bf889103f240d4335907a83bb0274a1a928f098e0274a53970f034207748e683d083bb29441a4809d00ca24fca2f81a10d322a8c1b886c11d222be204ed70f00ca1a640ee87b3050e517c1c086c103fe294404e96e10b2e480c1b741ff87021b04143802d003a07fcb98805a87030a1c1a4838108ab4f8c1b8438183ba0a1c49f83490f660d2cb87869914a20dc404e85971fc60dbe28a80b12aa50a1e0ee87b306960cac1a4893f088e034ca168c2527fd08c63d9834b068658546dd84472ac9026698782b901310776b8781a100ca1a641ae834928be50d42a98231070253341b789b105f6077427b828686df0194b8783810462517c1a4834b06ba0dba1c0cbc107350dbe0d084f70aa61a64a668c23050f145c07bc1db221e3f7480496f3219203dc61a8a2d05122a5492a4231a8be4a3c032916a813b1ecc1a5848725ea02662b5933080cb08c4a2f856f0ada02640ae869900ca0cac0ed80ab286a20ec32c809d0caa269489393ff2366144c98781211b0e48cc4c4946c813b0d24032832b0462517c2b7856d0132016c9f891a680cb08c4032809928be154c0ae81db015620d43b8836f270202740868287152a243416f436f82ba076c10380452bc224d2118c32d280a517c2b7856d04624c3c97442318132004c5284065868628fc192815d0d320dbc36481db28de0b3c94d8065008a0e04118870522ce1a442898da484af488c606409381262b2c3248aa881270b2404996070c922a92049c04501262acc558935715750266252868f06ba026412b815311aa44ec2e6961908a912b616382d884af129484181db094a1a6412b809903c6548a1b9c699007e062204cc68f013e1944a3484a50d32095c0a991270baa1a142d485a516424a8c25683490d961b2425b925b06e65bd47f2801f0cce02f404c9155192a3c644688a90896f027c32885d50b4a1a1ca0e44ad82ba144a252c15d0d324b4c252809f0a02054c13489550ca25e34b8283e5087e576c05e834912e5129624f95c325a61a3cafc44698d2e3a921c4c1db0711116631a8a44889b076c209441f8d624baa20ec62326f90ff65b286ca87e734dc5f183fd18690d861ad8bb50a8d096e8a685d683d30144afc4195940a48b457e8ab5153a07a44a5409d883e28b2049cabd025a2f3201fc0ab106a1dc434785a501260b3c345809d043a08f401f8459013e078c16f810d0e9a252405588350ee2027c0f182d90cea20dc0ed8361032a2bcc0968ca0807f169412d9657043a08f401f841c84b7024c2d282cf148a078c9bd821d047a0e6c0ed83f304b622c4209425b847a579a10ec0930d1e1694167868b04b608744e6833f867e3cf210ec03f01261694167825b148a078c9bd81db0d320e6c22683f308d2190c10e43f38b4a291434c832905fe0fcc107897088d33c6c209421d843a173a12dc25b08b30694226c03f2cb21076049839b0d32087617f821c84b7069401f8093013a1a3c2d282cf0d1602ac41a87cd0ee2076c04f81e305be043412d96432c9204b48e4933909522524556425b9436252412d421d8d3208741f9433f83e642ba0d2d7cd0125027626a85a5015620d43b8809d095a291204ec03f11b5024e19f86510b4a02ac41a8771012654d49114093867e02744b48bab01261a640d240938126306c05588350ee21072219c64918790cfe05588350ee20cfc04f81e32446303a19fc0ab106a1dc404f81e32446024c01f87cd183630a48c28112813b024c05588350ee20cfc04f81e301390cfe32885a52a6a024c05588350ee202769118bea8127169405588350ee229140f18093013a0b6416f82c7021a4dec5b180ab106a1dc40f1922303b6303422640938126))))) (q (q (q (ReplayFast.packedGroup 6 0x1afc35e81371ad645ec5a441c98d0649920e0c68f0d1a27da0d0c1ed082906362e18d7e82f33a2c8a9910282b3188c0ae824e825b289c7c7410f884a1a3c0388a45043a07cc31890ab2e524d3205bc5a308d1024e286835d19e21aa45bc81ed0126298c05b93dd22f24edc73d8dd30fe23cc41d940b79c5a0884a4484cf28ce3c5482f9061124e067a049cf03147901fe090905f096a3e22029c07f19ee16c402981a10126081c3088397066e2cba049c5b103420e5c0388d37166213ac5d0818d0391014e03880931a6e33dc0388cf91a3a547c0294093850a01fe67b807f00e2351a03fc07f0c0a1a9c26a8207165e045c51b81211afa54bc2dc85b7039101fe03f86b50b6253cc6308d35214606dc3c987f906c60ccc68d86cb09ae3b6203fc20700e202dc3c980931a6e318c5988cf9036e01c40e093e72ba623bc1b18399187e05e40a08333199e01fcafa8ddd2b7a1b0435f843d2afa1b246da81de8127081c087809303da5904424409381262a942d0867505923c244778b4b1bee2cfa087c68d0eea1de48c988090d761d1c33886b3073217040f696d91696248c5b440b78ee220849ef867503da024e4d382da80e302dc10381db015620d43b887cd00e2024c087811707da305a087c0b7007601c4103810f0d5e19b415a410f816e00ec03885b10156095c41a4093816e00ec03885b1015620d410382570d5e560415a407183b60774038812d015620fc3cc8699016e000c628807119da06dc1b18365050620ec40788350ee220cc0ed8287021e33dc1238cf51332168c1568f030d2614f460d922303d60cd4bb081e5042a178c2f2865b06fe0e72038c03b160602dc01d80ab106a1dc40ed8287040e01c40ac824d012620820acc28706a60b3c2b086c92d1625cc0ac941c80e300ec0558833106a0a1c60287710576078c0388599159a2cb42348b108577488c566412d808a04b2143c03f050d0ad635a844c850f00ec05588350ee2093405b803b015620d40ee8257840e20843228a14849b19d4357923305b5077605b81db0076285c0ee41a5986e2082061d6fb049100ee05b80c32c3202ac41a8207007602ac41a87cd03b61b449168673161e56d4515403b840e00ec9f68c14818702dc34c91b300061a64061824d034a14f2126c0b7040e02ac41a87cd0186589412b81db049a48b212bc6b10ce61abc67195b514ed093672b964f0ea9030e05b8207049a095c35a80c284af02ac8c58834849b02dc05588350ee2076c1038969013e078c10486e0818702ac41a81db1042480472b8229174e306a05bc15d016e030c1979419127e093412b86bd0d06069c18b82b506b20a1c06942b5865e24fc46a86c92d1625cca0e829f098e55d409a4257818602dc1979419049a24fc46a8c9f04ae0344143c5691649095e06180b7065e50640ae893f034e0c5c001869901a624541ac82a32da9093649f815d1eba1ecc0d38c44818702dc05588350fc2030cabe83292bea154c0a0824d04ae149415d849919b9095e06180b702ba02ac41a87cd03b601d41f48ce51a0a4614afd8cb6849b02dc061832903b60574a4e824d26d6105cbd7854119e1030e05581db02ba000c061824d050e095c62a42878156076c2a08c5104af0db4124424d979e15045ee40c38186093405588350ee2076c04f81e304ad09360ae8a05015620d41268bab08662082126c0c30ca205745028307015620d43b8922303c62084419963f259a5164bb040c38006108205bc0ab106a057416280b71606030c67240b7858a0ad41268003016e0a1c9b583312afa154c01f80ab10661f5c41a81db02ba54fc09682d70d625c9a16bc075160e311c58c424d800602dc143936b06620d4cb45815d0632093455042c58d7202dc162864919ee593c4ff80ab106a1f3408b8320858b2f3c5eb90f5157d0ad60558835016e0ad435a86b9093a441432690a3179d0ad605b80ab02ba20d45e588210d62105a143c0b700b6078c14395e708990a1e0ae94c284af095c209423f8e760fec09889ee816f011405b4209a4463b1a05bc003034e057450280ab106e076c34c80b7034a0824514815d1a660c62104c69921662c0441540b7834e057450280ab106a1a6405b92012166208205bc2090caa5cc410280b684131a6457186552e6208140d3815d299a24fc0ed823d0d322e14241847f090e4bd42c9862b122a0d6460096f3221e131c81a819321ca03746698338840b1ecc7ae8655127e057475392f5011e4ccca7c41a780060c8a0cbc2cf162d06561eb83a883130d04a2f8189139e17bca1a418985fa0d2417c4127824e144a0b0d043040a08fc799415b83f211ba023c87f0829000e02392d3000501c634c809f0312427a01dc03b09da58fa001c04700e2065400183730ba1000e0d38065008e01c40a98195032e0584a7294cd03b61a642d2928f069250d40ad8973098e0c6405e86311dd614540018112834f011c038815300ca065409081978ca22554522819722450656023807102a64ce40ca926d16c506568e4804700e2194434780651bca07dc027955c81871ac44cf4071808e065404f81e303b64a3c1a49435007e030c02284c70206420c03840c3808e00fc1a4809f12e650d4a2f834901860a8c8e4933922561a24ae092ee832b01940b08a05032a2bacaf38388832b0194023809f02c2) (ReplayFast.packedGroup 6 0x4e34250850b024e0fdc1f7862711c5049e0048127271a142c34496830872476cb64901d07dd049e6d6814b025a130c26086850d1211c43218126825b00240a5812d1b5a2a14afe85e70bda4e2489981f903c205d498983ef0f1242fa0bac14b1b5a2a14afe8171abc2049e0018126829705c40a58009009a0bfc02f831f2bfa06ecafc417189821a1434483b108e104b6096817107e245d48c3805e82e3476c0a5cdbf00bd04b66d6812d029648a463b414b801204b41fb83f1097645d42338439266a01dc026930303fe199c6d48b6726ed04b600484c1288e1a2425196830872476c1f8893d0bf22b42087c009059e586404b962502590406344895f25dd038e1ed948281c347dc30e813481970024705407589f2044a01dc0e3029634b408080cb01c20cbc32993f3047a01d401d83c50c6a043a0a5cd2d019604040228075015620d440d880503b634ac693864528ba2c4c2ce935d196d032e5ee81010296079c065414b801234b469580ab106a206c3b8810105b2488c33c8c31065210ea080ca7900ea038c69684fd163a044408080ab107a1c5c09f81b118a904ce004892282030624070c0031a59035e1489380813b002419382cf2be60804345400b84360922004c00b0d1e1afc35e8009009607e499381d12a050026004814b2f45002600586bf0d22177c35e80090d7e027413d814b0d1e1a340c6409da3b6002a012c3d30225003623392c080171a340b8800b0266027400680250202358c6a98d550502038434781f9047a1764495835d2642486c3b382b2801700246ab800d02ea097400581d1264e00e434781f9047a04cc04e868d1ac6354c6a48d5d01ae4c442158d6b0dde071431987c91abe0f146e485ed1ad905d604e868d02e2009608080251aa104ce347868d02650276347868d013a04ce3168d3b1ad5027604e8132829b14e4124409d813a17c46b54133820202742ec800d1ad617bc6b68d631abe35740e587af0fe6197a080c0091aad02760048d57001a358c34786bd0492086c6a886a1087e35246ae842b03b60872006c009013a00340808d571aca35440e0821b0d1e1a34348894282030034347868d0c26027400486bf0d7a0f6c0808133029a11740ba827b04e6039c0d141c19aa216ec6ae41a38d061afc3658cb529f905d604e868f0d1a1a44038824e829b0f6c00686050d1e19fc346814c82670f6c00686050d1e19fc3468133029b17ec69d413387b604040068005013a002434786830d7e1a3435e86c505460dc402f827b04e6039c0eb814f23d5040600686050d1e19fc3468246801b040400683e51ad50036346868f1ad65efc0808d6b07ba357c6ae809d1aa235940048d57001a1a3c33f868d0266354c69882a5029a085477d414d878a4ef4b52891112fe35846b48489035a47b2099c00d05ce3562080c68f0d1a18cc6b5400d801a35ac1f297b6801b02746a8814d078a04cc08085d90012355c6b58d5b1abe01646ae8379049208546a985ef1ada114c1d687ab0012355c0ba800d1a9d05d60c98d4e829b04cc347868d029a18cc6d2414d86d6044a099cd6b0d1e1a341ee8632820335ac347868d0c59035e00482191aad02766ac80090d1e1a0c35f868d27ba0bfc1ba8ad0803b2b041dd4009803a0024347868d10ce184c6b5401daf6e0026004801d00f600b403b93fd27c5002e346817080131afc348800b0bb6002c04e8d510012002c3468605013a356417f868f01ae052c2e18101026605d40a641018012002c346809d1ab20bfc347814b0b86035c080800b0d1e1a342e182ff034205320bac68d0d2207b45bd8b8916da045424b86cf17410536347868d0d2234546648cf30a9a502c1858c3a82971a4403841338d1a1a4426a943d074504065648d6481af1a3c3468691151e09248db830d03da2b2466b8d64813b1afc34897bb298d002e00486910242420c34686911a9603a4a4f822d2532361a004c00900160274004868d05fe0da40ed80ab10761d2c06b8135003e45f46b5409d8d22002435f86bd0016076c04e812121062d2206bc2a90d06035a04ec0ab10761d2c0ed924306d20aa434186bf0d220274b3381a301af0bec101821f049102760ed8d9124861a3c04e93dd029a04cc6358d991b1607748db400b83b6368a004c14b24860794004800b01ae3562005c68d0d2233ec54792430d061afc1b481c105f604042ef812103be002c6a782211a9a1a3454781150d221a0409d8a651aca144ca428567197205d2080c68d0d2233ec54781150d7e35ec6ba813b1176361c418915526122ecc289810116be360c6c2842b04390706346869119f62a3c08a86bf0d020bac0d181ab02660c74b338537188204840e08b1f1aee050c0ba414b8d1a0794347814b0b860724069928f0585052e0f281eb0392034c3468a8f0d22093426a814b074507263468295056e0bfc0e4424d8d1a079434786bf0d22034c126924127ba4ac49db94c71402352a126c68f0d1a1a446cc8d971a76144c1db8ae52b4d07ae00481e58d1a1a3c05e80bb017e03a4072824d057207940f5824f8b8635420f5c6bd03d50936074892a848f17fc69d42218d1e1a3461d81ed169d07063468b3280131a3c33f868d24ee49f415f81c1001234ea10ec68d19a107ae230830c83cb1a3c9f8930f03f1077e3478d4d1a9e3544bc488ba83bb)) (q (ReplayFast.packedGroup 6 0x2542c480990d560b0a04cc0950132031406785690726165204cc50d0226162404c802f00ce0eec077848d032903be00d82c28133162406980992485025604a827101de04c43638c03168e025413880ef0262164c5de82c52e8e2e1424641318ad61012077c131091203bc353809504e202f405d80bf22a2164c1488c0512e609843174291855a0ac436282e709b20a42158c6c90bce17bc02e82fa855b057416882e105625262098c59701df0ab417b82ad0a1202fc05d809504e20574077858d0d961d0426281310d4a0c1a098c1210d8e00ec354873b194611dc2f382ef00ba04c2183c6a905ce161a156c509017a0254138815d060e05d4156430782ba14340348023012a519c05d8a31003e057c28484a9017a1b04afa824c812714240498c5085f3436c1e790d685ef121c69042ef93fa27e44f8852313dd0b5e0908909123e27f44fc89f1062227ba162c0d3258a586a07acddf01ea376215ac5092105025604a850d29122d1c15a808f170a5d1c2ca856901a60b1448a82a30b0d0b163528ea72a3209f215ac0950a1a522415985950ad2044c0ca94a71eba044c0ca94a704020ad470086a50be211ba15ac6670bda26c42c342b38a1a16340738bdf091905e62868ea7022618bca5383a8812b2d1c2c9856b0ad205e405e8ea7168e164c2b4856b02f202f404a8c010fa2074c04888d50d4e18bc2cb83dd055f09a415a4227949629ac2918a6c83530c9c608417981a6039c2cb40c785ba23441a3923d079215da04acb470b2615a42b5815d23b6165c1fa80e71802034c15983c5044e05d424680951672031c753815d299a0f1435391510d5647c4162812905d205e416b82af035209241af8a2f11a10abe1d284df055e228c51742d78df20922162c3c523e20ad215dc191031e37820d4c3c51cda06a46e842b58dae10c2159c5930ad615a42cb80e701a605741fa86a723b61a642b981130c525b2424183dd122a1c8413482a3049223445df84ff0b6a16b408b89f28113488c91281e3011107a60ae803a801300240f441978012065a156c009073d0a960049136852f00242d9429180121b8a143c00918ad0a160048a9e8507002430a427380123cb2134c009193d0976004830e84af0024951424f801251fa126c0091ea9091e00490d28443002489d405d8012017210fc00905dd08760048b3c8407002485f420180121e320ffc00923cd07ae004916683cb0024a0041df80125daa0eec0092edd0766004972483ab0024bbb41cb8012337a0e4c00919a9071600496ec83470024b41418d801259e20c0c00916cd05d6004936082e300248b4412d801251a2093c00925fd040600493ac814f002495f409b80120752032c0090d85010e004868a80270194021809b0026283402f401381360194021805f0a165b2405380130136010c032805f271a128c34497d916ba021c242847d214e54642a3409b8086026a053c043014e026e93982ff0135029e03280130906010c242847d00be5f649c6850b023a455424a805f00762a643538605014e1b040c09731087a54641fc969f0d96154c0d58101049228b48db834f060504060fc82bd085e101c5c88ad524f2138c38640a780121b0cb6f84350d365e3a021c0650026120c85680a7008612f42619397024e5864196851f0201049e31e810183f231dca2f800303562a3c2e1842e8087040400984851eb2049c004849f1eb2004c1f280a700ca12140ec81f9286a010c12496f511e9049ea1a8c731c21040603280a7002642b4241817081c707e447a8248814f004c07180a72b86013c65d83e50e49038e78f83e52f19029e03281f726720b440e78ad0813757f4009846d07ca12f40dd8f1e80cb004c241847d090a006c03293090a160f6c1f282ff08da312c04d80a71a763a1a053c47b01c61804a2b409b8caa5cc417f8c4b08da323c04d847b01c6040404a80a7006d040623d82ff08da4c5c3008271108255bc26040e390724bda04dc2ff1a7629fc8144065a72e01949898f8e80cb1bec59c401b8012449a009c0130caa10fc8ed801b183e038c28583f10c5a4b4c00480130036195421f91db183e142c07183f10c5a11d404a89c32e623e5465980f91e7a323c0808a8080370194afe80130caa10fc04a91cf2e62270c64781011672142c8ed917508320fc406880cf08c6038400d84bb013604b4093917f05fd006e26095c7003504b600484bb16ba08ec09382ff06563f94959412780120bdc2f5934c80cb00240098655087e023c04a9731239e127c506970308162d9c01b806505fe029ea8c8ba880cb0cac4d240138012049c506812d2bfa017c1da9381272e029c26a8dad1eb22cdca2f834b0ade0194009943511820d242a9926101a605d4024804d29d2170caf080ef05520fcc4328b3282eb0024bb692ef0bea0bea096c009025a049c50693811eb205d432897151b7e41dc14b804d020252dc31a917306ce50720bac009024e2834316805f2702004ca1a8c8f0f7224f42af412d9d5e049e004818d02ea04b409395fd0ca236fc8c38c1f0832034406780e103464f4c0e284c1162a26541b382fe838b013c25d81c1801257e20d1c6511b6641dc134863519310636093814b8ca221e2093c12d024e052a0bac12d024e476c6df814ba86a017a096d7d9271a1284096804923b64554ab58438825b) (q (ReplayFast.packedGroup 6 0x14340898509000a065496a92cf006a00cc011954d00a2060c03f80c903ee100203fc0190a12007428680930022044c0ca92cf2a9a4b5404680050d4a188c6e981f900fd024e00e85690ad600642868067012616247f1409380321434a44800501721a948bc867d012601ac0348161018302f4010823480ff1b3403f4093803202e435280190a1a522400881130a120014034946721e6007c0498a0a817300642869489011a00742b480110226142426a800502ba1aa436f80c1017201a4a33801f0046014420881831df2282c4ef8aae8183006428684ce817302e406083d5078e3d3c83882450609030617c80c1079e3d24122906c817302e407183cb21b241ac1228f4681c7438c83c82451ea502e67a690dd048a41ba049c05103050236049808d017a006428480110a1a513407186c10ca202e40bc40e3803200442868113086e10fc8ae9489032902ce085933c811b00642848011289a00742b4856b02ba034c049808d08723c34aa6915a8127024c07180190d4a00742b480110a1a142400280b303f2048471686cd1ba5038e04980190a1200742b480110a1a044c00280b3019307e409080f528da03bc36686171c7502ce0ae806928861642049c65100320074008850d022600146df94db24064b540ca401d8b2a004600c8509000a05742c686cb0d8e024c00e8d71024255340b391570022076405981c500864edc63f812305c20bb401c8db71cd2396423c962b0dd902ce00c858d0d96057400e85092a9a455c00286c70126117434380b30192179c0f580e2819300642c680c78d8e117465140b38d0e5914651401182ba007400c85092a9a455c090858d0d8e1174ba886cb0a1a00141ab832904a2501c00892f5062a010c65185a50cad01de3608010803b007400c858d2ea21b2c03b80b300321634363845d003a001436580930a1a05741598be52afa060c0b28a2128ea1a941739199168102ce00c858d003a5d4436580c700ef02cc03b8b848167060c059807925e9031e00c858d0d8e117400e80050d96024c286815d05662f94246818b03061d0419484a72672226200ec0050032163436586c70126142400e86a9018e03241d9824905ce21fa064c0190a12420c00c858d019255f405740c982ba006428484d500761ddc3e9885914c5031e9848018803b006428486a50039024e1a48da6803b4c241494019a2a21a9c06380190252529a00cc0c70492001435582bd22a224fc049801d0d4e057401d86292d9218dc56d868905a60b4417182e505c20b3c9d78023097a522c11c88d10b6a46dc516834f1bfe298c1d08018818f092400286ab057a24fc049801d0d4e057401d86990ae605fc06381130c525b2424184890902032413481d325022efc11384fe82531ecc2f681ef04010326853820d28d5031e8a886a7018e04a417382e305625072060d069048a3d12049d1e90d4d01460ae94b5094e2d4c0af401d8b2e001435381f90b9a545435391f3000a1aac0fc82bd085a044c8e4827725f209bc00e85cd2672500c0ae85930ad615a493c81352f22024c208848d017a4f4c16e82812a1a199c13a809500a208748ab834f09ce2ce47108e630fde05f415d82411d5a05d47a88e96812b247c1a7409382ba557200ec00503f210b413b815d009e52240e094a702fe4e2c073936b0aae130c3a64005812a029c04a800522a21a9c0ac93dd01821b1c36481ad02ba024c9f8801d05ce4bf42a98569158204d48ad93170192403c14e82a681934f7456086050076068c02884c30952011c0af80c8834707f404d84d90c5d05d622784531d3d05660608095012623540ae865302ea533400286a703ea1b2400e915105d22ce409085c51da90306049801d012a0014353815d018209dc216865311aa07cc0fa85c902ea533422e91510cce02f4246843d23f2068c1ef82e5123e3b52060c1590d8a024c2b58553000a1a9c04a86590c0a05749f88ac10dd60734089862f1c22121c11f824902ba0302064c4bd05ad03069ee815f15824fc401d80c10192419424a825c847f0cbc8c6806516de097c2df40c983c600ec0af88b10182419402886f5240203249008d3d187a171c66640c98192331c4408c0e81930ffc06440c195e62cac58880c1165d07360ac856b012a0014353809315821bac9f8815d2d92403c3b681cd00a20aba0e6c093012a00140ac84832d9215ac9ee8135003a057401d85f3123e011c1778c05145a0e845314159800a164a04cce070a423a4a049c093000a025435380991582182400686c681df137c4c0409984ee10b4a534093803a00140bf401d812a001435391f30b2d001604a850d0dbe00742c686c708ba00140ac8ca2800b142404a801d014e011c090815d0a1a1634363845d022600143528099091a03b44b680932afa53344848aef1cf5026600e86552e622e12023c32f298d001615a85090242377c002801d0b1a1b2c2868509170a1aa41738121000a597c1c98046803b143404c94a7039a02542868099294e1ecc00e40998a1a098204ac095013203a407680e501de143411f865515da098211fc0ef0a12143404a809901ca03b407480bf01760a448ae83bb25ba00ccaa68a310a1a044c284815d02be0ab4352823e855b420c07a429181de14340898095013203b4074819484c3065408940ef812a026407685968133) (ReplayFast.packedGroup 6 0x8c4258422b800a08aa11ace61022508be15081dc844f0b4c13942098b6229220aec20902ba00ec2a28102844b004c08986510bae23140398472841b220407742098206152c04f4205a6121a9a0fdd4a70a2205fa0fbd1db00d6519c05d8e5e83eb0eac08941f1986a2e4431f40939776277c5e4407180e2089404941db8eca30d2001c0031a81074e0018a8e839b000c36941a9800631a20d3c0031a89069600194e88347000ca6541a180063a3a0ccc003247106560018e5082fb000c500417980063e0a0bac003075d05c600195ba82cb000cb06415f800653da0acc00313cd05460018502829f000c68f412980062ffa092c00318c9042e0018cd08207000c59940ef8006351a071c0030c3502ae0018bd0813f000c69c409d8006310204bc0031839024e0018b4e80e3000c5a1405b80065cca02cc11527cd01461a986c9127e057416794950352066488f81eb12e501160018bf0807f127c01d402f802618c4b2b400380e200fc017805100061a6402f80ef065e01144b2809302ba00ec06580ab106e20cc02c8097257a3a9c6058cc51952330c04e404580b234ba01fc02f00a201646978071005e1a64001805f008a03bc055883503b609240ae8125007e004c32a91bf0c66016c22285690d8d016e0ae805b040a24fc069891505320a8c32c829f013e09c477286f7170a3af204fc26d29121e4202dc0bf011e121c772403f80b2480430c81a4805f01c404f805b03c604a4071802f02ba040a017c07101c600fc04f805b03c6014405588350ee2000c34c802f0ab5040e01d86b100e202ac41a87710d32024c1049223158e2082071c12900e2027c02d81e31d5e011405588350ee256b4458803b0d62579c9a3405b8d32042c02d409f80e2027c1218f5908b1027e03880030d3200fc46a82ff03760226ae081c080a302ac41a877100e2000c34c80e3011200fc081809f03c600bc104809f03c601c4055883703b6107c1be803a805f07cc1678327005e0142044c0e3029e02240388045015620d425581db00b2006461c81a5174e4802044c0ab106a1df43b880590a9214fc01d9625198e022461c414f80b22cac02c8071008a02ac41e87fd0956076c0a797351a26006434a8555187203d476e414f8006016462e40e380061a6402f80ab106e01c4094809f2bce3abc071412980e2000c081410b8ca2004c9f241038026194434c91a117b6076c01f863126cd016602c864b291a092207ac10d01b74e0401d405980b2036c02d81db0156078c41a88050db9036e07a810300e2016406d834d1899040e06d869906ba049407ac0f500b201c40558835106632bc666869516fd03d602c8c0e812f02ec18b405980b2069c06d40598206044c05588330fae20d440d8771100a076c06d823d012e04a435c838d1296078c0f880f50b3a167c085814f27020f9cb048045021a0fe416d866f059a1d4c02a805909a6245a0a7c10b01ea02ac41a88050206044ca318c1a821702ac41a80970ee24894086938100e103d609481db0d72252c05588352faa1adc3be877101b603d408580ab106a1dc461e9225021a4e0404b40f5811203d2094c14f0252346a0a7c0ab284220d2094c129015620d43e681030226542c27280970d6a3b5c5874129815620d409488210c8a30f2094c0ab106a1dc491181ed0b6252f49f64097812e02ac41a877101b606849114097825207b403880db015620d404b8a05029e2d2c3228388829f00ec2a28a928253076c0558835100a535461e40978caa025c09494472ab904a604b832f0caa043494281e3276600d4aae410b96ee428c5524103802602ac41a80db0caa040c04b810b273a043494281e30fa208bc094949706a21182094c15715d1042e06d8013020602ac41a877d0ee2022440d880503b628b41e6810b250a045460c410b815620d440d81db01b6040c3be8771011220141e680f48207004c84180ab106a4a140f6841501b503d60f68b4a81df4fc44ea40e3883e00ea06dc0db015620d440281db1a1a53545f640d78a6a00ea05ccdf30075027634a8dda804f4b4c013408d854a4e1a013d2e9056e0ae4a12832d02e209ac0c380270b2e053c2c94027804e0ae415b832d02e209ac0c3808d00760504133829b01961354283830d1a8233ec6a3919f19a10236a12815112b2446c2978594804f023401382fd065a4ec4046809d06ea029c3198586813b02341358220804f009c1358170811b0cb40658187092602341969205030e31b4a1284510ea25c8c207930f02060d1412e824c811b0014065832d050a0c349d886130c6623ec74d401d822e1d9200cc01d003233c419389a50172044c04e86af2402331c06b8d4103b6023206bcd2f26b63174acf8a8881931954032409d800a027205ccc0523860272046c08d1a2502766a0809380060492046c6af1a5e15249a940198032194c167807f180a1074b22407f80e233ea028c31b139a02741a98635033100be4e680d70139007669e8cf7003330144e682cf067e5912008c5eb0085001600c850d022600440498195005e024c00c801d0a1a001496780350046014435481f70b0e4c2c17386c880a3006400e850d259e008c01a92d5005e024c00286a50c4617c40fd846e805f024c00e801100321434089819500a200bc96740518b1200742b5856901a6039404980190022)))) (q (q (ReplayFast.packedGroup 6 0x432c12480ef041645e414f40ef800637ac11c86c70d920ee40d640eba8ce3a0203ac4db00ea33b206bce81204e035c87d813b027a3f648fd8fa681af000c06b83eb0d51035ea33806900d63e9c00f80bb026a09d2050c00301d6035c7d380a122a103ae04e834f20e5035e00181212a9a2354065832f0bbe43ac072850d2d96163c96b817e8143000c28680d70142434206bc09d049215cc80f8e81291201a40358f3f204e007c01c80bb02de1ccc09a81911fb1028604e8003021a144415e80d72106235405040d7a73a0ad2064c1b91c3d017e02f8e868187000c26a94a303e90066a3380da800b09240018019000a33b200cc0c3013a31440db80190f261fe41b183330ae6337453184dd2c9646f200cc09d0ee2420c781922505be306c0f680188187027462881b706ca1e5438a809d18a206dc2b98cdd2106298c26e813e816f0274781406f813a420c03740ab899641f2050c0e521d5027e0028002813b06240014099ac3e122a03fc2671d4101ce141807300fe0a4c706407f82260262039ceb502263a62038c0030b0634bc68581ed178501be53f8de680bf000c30286a880b70454114816a808b232c815903101d640b2017c0030d5615e2013c3c302fd006ea328003804e056404f801b00b6000c85880452f9e11d49f78f3d014e12f40378dbe804f016c01380130089009e2b9801b0006016c0228db32f9e3cf4b1a4003805e0114001805b007e12f4009851703d2000e0b28045004e055c00d805b0ca2004c0a781030006069c767805f04c21814bc688c503a601cc0d890248007016c00d86510026000c4aa819902962f6c15e8235033a10f422b80a880bf016c00d865100263b3c318807e804f009c04e853f02ba006c02d8045271e078c911876f029e027c16486b10936011400d865102ba4e7c6d98ea7034e543c0774027808a027435882c90036016c8d593cf0c7d006e013801b01960112017c0030249009e0ae802702be06944159193013a05d491240279896000c17f401b80be000e02d802f008a004c00d8071000658640138b972c2a46c4b1a40718b4a054c3288b6327f60552001c04500b6006ca7280ef002607e40a686130c66412c03880ef008a016c00180130c26220404e4097807e087406d4089807e4452040c03f01ad01fe02d8119044900be03f805b008a1944017801309f61a1404491a080ff01fc0ae8d3b0006092469280ee80ff34ec00181570492083404e405b829e01fc02d8513040e3b7c0e980810242074c0408115013e040c0d98f7e8103502c0ab809c80b707a414881e90d6201140e98081090616542b4805b0196586404b8aa1029602a204bc00303420b2c41580ab2872025a02dc0450102120c2ca855303d21ac40be805b003608240e68027808a04b41188651004d016e0be80450102120c2ca85531dbe074c02d807f008a07a435888c707f22a840d0804080b7011424185950aa607a40b88133019205e47618097025206c402d4081808a14542c985970aa615ac2438131014205f405b83530ac2020416795bd29be507205bc1ab03d102860e980450196586403f940b0139016ea0987d50e3204fa028c16300750116022857300a21acc02d810b03520b24a29882b108a078c3e780a100fe053c8d981b52306000c1c8862101de02dc0d340a1814201142b980510352016c35982c901ea46aa050c0450ae601440d4805b0d6621148ce810b04e60ffc0774045829e042c04f81e90a860144359805b22be028402280c300a1028604f81e900a2042c05088d501de000c1ff810f244a1dd43b7881f233a18e4b3a8de8821f027c05080ef11aa000c2ce805b03d2126c02882c902160564359810d1462074c08a807f1d4e069c69d869723ae17cc11940a1813e07a4085854300a2016c0ba93e681031ecc70880d306aa1b22028c051013a042c1cd8157021e0af402282490206079c129808101423652087c2a9131e0662028c09d1782043c0ae805b055e01446ee81412ba6040c0ca8172855f043c0ba42adad164c12153c255049106b60d6930480230bb400842a1a9720eea14fc25520c50a76737926285371a1c2fe846727990a6632a846085273aac2908eb4850b40cc81785211fcd020604082bd033235cc1294221a5de010a0abd619021f043c19495f502ae05041a98221000603bc2ce82852af9043e32a810e850b1b242a9865905090a462a0807e850b51e408542218ca60ca403241a381f65d6a013c1a3003634ec0d38003004e068411041a38006068c12481a7004e1342110c59b2dca0112104c0270c8604b40d5c103013a47040a740e58412290a013c0270356420a013c10d18da009c07292e8804f0d24013832d06e20afcb9c8220835706aca2f42839d8222a470741ab850606ac0704283821a57740e984c30b1a0a14260868905060a4437e82931c3203ac70d4293826e37bc0758df085230a1408695dd291231b40ba4285821a17ca13acfd9026e409a066c6cb2d1625cc066930484e7027c88b814e84df00fc25f426d88b64c120a8c3c502a1038e1e280e282270f5408942678796044a130c3a70225097e28d84a884bb146c8e3403b8a7600ea128c53300750936296803a848b15bc01d42438ada00ea120c52f0075055e0ab803a847f06ac02e40158886005211cc6270b5501ee03d82c48463) (q (ReplayFast.packedGroup 6 0x1ce8ae81010402010c96780c5019e020456981a300e5001e009809f0a22001a025c2e303fd001e124800b0026519c026809f029607340bf85e9038a17c41c7804b1d2a039471a8e4d042a39c40038088809b004c00580b928ce01340bf40b98142002c00980dd01724b541df939128ce00cc01183850706048c1e081570102033c12e807281730284a3380dd00ff3a5403f8eb6814b05fc25e84650d120802044d46718fe3a5421f80e4809b4a24aa683be809701d475940138492002c081804b002602246fa804d1c3d022605080f905ca47dca6f925b019e383405c8293049e4b82026c13f09560134052808908ca119c36340a5827e04941fb4089a6260f0a026ceb302763a8426481510fb21c1c097404b820604fc005804b243a48a42cb80bf009a077c01f9305029e328a026c04d0016040c8fd813f0f12338417d8333243a476c05f8597009248a48bd80130096046498d803502963f84044911507c65c8c98292e129365e3c14282232f42108c05282091f91046609f8b388207013400581031c9a012c1c7954d1c6a03ac10a8e71014206ac09280dd004d040e026800b00960e3c8ed917b02424e1c07d978f013e0324197827a819302848bd838f0206032405284dd02e203ac104811901ba40820b8c0a120f2037483a40a583a6029482a41038c0a162c0758102819306dc8db9054809b002c050804d243a02f406493872a7603fc07e82e7042607ac36440c98142002c026921d017e02f4914813f0b2e0b9c06481dd007e4c14365415d841246da064c00b027e1e24024820f26350136005804d027e3acc02580a12f1238d41758df51c3e04ec12a404d80960134102815d052a5e2471a820f0242032410681b102e10836092975707e105c60928eb72f1238d474a83f10b760832064cb91236e03240b8420d865e032c032910b02d600a45ec8cc4840b0a54a9d821280070814001409d8f76000a04ac09d0129082604e8ad483eb10b400141ed813a28d20f4c2590005074e04e927883a3182400141cf8472000a0e6c2770005072e31b800283875b2400141bf8802000a0dbc09d069d06d604e855c820b041400141b3813a42f20d8c09d254106b604e90ba8357027491541a9813a49120d3c09d143d069604e8de283430274921419d813a4a4a0ccc09d1915065686580028313027462d417d813a2fea0bcc22b000505d604e91b882e7027445a4171813a22120b7c861000505ae04e917682cb421c0014163813a28ca0afd1510005001e04e800682bb5b2c0014159acee000a0abd5bf00050556354800282a7027497b414fa386000a0a6c09d0661052e3538002827f142c001413d813a314209cc09d15b104ce04e82c28263027451c41298c46000a092c627000503d604e82bc81d318a400140dd8d4a000a06cc09d1669034604e8bfc809b000c02597891c6a39c410d8eb70c4e046415280030c4e4f6c138804d2a765534214404b800618a493980d101b2073c90f925d0ca63adc257804a81b3027400180d91d6e38d410d8e71052a0af495094dd08ee3b3206cd21d017a4e1ca9d80ff01fa4202068c0030c520344075903f20f238d410c80f481a3000c04e92730c52034415e9339270e0372068c00301b20cbc939862901a2177c06eceb71c9a086473840d1a2f6034206cc00324e60482068c00304ca0cbc06c80d1071d03660019273298d034628583f68097512402583f080af09ac032404b87860344109400b800604a400580e90c520a2c06c93f115824f746ec83e303963ed47d980dd0f5224447dd8b811f6e015c372874f009503760018129001603a431486271bb22b049ee93f103961b9c02b8fb72c6e36d4651405782723e746ec8fb3024a08f499291468097000c09c8f9d001603a431381291d1a3e4c14086291bb2012c0fe81c3024a08f40e88f9924920c047be80dd1f660f8c7da8ac127ba4fc40e5828b0f4e24447dd81471b6a3d947db818f0896015a094c09d025204cc7ce41298492000c1548f8b024a002c0748627042a37647c993db23b609c2092c09d0006002c0748629057a3e7485e81f91a1a3e2a08cc09d03da42f2074c09d01d23ef415e812481d33ef4092809d0006002c0748f5d2d964a847be81bf0227027453f4091865e032c0c5806501224e8a074c09d02263ef408c8f9d01d216248dc81310491044e0948fbd01420bac17494df1f263eb43648f6502724dbc7ce8f9902261cfa09cc09d026716248dc8dd882631bf434e412d85d21b2a094c09d1f7a48ac092411982323ef2092cf9d02330924089c21904363e4c6ec925d1f15036600197d900173764034800302263e740058fbd05163ecc6ec9489001e06f47da833b1f26008c0258f8b25f60362005c00b1f3a044e4338dd88017002c7c586df1bb103a604e80e90b4a2c8c15e40e99bb2027408980e9057a48ac3298b230bae1a1c025818d2a39044e04e8dd904b6194c15e410f800a27c2085c09d18a5040e10c903e81af3f0406b903081d703ac852821b1c9a03d68bd858a81d7085c10a8eb722f6438a06bc13902763df2050c00301421aa48a883eb1d010286001915101ea03ac06b80a081eb1444075c00301d63e9c06b850901ea529c877820b29123cfc813816f020613040c194b51021040e04e929304c227ea07ac0030a1203ac06b80db0d52) (ReplayFast.packedGroup 6 0x1ddc0578581013e081c09e8b0f0139006604f8207150633b407b94092b69000e0008033001211ac04f813f040e135400c82e7009a5a2c36486cb0d0a0a8c2a9800302f25cb40a3818301ce123c06991410056091435895e1242a07c2001c009027e027c089800101ba000c8418dca806716240a9401980020374001809f027e092447a88f903c60064089800101ba092447a800302f25cb4019968b006a060ca6f82fb298e011c36088f6806b027c073804f091e032c0e040338002026c0f1833305c20ba40219199145a209c0a08183009e02cc0fe4019800623e404f86850d1204141b0805d23322654516833306b2209c0a080152e5a060c97280e7091e092c5ef4015813e044a004c0010492037404f8511003200542458199228a038400480db288e1304462801104da4b1c34282e70d8e17fc47a845d03f2124411e80cb011e22f2004c001013e066424585110492037425d804d11ea23e4004855903be032c96380a50186392413081ec802b000400c809f0a22092406e803122ba529c7ae80510776080401a803306ee12841c282e105c6015c0868403000e01b443b80f5034206c411e8011033600f400a8e331c96085c75840578062529c02882a08033000404f85110492037400c806b10ce1b7c0fb80bb00220b9c089857480a3198c23286c68023027c008404d80020b9c14386c8800b048411e9083009a001407a80a3049201440fc85391f0d014611e81f51ba25224034806b0dbe03045dd4005800a01348418121014608f407a81891ee1001611e908304920134155812101ea36044ff800503ce08f49fa9188809b04c4124908303ce0b7c3bb87d3027a042ca258138806f04841248a2d0b5a51b44409232806300040bf80dd04fd00ae0749656804700040bf80dd07e100060af809f02aa000409f80e90046013401b80cb00dd008e0118155000204940af83eb027e00ac0569475006231fa015c02302aa0004092815f04fa0d641ad83eb026a0224124402382aa0004092815f04fa0d4c199813f013e081c26a8023005600dc02881b906c61e4c02b87cd10421acc33995b51835015e000815501d24802028c001049200dc04f815f027e081c0388cec806f0554000812502be09f41a980e9027e28b453186b32992027c103860509aa47bc050402b8262057c000813f027a042c0aa812504fa0d4c04f820728160342011c155000204940af827d07ca10e4011822f06b20d6c07483eb053203d40ad4023ac6e0554000815f024a04fc34283870062097c1268ca2804306ac2634011855a1b2a000c1550022000413e86cb02ee1b22008c09502be01e403e816f00ce3814040400186b60254015813506a6027c05680110046082c010848b191e000404b94b320ee2c140a64001813e0254008802304160d6c0aa80010d1200fc1ca826d0d8d008e04a8155294e073c2508000804302540088359013e082c24580cb0042015c04b4021812a00441ad802b026a057c0ca800121e20132008c09f03ee0082000c195012a0d6c0158155013e00440008023039e0a747089369016100061ad8095005604d40568043058e05540088181032a0d4c199809f006e01a40fe80010916464464794470812032cb15810d2a32095c05c804d01ce0584b4780d8800300ac1a9809502aa027c10580ef22ba036c000805080570254015801f0066128c11080ad25a21302056c1551996117a04ac09f012900c601881c92c7a089a050c6771511013607a80ac800304a410585e90be202840ef821f009a032c17980012c55030e085819d02c62c22044c031042606c4044405f8b62082450140579b6618d49c7896927a647240dd920d2f310156a7d860680a7014c543400181ea0cbc11e80a100be37b470b80550322037c1058e7b0be217b40008e8908920a3c1bd86e52622015c6db40b983f22e4471640b1804202fc05880bf02be04fca2383bb0226030a058c02102be04fc20188410776082c06181992c5605ca010c15f027e5224a33806b00d24c2400c80bb017e007c01180a12eb61cec01080a9087102b60fc91b7036e4132052c5a50252595a04bc62f02a90256288815e811358ac47f80e927b901fe0dc813c80e704240838042805b1624099400ba752002a010cb27015a2bca009ce6b00e607a2005c00b002600d41ec4013804200c40168123001618bc04f80bb026a232c124801301da039c245841b00fe025479b8fd7204204ac7cf407f83e609c40eb88d0805b027c0058035006200b4052862f1e3e025c052800b0c5e02fc3288035077a05fc05480988097092451681b70605002e03f800b0caa012c09481f900fe002c32a80bd011208dc0f0408980fe002c04486c1005a00c40108da9006a0b549718043035e05ea005c089001605fc24581810d1200c410788c305f50226044809f014b002c2e5408980fe012c094865506a602f411b8e7e80ff004c04f848b006a02fc0168031004236a4009848725de012c02180e70176017403f825f0246171404c8251051901fe07380bf006a00fc054843c80e706f4736404d81ea11ba025c0bf006a0eec23d401382fe002e05f8e40800f004c0058007009601340a5946702fe17b405286c68097028400980070016519c02680dd097601fc03981810d0e03f40259601053602c40368e3501d60922036c06d0de5))) (q (ReplayFast.packedGroup 6 0x3de200bc00100260ba4001809f001a001448f814b045a476c17081cb02262c9c58880d709c640b4815819f1e1d00160068003000a130c08740058002005c001814b045a476c00982e10396004451682e906660034255800513fe00740b681170282003c7ab8f0711b2453c16040178026004451682c906660034001801703c60b643b7877b13fe0c24137800100260ccc0088a2d0592005c0f182d90ede1dec4ff83090eee1f4c019814105c2072c1ac835b0006027c103810f0036045c01d8495096629040bf815900424fc4972401b800201f400996372a320b84127809f040e004451682c9002e078c16c81cb0006052c0bf80211856006c65185c91b6a010a010c0030296027c00f80e90915005e000801305c2072c124835905d2027c0118003005e054c0bf4013ad161b249b78013002e009c001814b004203a404f8973017a154403581fa804f1b2c00680230006496c4294021801a000c04f8021019a09ba010c973017a1b2401095390006052c00886cb0026005ca5d809f001a008c3028207004e09a4014891f049228b45158e5700a600dc44081e328da5292014d1db256209c2013c005013e003401180f503f2282c0da8f711eb63db47b78f750a323daa00fc011145a1acca64915e802f008c169824705f5004eb4580230d0e0d8417d818d0a8e007c13480030296027c074806912e615440bf40118046000c0a582cf06a60414b4586c905f61a140f2936f028900360068003002205641c781c32a9a54ec01185af011a0a940828c7f0882004c13881ab0b12054c0134013800600440ac800d0386008c12495e12a7655342d78105013e081c086860d0a725292008c00d2a9a048404f80230006052c3029467002200c40cc848b0026032c14b81b700ea05a2008c0030296073c56d400d8046000c0a5809f002205e408e811b00521a24250803f06c200b412e86c7001a005c0a7866300d200c405480770131005e65180c700550046001810d0046004400b84bd0d0a1a2401f81050a8e28b41998765028627fa00bc003002d00460018011002f007c59c40118492021c201809f0006008c0a5811f24da012425e8689007e0d84008802d25021b1c00b800d02fd00b6982826d03a200ae05f921d02fd00a600184bc80470004001814b05ce1b2415185ef12e5005600184c2802300041748c5f002100262c481b10305000e000824901ba027c004813f0006005407a802d02f200d40fc933923924edc01186c10ca203cc1f884cd15b6011c00081f902ca500c328809f01ba04fc07a802d26724edc3608185296a384406a85d903c600a43658333005500a600080dd027e4ce49db80f5013e00b4079887f030a07e48e4851d0b62078c0b38207028e070401c804f120e015409f8029010a1ba44098041022a02da020c00101ba038c73b402b8d82015cb339199028200ca011c1f90b9e00ac34281d5004500d6000809f01ba0924004813f002a03d401681790006135401a83e1009a15d402b85d7008204b40ae805102e240fc10c905480a3027c07a85750bae05748ed816700c241447898fc72f8e0142030c1d300c641c40558fca80a341447c38f1320a63f1c82c921d0856132c2bd91bb194d010600080dd001204fc04f8249002a03d40168003006a015c2eb817907c201342ba91db02ce081c02086850b321a1c1b0853900a203248fd921d270e0bec05f91bb01e203ec0ec86c5260a579c03080b51b3655c40d3406180c2063c0a4871f0f56018c8289053136e4172031c219207a3c440cf903a80c33fac10c8fec80a3000406e8f0d03060504a6f82f105f60ccc0ec80510125015e8ed86c1176501462ba87f700a200ca020c00101ba09240048003002a03d401a813f013e00b40bc83e1009a15d48ed87890bfe08fc2e9853900823c340c194b505e2051c03987f70716097434e82210486018c03d809300a304dc7e382191f8901063c48040809b00048ed8789009a0b9c34286cb028e060c020d53b2a9a080a01ac3f1008e21da016c121000a06d45058f811ee200d410d8f6a802b005460283532afa2ee419394970d9200441208196802b027c0168113002a00b40208263035a0192020c001001204fc090824901ba420c01acf811b963dc492e82191ed900560008009027e00b409080030492037401a9083007a00547b88f6b04363e0201ec58902e900d604f83f1008e044c030402d800208f4001809f001204fc103824901ba059c065832f00320fc401a94ad008e21dc0d08589005a06c406a819b007a020c65f818b0dd21b940308065030e0434aa6921b0f0e1e6c900910b02d6050407d800715b609742ec804105f60b1c0288e272642411c55c904480a315949908e4503260a2419e86b323550106000800302ce092406e800907e2011c43b802d01aa16240d8819b007a020c372874f0dd2486c04f8061027e081c19981db0cba1b1433080410aca071c990876b1c95010626a80330372042c09e817d0081011e00082e713621b2201ac009027e029c0234033904e28b2015d7192892072a00cc32f0bb5000e0008009027e092406e8033000604840bc8019065e00ac47a88d5071d00ae000812102f20b9c02686cb01fe051cb334019800254ec086803308d6027c10380dd09aa209447a82e7009a429c3658495037e154caf080192412) (q (ReplayFast.packedGroup 4 0x181454484c31102014a003c011145a09240018005029604a430281a5236e0c0a002c0110006052c3028005000e092451682c9001e002400b81a505ea2882007c005001a024407a4009800e0044001814b0c0a00240f1804b000e0044516800903c6488c04f8015000a000c0a580cb001e03a424581fa801f027c00a8207000e007a004c09f002a081c0038011145a001400180090196003c0ac801f054e488a007c003004609244688015013e232a004c2490046000c46880150296027c00480e91195002604f8015040e00440038a2d1f62109a003c005001a000c0a5809f000e005410380090026476c116803d002e060ca6f80d70492003c676813d179e02dc108400f822a016c0078f77004a0f8c00d4015801a0052004c0090027004c1244009801a000c0a591db045a005c78695e6800f001400680030296001c8ed822d1e1a0024af380178006003426180188013000c00684c30022027c0048c3503720342004c20727ce016403f808a800f00340118003123e537c0048007074a0922009c00d0046000c48f94df00121be4003c00105d21b2c62f80030296496c50c805c800b000400e801305d2000c04f800d000a247c0a5822d23b6005c088800f000e044c00d401d8002004c1748003001a001448f867d0295006e7bf8f7710de) (ReplayFast.packedGroup 3 0x1800d000e002448f8001000a000c0a582e918be1b242f3805c8013001c002800f0006070c0a581291eba0044006809f23b608b401e806b0dbe00540058075047609c478c80091e1a060ca6f857f17c206cc022805f049202dc5f681a904f22f22004c03d000600140e18007013e005403a86df23b63d74008806b001608ec78c8271001a282c0da8f7e800f001400181c31eba0044003800923b600f403586df00163162007c001000600140a581cf0bda07bc0934009800e000c00281c3029604a4006809f0012130c06580e509163fa474a4009802228b404f80050492000c0a58129001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38194 : (runProg 6 (evenMask 217) (s38194,get4 s38194 0) p38194).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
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
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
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
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h56 h64 h76 h80 h84 h90 h91 h98 h107 h110 h117 h120 h127 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38194 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,Z7339,(R u1 Z3 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4749 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1893,(R (R Z5529 u56 56) u120 120),Z1893,Z1893⟩,⟨(R Z2664 u123 123),(R Z6766 u4 4),(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨Z267,(R Z4022 u76 76),Z7571,Z267⟩,⟨(R u7 Z1135 7),(R (R Z4885 u76 76) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2061,(R (R (R Z5677 u56 56) u107 107) u120 120),Z2061,Z2061⟩,⟨(R u121 Z2952 121),(R (R Z6843 u4 4) u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4246,(R Z7768 u28 28),(R u65 Z424 65)⟩,⟨Z1447,(R Z5017 u117 117),Z1447,Z1447⟩,⟨Z2264,(R Z5791 u107 107),Z2264,Z2264⟩,⟨Z3415,(R Z6934 u80 80),Z3415,Z3415⟩⟩,⟨⟨Z695,Z4528,Z695,Z695⟩,⟨(R u65 Z1698 65),(R (R Z5159 u84 84) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2475 u64 64),Z6127,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3594,(R Z7080 u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3818,(R Z7440 u80 80),(R u65 Z22 65)⟩,⟨(R (R Z996 u4 4) u28 28),(R (R (R Z4781 u56 56) u76 76) u120 120),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z1928,(R Z5552 u107 107),Z1928,Z1928⟩,⟨(R Z2691 u56 56),(R (R Z6789 u4 4) u80 80),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z298,Z4067,Z7617,Z298⟩,⟨(R u71 Z1172 71),(R Z4915 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),(R (R Z5714 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6864 u4 4),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4391,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1498 u125 125),Z5036,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2310,(R Z5819 u117 117),Z2310,Z2310⟩,⟨Z3446,Z6965,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z725 7),(R Z4589 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1738,(R (R Z5188 u84 84) u117 117),Z1738,Z1738⟩,⟨(R u57 Z2516 57),(R Z6555 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3635,(R (R Z7129 u28 28) u98 98),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,Z7501,(R u1 Z43 1)⟩,⟨Z1079,(R Z4842 u76 76),Z1079,Z1079⟩,⟨Z1977,(R (R Z5584 u56 56) u120 120),Z1977,Z1977⟩,⟨Z2745,(R Z6807 u4 4),Z2745,Z2745⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4112 u56 56) u120 120),Z7673,(R u71 Z324 71)⟩,⟨(R Z1232 u120 120),Z4968,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2187 u98 98) u110 110),(R (R Z5735 u56 56) u120 120),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨(R u126 Z3208 126),(R Z6881 u4 4),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z599,Z4439,Z599,Z599⟩,⟨Z1582,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1582,Z1582⟩,⟨(R u62 Z2354 62),(R (R Z5860 u56 56) u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3503,(R Z6999 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z783,Z4650,Z783,Z783⟩,⟨(R Z1816 u107 107),Z5260,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2582 u58 58),(R Z6727 u4 4),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3690,(R Z7197 u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3978 u76 76) u84 84),(R Z7524 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1112,(R (R Z4864 u76 76) u117 117),Z1112,Z1112⟩,⟨(R u71 Z2018 71),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2851 u63 63),(R Z6824 u4 4),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4180 u56 56) u84 84) u120 120),Z7716,(R u7 Z344 7)⟩,⟨(R u91 Z1368 91),Z4994,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2248,Z5762,Z2248,Z2248⟩,⟨Z3333,Z6898,Z3333,Z3333⟩⟩,⟨⟨Z649,(R Z4480 u107 107),Z649,Z649⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5139 u84 84) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2427 u63 63),(R Z6006 u4 4),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3531,(R Z7060 u98 98),Z3531,Z3531⟩⟩,⟨⟨Z859,(R Z4714 u117 117),Z859,Z859⟩,⟨Z1853,(R (R Z5295 u56 56) u120 120),Z1853,Z1853⟩,⟨Z2632,(R Z6748 u4 4),Z2632,Z2632⟩,⟨Z3735,(R (R Z7297 u28 28) u80 80),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3780,Z7393,(R u1 Z9 1)⟩,⟨(R Z942 u27 27),(R (R Z4758 u76 76) u84 84),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1898,Z5535,Z1898,Z1898⟩,⟨Z2669,(R Z6772 u4 4),Z2669,Z2669⟩⟩,⟨⟨Z271,(R Z4027 u76 76),Z7583,Z271⟩,⟨(R u7 Z1143 7),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2074,(R (R Z5690 u56 56) u120 120),Z2074,Z2074⟩,⟨(R u121 Z2963 121),(R (R Z6847 u4 4) u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4374,Z7777,(R u65 Z431 65)⟩,⟨(R Z1470 u30 30),(R Z5022 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2280,(R Z5797 u107 107),Z2280,Z2280⟩,⟨Z3424,(R Z6939 u80 80),Z3424,Z3424⟩⟩,⟨⟨(R Z703 u110 110),Z4546,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1704 65),(R (R Z5163 u84 84) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2479 u64 64),Z6162,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3608,(R Z7085 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R (R Z7451 u28 28) u80 80),(R u65 Z27 65)⟩,⟨Z1046,(R Z4818 u76 76),Z1046,Z1046⟩,⟨Z1935,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1935,Z1935⟩,⟨Z2706,(R Z6794 u4 4),Z2706,Z2706⟩⟩,⟨⟨(R u7 Z306 7),Z4078,(R Z7633 u28 28),(R u7 Z306 7)⟩,⟨Z1182,Z4923,Z1182,Z1182⟩,⟨(R Z2131 u107 107),(R Z5719 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3119 u123 123) u128 128),(R Z6868 u4 4),(R (R Z3119 u123 123) u128 128),(R (R Z3119 u123 123) u128 128)⟩⟩,⟨⟨Z493,(R Z4407 u117 117),Z493,Z493⟩,⟨(R u126 Z1536 126),Z5040,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2320,(R (R Z5829 u56 56) u120 120),Z2320,Z2320⟩,⟨Z3452,Z6976,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z748 71),(R Z4598 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1779,(R Z5231 u117 117),Z1779,Z1779⟩,⟨(R u121 Z2542 121),(R Z6714 u4 4),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,(R Z7135 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,Z7508,(R u65 Z63 65)⟩,⟨Z1092,(R Z4849 u76 76),Z1092,Z1092⟩,⟨(R u7 Z1987 7),Z5598,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2781 62),(R Z6811 u4 4),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4138 u84 84),Z7683,(R u71 Z328 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z4973,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2198,Z5741,Z2198,Z2198⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R Z6886 u80 80),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z621,Z4446,Z621,Z621⟩,⟨(R u127 (R u91 Z1586 91) 127),(R Z5108 u84 84),(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,⟨(R u62 Z2362 62),(R Z5954 u4 4),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3510,(R Z7014 u98 98),Z3510,Z3510⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4664 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1820,(R (R Z5265 u56 56) u120 120),Z1820,Z1820⟩,⟨Z2590,(R Z6732 u4 4),Z2590,Z2590⟩,⟨Z3696,Z7210,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z3998 u76 76),(R Z7539 u98 98),(R (R Z191 u76 76) u84 84)⟩,⟨Z1116,(R (R Z4869 u76 76) u107 107),Z1116,Z1116⟩,⟨(R u71 Z2023 71),(R Z5654 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2938 57),(R (R Z6829 u4 4) u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4211,(R (R Z7742 u28 28) u98 98),(R u71 Z366 71)⟩,⟨(R u91 Z1373 91),(R Z5003 u107 107),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2252,Z5768,Z2252,Z2252⟩,⟨Z3375,Z6906,Z3375,Z3375⟩⟩,⟨⟨Z653,Z4494,Z653,Z653⟩,⟨Z1637,(R (R Z5144 u84 84) u117 117),Z1637,Z1637⟩,⟨(R u127 Z2435 127),(R Z6018 u4 4),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3548,Z7067,Z3548,Z3548⟩⟩,⟨⟨Z877,(R (R Z4733 u76 76) u84 84),Z877,Z877⟩,⟨Z1863,Z5301,Z1863,Z1863⟩,⟨Z2642,(R Z6752 u4 4),Z2642,Z2642⟩,⟨Z3741,(R Z7303 u80 80),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3793,(R Z7409 u80 80),(R u1 Z14 1)⟩,⟨(R u91 Z961 91),(R Z4771 u76 76),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1919,(R Z5542 u107 107),Z1919,Z1919⟩,⟨Z2676,(R (R Z6779 u4 4) u80 80),Z2676,Z2676⟩⟩,⟨⟨Z290,(R (R (R Z4038 u56 56) u76 76) u120 120),(R Z7591 u28 28),Z290⟩,⟨(R u7 Z1149 7),(R Z4904 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2081 u120 120),(R (R Z5699 u56 56) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6856 u4 4) u98 98),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u26 Z452 26),Z4382,Z7822,(R u26 Z452 26)⟩,⟨Z1481,(R (R (R Z5026 u56 56) u107 107) u120 120),Z1481,Z1481⟩,⟨(R (R Z2290 u76 76) u107 107),(R (R Z5803 u107 107) u117 117),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3430,Z6946,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z710 7),Z4564,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1723,(R Z5172 u84 84),Z1723,Z1723⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z6342 u80 80),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3613,(R Z7097 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R Z7479 u80 80),(R u65 Z31 65)⟩,⟨Z1054,(R Z4828 u76 76),Z1054,Z1054⟩,⟨Z1954,(R (R Z5563 u56 56) u120 120),Z1954,Z1954⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6799 u4 4),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4084,(R Z7645 u28 28),(R u7 Z315 7)⟩,⟨(R Z1205 u56 56),Z4927,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2157 u58 58),Z5725,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6872 u4 4),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z519 u27 27),Z4414,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1547 u90 90),(R Z5052 u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2336,Z5841,Z2336,Z2336⟩,⟨Z3469,Z6980,Z3469,Z3469⟩⟩,⟨⟨Z770,(R (R (R Z4612 u56 56) u107 107) u120 120),Z770,Z770⟩,⟨Z1790,Z5240,Z1790,Z1790⟩,⟨Z2560,(R Z6718 u4 4),Z2560,Z2560⟩,⟨Z3651,(R Z7146 u98 98),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R Z7514 u98 98),(R u65 Z69 65)⟩,⟨(R Z1101 u30 30),(R Z4853 u76 76),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1995 7),(R (R Z5614 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2815 126),(R Z6815 u4 4),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4154 u84 84) u107 107),(R Z7692 u28 28),(R u71 Z332 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4981,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2212,(R (R Z5750 u56 56) u120 120),Z2212,Z2212⟩,⟨Z3317,Z6890,Z3317,Z3317⟩⟩,⟨⟨Z629,(R (R Z4459 u56 56) u120 120),Z629,Z629⟩,⟨(R u91 Z1591 91),(R Z5120 u84 84),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u62 Z2368 62),(R Z5974 u4 4),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3519,Z7026,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4683 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1826,Z5275,Z1826,Z1826⟩,⟨Z2608,(R Z6737 u4 4),Z2608,Z2608⟩,⟨Z3712,(R Z7240 u98 98),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4007 u76 76),Z7550,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1123,(R (R Z4874 u76 76) u107 107),Z1123,Z1123⟩,⟨Z2045,(R (R Z5660 u56 56) u120 120),Z2045,Z2045⟩,⟨(R u57 Z2942 57),(R Z6834 u4 4),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z387,(R Z4219 u107 107),(R Z7752 u28 28),Z387⟩,⟨(R u91 Z1384 91),(R Z5008 u117 117),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2256,(R (R Z5776 u56 56) u120 120),Z2256,Z2256⟩,⟨Z3382,(R Z6922 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4504 u56 56) u120 120),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5149 u84 84),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R Z2449 u107 107),Z6031,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3564,(R Z7071 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u26 Z884 26),(R Z4741 u76 76),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1867 u98 98),(R (R Z5310 u56 56) u120 120),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2649,(R Z6757 u4 4),Z2649,Z2649⟩,⟨Z3754,(R Z7322 u28 28),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3801,(R Z7428 u80 80),(R u1 Z18 1)⟩,⟨Z977,(R (R Z4775 u76 76) u107 107),Z977,Z977⟩,⟨(R Z1923 u117 117),(R Z5547 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2686,(R (R (R Z6785 u4 4) u80 80) u98 98),Z2686,Z2686⟩⟩,⟨⟨Z294,(R Z4052 u84 84),(R Z7595 u28 28),Z294⟩,⟨(R u71 Z1165 71),(R Z4911 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),Z5709,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,(R (R Z6860 u4 4) u98 98),Z3071,Z3071⟩⟩,⟨⟨Z462,(R Z4386 u107 107),Z462,Z462⟩,⟨Z1490,Z5031,Z1490,Z1490⟩,⟨(R Z2294 u76 76),(R (R (R Z5808 u56 56) u107 107) u120 120),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3439,Z6955,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4577 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1729,Z1729⟩,⟨Z2507,Z6394,Z2507,Z2507⟩,⟨Z3619,Z7113,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z35,Z3861,(R Z7491 u28 28),Z35⟩,⟨(R Z1074 u117 117),(R (R (R Z4835 u56 56) u76 76) u120 120),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z1972 u98 98) u110 110),(R (R Z5574 u56 56) u120 120),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨Z2740,(R Z6803 u4 4),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z319 71),Z4095,(R Z7661 u98 98),(R u71 Z319 71)⟩,⟨Z1222,Z4931,Z1222,Z1222⟩,⟨(R Z2162 u58 58),Z5730,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u62 Z3191 62),(R Z6877 u4 4),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z550,Z4432,Z550,Z550⟩,⟨(R Z1577 u63 63),(R (R Z5064 u84 84) u107 107),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5850 u56 56) u120 120),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3475,Z6990,Z3475,Z3475⟩⟩,⟨⟨Z777,Z4626,Z777,Z777⟩,⟨Z1803,(R Z5249 u107 107),Z1803,Z1803⟩,⟨Z2573,(R (R Z6723 u4 4) u98 98),Z2573,Z2573⟩,⟨Z3666,Z7163,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3939 u107 107),Z7519,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1106,(R Z4860 u76 76),Z1106,Z1106⟩,⟨(R u71 Z2010 71),(R Z5634 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2825,(R (R Z6819 u4 4) u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z337 7),(R Z4172 u84 84),(R Z7707 u98 98),(R u7 Z337 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z4988 u56 56) u120 120),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2244,(R Z5756 u107 107),Z2244,Z2244⟩,⟨Z3322,Z6894,Z3322,Z3322⟩⟩,⟨⟨Z637,Z4472,Z637,Z637⟩,⟨(R u127 (R u91 Z1597 91) 127),(R Z5125 u84 84),(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,⟨Z2408,(R (R Z5990 u4 4) u28 28),Z2408,Z2408⟩,⟨Z3525,(R Z7038 u80 80),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4700 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1835,(R Z5283 u107 107),Z1835,Z1835⟩,⟨Z2613,(R Z6743 u4 4),Z2613,Z2613⟩,⟨Z3725,(R Z7252 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4014 u76 76) u107 107),Z7559,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1127,(R (R (R Z4880 u56 56) u76 76) u120 120),Z1127,Z1127⟩,⟨(R Z2055 u56 56),Z5666,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2946 57),(R (R Z6839 u4 4) u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4240 u117 117),(R Z7757 u28 28),(R u65 Z415 65)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5013,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2260,(R Z5784 u117 117),Z2260,Z2260⟩,⟨Z3388,Z6927,Z3388,Z3388⟩⟩,⟨⟨(R Z678 u30 30),(R Z4519 u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u1 Z1663 1),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,Z6107,Z2461,Z2461⟩,⟨Z3570,(R Z7075 u80 80),Z3570,Z3570⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4745 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1871,(R Z5512 u107 107),Z1871,Z1871⟩,⟨Z2658,(R Z6761 u4 4),Z2658,Z2658⟩,⟨Z3759,Z7334,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3775,Z7341,(R u1 Z5 1)⟩,⟨Z917,(R (R Z4751 u76 76) u84 84),Z917,Z917⟩,⟨Z1894,Z5530,Z1894,Z1894⟩,⟨(R Z2665 u123 123),(R Z6767 u4 4),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z268,(R Z4023 u76 76),Z7577,Z268⟩,⟨(R u7 Z1137 7),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2067,(R Z5678 u107 107),Z2067,Z2067⟩,⟨(R u121 Z2953 121),(R (R Z6844 u4 4) u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4370,(R Z7769 u98 98),(R u65 Z427 65)⟩,⟨Z1461,(R (R Z5018 u56 56) u120 120),Z1461,Z1461⟩,⟨Z2266,(R (R Z5792 u107 107) u117 117),Z2266,Z2266⟩,⟨Z3417,(R Z6935 u80 80),Z3417,Z3417⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z4539 u117 117),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u65 Z1700 65),(R (R Z5160 u84 84) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2476,(R Z6138 u98 98),Z2476,Z2476⟩,⟨Z3595,(R Z7081 u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3823,(R Z7442 u80 80),(R u65 Z23 65)⟩,⟨Z1023,(R Z4782 u76 76),Z1023,Z1023⟩,⟨Z1929,(R Z5553 u107 107),Z1929,Z1929⟩,⟨Z2694,(R (R Z6790 u4 4) u80 80),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z302 7),Z4068,Z7622,(R u7 Z302 7)⟩,⟨(R u71 Z1174 71),(R Z4916 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),Z5715,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6865 u4 4),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4396,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1499 u125 125),Z5037,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2316,(R (R Z5820 u56 56) u120 120),Z2316,Z2316⟩,⟨Z3447,(R Z6972 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z742 71),(R Z4590 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1765,Z1765⟩,⟨(R u57 Z2518 57),(R Z6562 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3637,(R Z7130 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R Z7502 u28 28),(R u1 Z44 1)⟩,⟨Z1082,(R Z4843 u76 76),Z1082,Z1082⟩,⟨(R u7 Z1981 7),Z5588,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2772,(R (R Z6808 u4 4) u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z325 71),Z4114,Z7674,(R u71 Z325 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z4969,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2188 u98 98) u110 110),Z5738,(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R Z6883 u4 4),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z609,Z4440,Z609,Z609⟩,⟨(R u127 Z1583 127),(R Z5071 u84 84),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u62 Z2356 62),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3505,Z7003,Z3505,Z3505⟩⟩,⟨⟨Z811,Z4654,Z811,Z811⟩,⟨(R Z1817 u107 107),Z5261,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2584 u58 58),(R Z6728 u4 4),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3691,(R Z7198 u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z180,(R Z3983 u76 76),(R Z7526 u28 28),Z180⟩,⟨Z1113,(R (R (R Z4865 u56 56) u76 76) u120 120),Z1113,Z1113⟩,⟨(R u71 Z2019 71),(R Z5648 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z2868 127),(R Z6825 u4 4),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4184 u84 84),Z7725,(R u71 Z361 71)⟩,⟨(R u91 Z1369 91),Z4995,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2249,(R Z5764 u117 117),Z2249,Z2249⟩,⟨Z3337,Z6899,Z3337,Z3337⟩⟩,⟨⟨Z650,Z4483,Z650,Z650⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5140 u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2429,(R Z6010 u4 4),Z2429,Z2429⟩,⟨Z3545,Z7061,Z3545,Z3545⟩⟩,⟨⟨Z864,(R (R Z4722 u56 56) u120 120),Z864,Z864⟩,⟨Z1854,Z5296,Z1854,Z1854⟩,⟨Z2635,(R (R Z6749 u4 4) u80 80),Z2635,Z2635⟩,⟨Z3737,(R (R Z7299 u80 80) u98 98),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3782,(R Z7398 u80 80),(R u1 Z11 1)⟩,⟨(R Z943 u27 27),(R (R Z4761 u76 76) u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1899,Z5536,Z1899,Z1899⟩,⟨Z2670,(R Z6773 u4 4),Z2670,Z2670⟩⟩,⟨⟨Z287,(R Z4030 u76 76),(R Z7588 u28 28),Z287⟩,⟨(R u7 Z1145 7),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2077 u120 120),Z5691,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R Z6848 u4 4) u98 98),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z436,Z4376,Z7778,Z436⟩,⟨(R Z1471 u30 30),(R Z5023 u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2282,(R (R (R Z5799 u56 56) u107 107) u120 120),Z2282,Z2282⟩,⟨Z3425,(R Z6940 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z4555 u107 107),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R Z1706 u98 98),(R Z5165 u84 84),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R Z2480 u64 64),Z6226,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3609,Z7090,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3833,(R (R Z7464 u80 80) u98 98),(R u65 Z28 65)⟩,⟨Z1047,(R (R Z4822 u76 76) u117 117),Z1047,Z1047⟩,⟨Z1937,Z5559,Z1937,Z1937⟩,⟨(R Z2713 u120 120),(R Z6795 u4 4),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z308 7),Z4079,Z7639,(R u7 Z308 7)⟩,⟨Z1193,Z4924,Z1193,Z1193⟩,⟨Z2136,(R Z5720 u107 107),Z2136,Z2136⟩,⟨(R (R Z3120 u123 123) u128 128),(R Z6869 u4 4),(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4408 u117 117),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u126 Z1541 126),(R (R Z5044 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2321,(R (R (R Z5832 u56 56) u117 117) u120 120),Z2321,Z2321⟩,⟨Z3454,Z6977,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z749 71),(R Z4600 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1787,(R (R Z5232 u56 56) u120 120),Z1787,Z1787⟩,⟨(R u121 Z2547 121),(R Z6715 u4 4),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3645,(R Z7136 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,Z7510,(R u65 Z64 65)⟩,⟨Z1095,(R (R Z4850 u76 76) u107 107),Z1095,Z1095⟩,⟨(R u7 Z1990 7),(R Z5604 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2789 62),(R Z6812 u4 4),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4143 u84 84),Z7687,(R u71 Z329 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z4975 u117 117),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2207,(R (R Z5744 u56 56) u120 120),Z2207,Z2207⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z6887,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z625,Z4450,Z625,Z625⟩,⟨(R u127 Z1588 127),(R (R Z5111 u84 84) u117 117),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u62 Z2364 62),(R Z5958 u4 4),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3512,Z7016,Z3512,Z3512⟩⟩,⟨⟨(R u1 Z825 1),Z4665,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1821,Z5269,Z1821,Z1821⟩,⟨Z2593,(R (R Z6733 u4 4) u80 80),Z2593,Z2593⟩,⟨Z3707,Z7213,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z3999 u76 76),(R Z7541 u98 98),(R (R Z192 u76 76) u84 84)⟩,⟨Z1118,(R (R Z4870 u76 76) u107 107),Z1118,Z1118⟩,⟨Z2030,Z5655,Z2030,Z2030⟩,⟨(R u57 Z2939 57),(R (R Z6831 u4 4) u98 98),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4215,(R (R Z7743 u28 28) u98 98),(R u71 Z367 71)⟩,⟨(R u91 Z1375 91),Z5004,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2253,Z5769,Z2253,Z2253⟩,⟨Z3376,Z6913,Z3376,Z3376⟩⟩,⟨⟨Z654,(R (R Z4501 u56 56) u120 120),Z654,Z654⟩,⟨Z1643,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1643,Z1643⟩,⟨(R u127 Z2437 127),(R Z6022 u4 4),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3550,(R Z7068 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u26 Z878 26),(R Z4734 u76 76),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1864,(R (R Z5304 u56 56) u120 120),Z1864,Z1864⟩,⟨Z2643,(R Z6753 u4 4),Z2643,Z2643⟩,⟨Z3750,Z7307,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3795,(R Z7412 u80 80),(R u1 Z15 1)⟩,⟨(R Z966 u84 84),(R Z4772 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1920 u117 117),Z5543,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2680,(R (R Z6780 u4 4) u80 80),Z2680,Z2680⟩⟩,⟨⟨Z291,(R (R (R Z4039 u56 56) u76 76) u120 120),(R Z7592 u28 28),Z291⟩,⟨(R u71 Z1158 71),(R Z4907 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2082 u120 120),(R (R (R Z5702 u56 56) u117 117) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3020 57),(R (R Z6857 u4 4) u98 98),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z453,Z4383,Z7838,Z453⟩,⟨Z1484,(R Z5027 u107 107),Z1484,Z1484⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R (R Z5804 u56 56) u107 107) u120 120),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3433,Z6948,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z713 7),Z4567,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1724,(R (R Z5174 u84 84) u117 117),Z1724,Z1724⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),(R Z6343 u80 80),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3615,Z7102,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R Z7480 u80 80),(R u65 Z32 65)⟩,⟨Z1070,(R (R Z4829 u76 76) u107 107),Z1070,Z1070⟩,⟨Z1960,Z5564,Z1960,Z1960⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6800 u4 4),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4087 u107 107),(R Z7646 u28 28),(R u7 Z316 7)⟩,⟨(R Z1206 u56 56),(R Z4928 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2159 u58 58),Z5726,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6874 u4 4),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u91 Z531 91),Z4422,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1553,(R (R Z5054 u56 56) u120 120),Z1553,Z1553⟩,⟨Z2339,(R (R Z5844 u56 56) u120 120),Z2339,Z2339⟩,⟨Z3470,(R Z6982 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z771,(R Z4614 u107 107),Z771,Z771⟩,⟨Z1791,Z5241,Z1791,Z1791⟩,⟨Z2564,(R Z6719 u4 4),Z2564,Z2564⟩,⟨Z3661,(R Z7147 u98 98),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z88,Z3881,Z7515,Z88⟩,⟨(R Z1102 u30 30),(R (R Z4855 u76 76) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1996 7),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2816 126),(R Z6816 u4 4),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4159 u84 84),(R Z7693 u28 28),(R u71 Z333 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4982 u107 107),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2213,(R Z5753 u107 107),Z2213,Z2213⟩,⟨Z3318,(R Z6891 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z631,Z4462,Z631,Z631⟩,⟨(R u127 (R u91 Z1592 91) 127),(R Z5121 u84 84),(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨Z2401,(R Z5978 u4 4),Z2401,Z2401⟩,⟨Z3521,Z7029,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z845 65),Z4686,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1829,(R Z5278 u107 107),Z1829,Z1829⟩,⟨(R Z2610 u98 98),(R (R Z6738 u4 4) u28 28),(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3713,Z7241,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4010 u76 76),Z7555,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1124,(R Z4876 u76 76),Z1124,Z1124⟩,⟨Z2052,Z5661,Z2052,Z2052⟩,⟨(R u57 Z2943 57),(R Z6835 u4 4),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4223,(R Z7753 u28 28),(R u1 Z389 1)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5009 u56 56) u120 120),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2257,Z5777,Z2257,Z2257⟩,⟨Z3384,(R Z6924 u98 98),Z3384,Z3384⟩⟩,⟨⟨(R Z675 u30 30),Z4508,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5150 u84 84),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2454,Z6059,Z2454,Z2454⟩,⟨Z3566,(R (R Z7072 u28 28) u80 80),Z3566,Z3566⟩⟩,⟨⟨Z897,(R (R Z4742 u76 76) u107 107),Z897,Z897⟩,⟨(R Z1868 u98 98),Z5509,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2651,(R Z6758 u4 4),Z2651,Z2651⟩,⟨Z3756,Z7325,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3803,(R (R Z7436 u80 80) u98 98),(R u65 Z19 65)⟩,⟨Z983,(R Z4776 u76 76),Z983,Z983⟩,⟨Z1924,(R (R Z5548 u56 56) u120 120),Z1924,Z1924⟩,⟨(R Z2687 u56 56),(R (R Z6786 u4 4) u80 80),(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨Z295,Z4054,(R Z7596 u28 28),Z295⟩,⟨(R u71 Z1167 71),(R (R Z4912 u84 84) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),Z5710,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3079,(R (R Z6861 u4 4) u98 98),Z3079,Z3079⟩⟩,⟨⟨Z473,(R Z4387 u107 107),Z473,Z473⟩,⟨(R Z1495 u125 125),(R Z5032 u117 117),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2295,(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),Z2295,Z2295⟩,⟨Z3441,Z6957,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4579 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1734,(R Z5181 u84 84),Z1734,Z1734⟩,⟨(R u57 Z2509 57),Z6395,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,Z7114,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,(R Z7493 u98 98),(R u1 Z40 1)⟩,⟨(R Z1075 u117 117),(R Z4838 u76 76),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1974 u110 110),Z5575,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2741,(R Z6804 u4 4),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z320 71),Z4098,(R Z7663 u98 98),(R u71 Z320 71)⟩,⟨(R Z1229 u84 84),Z4932,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2166,Z5732,Z2166,Z2166⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z6878 u4 4),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z553,(R Z4434 u107 107),Z553,Z553⟩,⟨(R (R Z1578 u27 27) u63 63),(R Z5066 u84 84),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5854 u56 56) u120 120),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3498,(R (R Z6993 u28 28) u98 98),Z3498,Z3498⟩⟩,⟨⟨Z779,Z4627,Z779,Z779⟩,⟨(R Z1813 u107 107),(R (R Z5255 u56 56) u120 120),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2576,(R Z6724 u4 4),Z2576,Z2576⟩,⟨Z3668,Z7164,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3974 u76 76),Z7520,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1107,(R Z4861 u76 76),Z1107,Z1107⟩,⟨(R u71 Z2012 71),(R (R Z5635 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2837,(R (R Z6821 u4 4) u98 98),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4177 u56 56) u84 84) u120 120),(R Z7710 u98 98),(R u7 Z338 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z4991,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2245,(R (R Z5757 u107 107) u117 117),Z2245,Z2245⟩,⟨Z3323,Z6895,Z3323,Z3323⟩⟩,⟨⟨Z644,Z4473,Z644,Z644⟩,⟨(R u127 (R u91 Z1598 91) 127),(R Z5132 u84 84),(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,⟨Z2423,(R Z5994 u4 4),Z2423,Z2423⟩,⟨Z3527,(R Z7053 u80 80),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z853 65),Z4704,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1849,Z5285,Z1849,Z1849⟩,⟨Z2619,(R Z6744 u4 4),Z2619,Z2619⟩,⟨Z3726,(R Z7255 u28 28),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4017 u76 76),Z7562,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1128,(R Z4881 u76 76),Z1128,Z1128⟩,⟨(R Z2056 u56 56),(R (R Z5669 u56 56) u120 120),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2947 57),(R (R (R Z6840 u4 4) u28 28) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4242 u56 56) u120 120),(R Z7759 u28 28),(R u65 Z418 65)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5014,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2261,(R (R Z5786 u56 56) u120 120),Z2261,Z2261⟩,⟨Z3390,Z6928,Z3390,Z3390⟩⟩,⟨⟨Z683,(R Z4520 u107 107),Z683,Z683⟩,⟨(R u1 Z1666 1),(R Z5155 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,(R Z6110 u80 80),Z2463,Z2463⟩,⟨Z3589,(R Z7076 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R Z913 u84 84),(R Z4746 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1873,(R Z5517 u117 117),Z1873,Z1873⟩,⟨(R Z2660 u123 123),(R Z6762 u4 4),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3760,(R Z7335 u98 98),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3776,(R Z7358 u28 28),(R u1 Z6 1)⟩,⟨(R Z938 u27 27),(R (R Z4755 u76 76) u84 84),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1895,(R Z5533 u107 107),Z1895,Z1895⟩,⟨Z2666,(R (R Z6769 u4 4) u28 28),Z2666,Z2666⟩⟩,⟨⟨Z269,(R Z4024 u76 76),(R Z7578 u28 28),Z269⟩,⟨(R u7 Z1139 7),(R Z4887 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2069,(R Z5683 u117 117),Z2069,Z2069⟩,⟨(R u121 Z2961 121),(R (R Z6845 u4 4) u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4371,(R Z7771 u98 98),(R u65 Z428 65)⟩,⟨Z1464,Z5019,Z1464,Z1464⟩,⟨Z2268,(R (R (R Z5793 u56 56) u107 107) u120 120),Z2268,Z2268⟩,⟨Z3420,(R (R Z6936 u28 28) u80 80),Z3420,Z3420⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R Z4543 u56 56) u120 120),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u65 Z1701 65),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2477 u64 64),Z6150,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3596,Z7083,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3824,(R (R Z7446 u28 28) u80 80),(R u65 Z25 65)⟩,⟨Z1032,(R Z4816 u76 76),Z1032,Z1032⟩,⟨Z1931,(R Z5554 u107 107),Z1931,Z1931⟩,⟨Z2695,(R (R Z6791 u4 4) u80 80),Z2695,Z2695⟩⟩,⟨⟨(R u7 Z304 7),Z4071,Z7625,(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),(R (R Z4917 u84 84) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),(R Z5717 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3117,(R Z6866 u4 4),Z3117,Z3117⟩⟩,⟨⟨(R Z491 u90 90),Z4399,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u126 Z1530 126),(R Z5038 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2318,(R Z5824 u117 117),Z2318,Z2318⟩,⟨Z3449,(R Z6974 u98 98),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z745 71),(R Z4594 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1770,Z5222,Z1770,Z1770⟩,⟨(R u121 Z2535 121),Z6694,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3641,(R Z7131 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R Z7504 u98 98),(R u1 Z45 1)⟩,⟨Z1088,(R (R (R Z4846 u56 56) u76 76) u120 120),Z1088,Z1088⟩,⟨(R u7 Z1984 7),(R Z5589 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2777 62),(R Z6809 u4 4),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4122 u84 84),Z7676,(R u71 Z326 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z4971,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2194,(R Z5739 u117 117),Z2194,Z2194⟩,⟨(R u127 Z3257 127),Z6884,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z615,Z4442,Z615,Z615⟩,⟨(R u91 Z1584 91),(R Z5103 u84 84),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u62 Z2358 62),(R (R Z5866 u56 56) u120 120),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3506,(R Z7009 u98 98),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4662 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,Z5262,Z1818,Z1818⟩,⟨(R Z2585 u58 58),(R Z6729 u4 4),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3692,Z7202,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z3994 u76 76),(R Z7527 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1114,(R Z4866 u76 76),Z1114,Z1114⟩,⟨(R u71 Z2021 71),(R (R Z5650 u56 56) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 Z2869 127),(R Z6826 u4 4),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4199,Z7728,(R u71 Z363 71)⟩,⟨(R u91 Z1370 91),(R (R Z4999 u56 56) u120 120),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2250,(R (R Z5765 u56 56) u120 120),Z2250,Z2250⟩,⟨Z3372,Z6900,Z3372,Z3372⟩⟩,⟨⟨Z651,Z4486,Z651,Z651⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5141 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2430 127),(R Z6014 u4 4),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3546,Z7063,Z3546,Z3546⟩⟩,⟨⟨(R u26 Z866 26),(R (R Z4723 u56 56) u120 120),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1861,(R Z5299 u117 117),Z1861,Z1861⟩,⟨Z2637,(R Z6750 u4 4),Z2637,Z2637⟩,⟨Z3738,(R Z7300 u80 80),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3783,(R Z7400 u80 80),(R u1 Z12 1)⟩,⟨(R u91 Z954 91),(R (R Z4762 u76 76) u84 84),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1902,(R Z5538 u117 117),Z1902,Z1902⟩,⟨Z2674,(R Z6774 u4 4),Z2674,Z2674⟩⟩,⟨⟨Z288,(R (R Z4035 u76 76) u117 117),(R (R Z7589 u28 28) u98 98),Z288⟩,⟨(R u7 Z1146 7),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2079 u120 120),(R (R Z5695 u56 56) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6849 u4 4),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z440,Z4378,Z7787,Z440⟩,⟨(R Z1472 u30 30),(R Z5024 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2285,(R Z5800 u107 107),Z2285,Z2285⟩,⟨Z3427,(R Z6941 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z705,Z4559,Z705,Z705⟩,⟨Z1715,(R (R Z5168 u84 84) u117 117),Z1715,Z1715⟩,⟨Z2485,(R Z6307 u80 80),Z2485,Z2485⟩,⟨Z3610,Z7091,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,(R Z7470 u80 80),(R u65 Z29 65)⟩,⟨Z1049,(R (R (R Z4823 u56 56) u76 76) u120 120),Z1049,Z1049⟩,⟨Z1940,Z5560,Z1940,Z1940⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6796 u4 4) u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z309 7),Z4082,Z7641,(R u7 Z309 7)⟩,⟨Z1199,Z4925,Z1199,Z1199⟩,⟨Z2147,(R (R Z5721 u107 107) u117 117),Z2147,Z2147⟩,⟨(R Z3121 u123 123),(R Z6870 u4 4),(R Z3121 u123 123),(R Z3121 u123 123)⟩⟩,⟨⟨Z515,(R (R Z4411 u56 56) u120 120),Z515,Z515⟩,⟨(R u126 Z1542 126),(R (R Z5048 u56 56) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2332,(R (R Z5835 u56 56) u120 120),Z2332,Z2332⟩,⟨Z3456,Z6978,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1788,Z5233,Z1788,Z1788⟩,⟨(R u121 Z2548 121),(R (R Z6716 u4 4) u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3647,Z7140,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R Z7512 u28 28),(R u65 Z66 65)⟩,⟨(R Z1097 u30 30),(R Z4851 u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1992 7),(R (R Z5605 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2790 62),(R Z6813 u4 4),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4150 u84 84),(R (R Z7689 u28 28) u98 98),(R u71 Z330 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z4976 u56 56) u120 120),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2209,(R (R (R Z5747 u56 56) u117 117) u120 120),Z2209,Z2209⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6888,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z626,Z4452,Z626,Z626⟩,⟨(R u127 Z1589 127),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u62 Z2365 62),(R Z5962 u4 4),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3515,Z7017,Z3515,Z3515⟩⟩,⟨⟨(R u1 Z827 1),Z4676,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1823,(R Z5273 u117 117),Z1823,Z1823⟩,⟨Z2599,(R Z6734 u4 4),Z2599,Z2599⟩,⟨Z3708,(R Z7217 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z194,(R Z4000 u76 76),(R Z7544 u98 98),Z194⟩,⟨Z1119,(R (R (R Z4872 u76 76) u107 107) u117 117),Z1119,Z1119⟩,⟨Z2032,Z5656,Z2032,Z2032⟩,⟨(R u57 Z2940 57),(R Z6832 u4 4),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4216,(R (R Z7746 u28 28) u98 98),(R u71 Z370 71)⟩,⟨(R u91 Z1378 91),Z5005,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2254,(R (R Z5771 u56 56) u120 120),Z2254,Z2254⟩,⟨Z3378,Z6919,Z3378,Z3378⟩⟩,⟨⟨Z657,(R (R Z4502 u56 56) u120 120),Z657,Z657⟩,⟨(R Z1654 u128 128),(R Z5146 u84 84),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u127 Z2441 127),(R Z6026 u4 4),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3551,(R Z7069 u80 80),Z3551,Z3551⟩⟩,⟨⟨(R u26 Z879 26),(R Z4739 u76 76),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z1865 u98 98),(R (R (R Z5307 u56 56) u117 117) u120 120),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2645,(R (R Z6754 u4 4) u28 28),Z2645,Z2645⟩,⟨Z3752,Z7309,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3799,(R (R Z7413 u28 28) u80 80),(R u1 Z16 1)⟩,⟨Z971,(R Z4773 u76 76),Z971,Z971⟩,⟨(R Z1921 u117 117),Z5544,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2681,(R (R Z6782 u4 4) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z292,(R (R (R Z4040 u56 56) u76 76) u120 120),(R Z7593 u28 28),Z292⟩,⟨(R u71 Z1161 71),(R Z4908 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,(R Z5703 u117 117),Z2083,Z2083⟩,⟨(R u57 Z3021 57),(R (R Z6858 u4 4) u98 98),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u26 Z456 26),Z4384,Z7844,(R u26 Z456 26)⟩,⟨Z1485,Z5029,Z1485,Z1485⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z5805 u107 107),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3434,(R Z6949 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z714 7),Z4570,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1725,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1725,Z1725⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),Z6359,(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,⟨Z3616,Z7107,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,(R Z7484 u80 80),(R u65 Z33 65)⟩,⟨(R Z1072 u117 117),(R Z4833 u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1966,(R (R Z5569 u56 56) u120 120),Z1966,Z1966⟩,⟨Z2729,(R Z6801 u4 4),Z2729,Z2729⟩⟩,⟨⟨(R u7 Z317 7),(R Z4088 u107 107),(R Z7648 u28 28),(R u7 Z317 7)⟩,⟨(R Z1207 u56 56),Z4929,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2160 u58 58),(R Z5728 u117 117),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u62 Z3181 62),(R Z6875 u4 4),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4430,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1556,(R Z5060 u84 84),Z1556,Z1556⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R (R Z5847 u56 56) u117 117) u120 120),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3471,Z6986,Z3471,Z3471⟩⟩,⟨⟨Z773,Z4623,Z773,Z773⟩,⟨Z1794,(R Z5243 u117 117),Z1794,Z1794⟩,⟨Z2570,(R Z6720 u4 4),Z2570,Z2570⟩,⟨Z3663,Z7153,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3895 u76 76),Z7517,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R (R (R Z4856 u56 56) u76 76) u120 120),Z1103,Z1103⟩,⟨(R u7 Z1997 7),(R (R Z5629 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2818 126),(R Z6817 u4 4),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z334,(R Z4162 u84 84),(R Z7695 u28 28),Z334⟩,⟨(R u121 Z1279 121),Z4986,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,(R Z5754 u107 107),Z2242,Z2242⟩,⟨Z3319,Z6892,Z3319,Z3319⟩⟩,⟨⟨Z632,Z4469,Z632,Z632⟩,⟨(R u127 Z1594 127),(R (R Z5123 u84 84) u117 117),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2402,(R Z5982 u4 4),Z2402,Z2402⟩,⟨Z3522,Z7032,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z847 65),Z4688,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1830,(R Z5279 u107 107),Z1830,Z1830⟩,⟨(R Z2611 u98 98),(R (R Z6740 u4 4) u98 98),(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3715,Z7243,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4011 u76 76),Z7557,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1125,(R Z4877 u76 76),Z1125,Z1125⟩,⟨(R Z2053 u56 56),(R Z5663 u107 107),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2944 57),(R Z6836 u4 4),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4224,(R Z7754 u28 28),(R u1 Z392 1)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5010,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2258,(R (R Z5780 u56 56) u120 120),Z2258,Z2258⟩,⟨Z3385,Z6925,Z3385,Z3385⟩⟩,⟨⟨(R Z676 u30 30),Z4515,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5151 u84 84),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2458,Z6102,Z2458,Z2458⟩,⟨Z3568,(R Z7073 u80 80),Z3568,Z3568⟩⟩,⟨⟨Z909,(R Z4743 u76 76),Z909,Z909⟩,⟨Z1869,Z5510,Z1869,Z1869⟩,⟨Z2652,(R Z6759 u4 4),Z2652,Z2652⟩,⟨Z3757,Z7332,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3805,(R Z7437 u80 80),(R u65 Z20 65)⟩,⟨(R (R Z994 u4 4) u28 28),(R Z4777 u76 76),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨Z1925,Z5549,Z1925,Z1925⟩,⟨(R Z2689 u56 56),(R (R Z6787 u4 4) u80 80),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z296,Z4055,Z7612,Z296⟩,⟨(R u71 Z1169 71),(R Z4913 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2099 57),Z5712,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z6862 u4 4) u98 98),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z484,(R Z4388 u107 107),Z484,Z484⟩,⟨(R Z1496 u125 125),(R (R Z5033 u56 56) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2304,(R (R Z5812 u107 107) u117 117),Z2304,Z2304⟩,⟨Z3443,(R Z6961 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4580 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1735,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1735,Z1735⟩,⟨(R u57 Z2512 57),(R Z6410 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3632,Z7123,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,Z7494,(R u1 Z41 1)⟩,⟨Z1076,(R Z4839 u76 76),Z1076,Z1076⟩,⟨(R (R Z1975 u98 98) u110 110),(R (R (R Z5581 u56 56) u117 117) u120 120),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨Z2743,(R Z6805 u4 4),Z2743,Z2743⟩⟩,⟨⟨(R u71 Z321 71),Z4104,Z7669,(R u71 Z321 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4933 u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2183 u98 98) u110 110),Z5733,(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨(R u126 Z3204 126),(R Z6879 u4 4),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z559,(R Z4436 u107 107),Z559,Z559⟩,⟨(R (R Z1579 u27 27) u63 63),(R Z5067 u84 84),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨(R Z2347 u125 125),(R (R (R Z5857 u56 56) u117 117) u120 120),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3500,(R Z6995 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z780,(R (R Z4639 u56 56) u120 120),Z780,Z780⟩,⟨Z1814,Z5256,Z1814,Z1814⟩,⟨Z2579,(R Z6725 u4 4),Z2579,Z2579⟩,⟨Z3670,Z7165,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3975 u76 76),Z7521,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R Z4862 u76 76),Z1108,Z1108⟩,⟨(R u71 Z2013 71),(R (R Z5640 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2848 u56 56),(R Z6822 u4 4),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4178 u56 56) u84 84) u120 120),Z7713,(R u7 Z342 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z4992,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2246,(R (R (R Z5758 u56 56) u107 107) u120 120),Z2246,Z2246⟩,⟨Z3326,Z6896,Z3326,Z3326⟩⟩,⟨⟨Z646,Z4475,Z646,Z646⟩,⟨Z1606,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1606,Z1606⟩,⟨(R Z2425 u63 63),(R (R Z5998 u4 4) u98 98),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3528,Z7056,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1850,(R (R Z5289 u56 56) u120 120),Z1850,Z1850⟩,⟨Z2620,(R Z6745 u4 4),Z2620,Z2620⟩,⟨Z3727,Z7288,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4019 u76 76),Z7564,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R Z4883 u76 76),Z1129,Z1129⟩,⟨Z2057,Z5670,Z2057,Z2057⟩,⟨(R (R u57 Z2948 57) u58 58),(R (R Z6841 u4 4) u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4243 u56 56) u120 120),(R Z7761 u28 28),(R u65 Z421 65)⟩,⟨(R u91 Z1427 91),Z5015,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2262,(R Z5789 u107 107),Z2262,Z2262⟩,⟨Z3412,Z6930,Z3412,Z3412⟩⟩,⟨⟨Z684,Z4523,Z684,Z684⟩,⟨(R u1 Z1672 1),(R (R Z5157 u84 84) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2469,(R Z6111 u80 80),Z2469,Z2469⟩,⟨Z3591,(R Z7077 u80 80),Z3591,Z3591⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4747 u76 76) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1876,(R (R Z5518 u56 56) u120 120),Z1876,Z1876⟩,⟨(R Z2661 u123 123),(R (R Z6764 u4 4) u80 80),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3762,Z7337,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3778,(R Z7360 u28 28),(R u1 Z7 1)⟩,⟨Z940,(R (R Z4756 u76 76) u84 84),Z940,Z940⟩,⟨Z1897,Z5534,Z1897,Z1897⟩,⟨Z2668,(R (R Z6771 u4 4) u98 98),Z2668,Z2668⟩⟩,⟨⟨Z270,(R Z4026 u76 76),Z7581,Z270⟩,⟨(R u7 Z1141 7),(R (R Z4890 u76 76) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2071,(R (R Z5684 u56 56) u120 120),Z2071,Z2071⟩,⟨(R u121 Z2962 121),(R (R Z6846 u4 4) u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4372,(R Z7772 u98 98),(R u65 Z430 65)⟩,⟨(R Z1469 u30 30),(R Z5021 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2279,(R Z5794 u107 107),Z2279,Z2279⟩,⟨Z3422,(R (R Z6938 u80 80) u98 98),Z3422,Z3422⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R Z4544 u56 56) u120 120),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u65 Z1703 65),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2478 u64 64),Z6154,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3606,Z7084,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3825,(R (R Z7448 u28 28) u80 80),(R u65 Z26 65)⟩,⟨Z1044,(R (R Z4817 u76 76) u107 107),Z1044,Z1044⟩,⟨Z1934,(R (R Z5555 u107 107) u117 117),Z1934,Z1934⟩,⟨Z2700,(R Z6793 u4 4),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z305 7),Z4076,Z7628,(R u7 Z305 7)⟩,⟨Z1177,(R (R (R Z4918 u56 56) u84 84) u120 120),Z1177,Z1177⟩,⟨(R u121 Z2128 121),(R Z5718 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3118 u123 123) u128 128),(R Z6867 u4 4),(R (R Z3118 u123 123) u128 128),(R (R Z3118 u123 123) u128 128)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4404,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u126 Z1535 126),(R (R Z5039 u56 56) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2319,(R (R Z5825 u56 56) u120 120),Z2319,Z2319⟩,⟨Z3451,Z6975,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z746 71),(R Z4596 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1773,Z5223,Z1773,Z1773⟩,⟨(R u121 Z2541 121),(R Z6713 u4 4),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3642,(R Z7132 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,Z7506,(R u65 Z62 65)⟩,⟨Z1089,(R Z4847 u76 76),Z1089,Z1089⟩,⟨(R u7 Z1986 7),(R (R Z5595 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2780 62),(R (R Z6810 u4 4) u98 98),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4124 u84 84),Z7678,(R u71 Z327 71)⟩,⟨Z1235,Z4972,Z1235,Z1235⟩,⟨Z2196,(R (R Z5740 u56 56) u120 120),Z2196,Z2196⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z6885,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z620,Z4443,Z620,Z620⟩,⟨(R u91 Z1585 91),(R (R Z5106 u84 84) u107 107),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u62 Z2360 62),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3508,(R Z7011 u98 98),Z3508,Z3508⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4663 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1819,(R Z5264 u117 117),Z1819,Z1819⟩,⟨(R Z2586 u58 58),(R Z6731 u4 4),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3694,Z7204,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z3996 u76 76),(R Z7529 u28 28),(R Z190 u84 84)⟩,⟨Z1115,(R (R Z4868 u76 76) u107 107),Z1115,Z1115⟩,⟨(R u71 Z2022 71),Z5653,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6827 u4 4),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4204,(R Z7739 u28 28),(R u71 Z364 71)⟩,⟨(R u91 Z1372 91),Z5002,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2251,Z5766,Z2251,Z2251⟩,⟨Z3373,Z6905,Z3373,Z3373⟩⟩,⟨⟨Z652,Z4491,Z652,Z652⟩,⟨Z1633,(R Z5142 u84 84),Z1633,Z1633⟩,⟨Z2431,(R Z6015 u4 4),Z2431,Z2431⟩,⟨Z3547,Z7064,Z3547,Z3547⟩⟩,⟨⟨(R u26 Z875 26),(R (R Z4724 u56 56) u120 120),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1862,(R (R Z5300 u56 56) u120 120),Z1862,Z1862⟩,⟨Z2640,(R Z6751 u4 4),Z2640,Z2640⟩,⟨Z3739,(R Z7302 u80 80),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3789,(R (R Z7401 u28 28) u80 80),(R u1 Z13 1)⟩,⟨(R u91 Z958 91),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1908,(R (R Z5539 u56 56) u120 120),Z1908,Z1908⟩,⟨Z2675,(R Z6777 u4 4),Z2675,Z2675⟩⟩,⟨⟨Z289,(R (R (R Z4037 u56 56) u76 76) u120 120),(R Z7590 u28 28),Z289⟩,⟨(R u7 Z1148 7),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2080 u120 120),Z5696,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6852 u4 4),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u26 Z446 26),Z4379,Z7792,(R u26 Z446 26)⟩,⟨Z1475,(R (R Z5025 u107 107) u117 117),Z1475,Z1475⟩,⟨(R Z2289 u107 107),(R Z5802 u107 107),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3428,(R Z6942 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z707 7),Z4562,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1718,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1718,Z1718⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R Z6311 u28 28) u80 80),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3611,Z7093,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3841,(R Z7474 u80 80),(R u65 Z30 65)⟩,⟨Z1051,(R Z4826 u76 76),Z1051,Z1051⟩,⟨Z1953,(R Z5562 u117 117),Z1953,Z1953⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z6798 u4 4) u98 98),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z312 7),Z4083,(R (R Z7644 u28 28) u98 98),(R u7 Z312 7)⟩,⟨Z1203,Z4926,Z1203,Z1203⟩,⟨Z2151,(R (R (R Z5722 u56 56) u107 107) u120 120),Z2151,Z2151⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6871 u4 4),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4412 u56 56) u120 120),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u126 Z1546 126),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2334,(R (R Z5840 u56 56) u120 120),Z2334,Z2334⟩,⟨Z3458,Z6979,Z3458,Z3458⟩⟩,⟨⟨Z769,(R (R (R Z4611 u56 56) u107 107) u120 120),Z769,Z769⟩,⟨Z1789,Z5236,Z1789,Z1789⟩,⟨(R Z2556 u117 117),(R Z6717 u4 4),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3649,Z7141,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,Z7513,(R u65 Z67 65)⟩,⟨(R Z1098 u30 30),(R Z4852 u76 76),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1993 7),(R Z5608 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2792 62),(R Z6814 u4 4),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4151 u84 84),(R Z7691 u28 28),(R u71 Z331 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4980,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2210,(R Z5748 u117 117),Z2210,Z2210⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z6889,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z628,(R (R Z4458 u56 56) u120 120),Z628,Z628⟩,⟨(R u91 Z1590 91),(R Z5113 u84 84),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u62 Z2367 62),(R (R Z5970 u4 4) u80 80),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3517,Z7020,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4682 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1824,(R (R Z5274 u56 56) u120 120),Z1824,Z1824⟩,⟨(R Z2607 u98 98),(R Z6735 u4 4),(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3710,Z7225,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4002 u76 76),Z7547,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1121,(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),Z1121,Z1121⟩,⟨Z2041,Z5657,Z2041,Z2041⟩,⟨(R u57 Z2941 57),(R Z6833 u4 4),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4218 u107 107),(R Z7749 u28 28),(R Z386 u80 80)⟩,⟨(R u91 Z1379 91),Z5006,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2255,Z5772,Z2255,Z2255⟩,⟨Z3380,Z6920,Z3380,Z3380⟩⟩,⟨⟨Z663,(R (R Z4503 u56 56) u120 120),Z663,Z663⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5148 u84 84) u107 107),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u127 Z2443 127),Z6030,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3563,(R Z7070 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R u26 Z882 26),(R Z4740 u76 76),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1866 u98 98),(R Z5308 u117 117),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2646,(R (R Z6756 u4 4) u98 98),Z2646,Z2646⟩,⟨Z3753,(R Z7312 u98 98),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3800,(R Z7421 u80 80),(R u1 Z17 1)⟩,⟨Z974,(R Z4774 u76 76),Z974,Z974⟩,⟨(R Z1922 u117 117),Z5545,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2682,(R (R (R Z6783 u4 4) u28 28) u80 80),Z2682,Z2682⟩⟩,⟨⟨Z293,(R Z4042 u76 76),(R Z7594 u28 28),Z293⟩,⟨(R u71 Z1163 71),(R Z4910 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),(R (R Z5705 u56 56) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),(R (R Z6859 u4 4) u98 98),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4385 u107 107),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1487,Z5030,Z1487,Z1487⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z5807 u107 107) u117 117),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3437,Z6953,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z716 7),(R Z4575 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1726,(R Z5176 u84 84),Z1726,Z1726⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),Z6386,(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,⟨Z3618,Z7112,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,Z7490,(R u65 Z34 65)⟩,⟨(R Z1073 u117 117),(R (R Z4834 u76 76) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z1971 u98 98) u110 110),(R Z5573 u117 117),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨Z2735,(R Z6802 u4 4),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z318 71),Z4091,(R Z7650 u28 28),(R u71 Z318 71)⟩,⟨Z1210,Z4930,Z1210,Z1210⟩,⟨(R Z2161 u58 58),(R (R Z5729 u56 56) u120 120),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u62 Z3182 62),(R Z6876 u4 4),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z547,Z4431,Z547,Z547⟩,⟨(R Z1574 u27 27),(R Z5063 u84 84),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5848 u117 117),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3472,Z6988,Z3472,Z3472⟩⟩,⟨⟨Z774,Z4624,Z774,Z774⟩,⟨Z1797,Z5245,Z1797,Z1797⟩,⟨Z2572,(R (R Z6721 u4 4) u28 28),Z2572,Z2572⟩,⟨Z3665,Z7158,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3898,Z7518,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,(R (R Z4859 u76 76) u107 107),Z1105,Z1105⟩,⟨(R u71 Z2007 71),Z5633,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6818 u4 4),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4168 u84 84),(R Z7705 u98 98),(R u7 Z336 7)⟩,⟨(R u121 Z1280 121),(R Z4987 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2243,(R Z5755 u107 107),Z2243,Z2243⟩,⟨Z3321,(R Z6893 u98 98),Z3321,Z3321⟩⟩,⟨⟨Z635,Z4471,Z635,Z635⟩,⟨(R u127 Z1595 127),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2406,(R Z5986 u4 4),Z2406,Z2406⟩,⟨Z3524,Z7037,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4699 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1832,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1832,Z1832⟩,⟨(R Z2612 u98 98),(R Z6741 u4 4),(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3716,Z7244,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4012 u76 76),Z7558,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1126,(R (R Z4879 u76 76) u117 117),Z1126,Z1126⟩,⟨(R Z2054 u56 56),Z5665,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2945 57),(R Z6837 u4 4),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4228,(R Z7755 u28 28),(R u1 Z398 1)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5012 u107 107),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2259,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2259,Z2259⟩,⟨Z3386,Z6926,Z3386,Z3386⟩⟩,⟨⟨(R Z677 u30 30),(R Z4518 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1659,(R (R Z5153 u84 84) u117 117),Z1659,Z1659⟩,⟨Z2459,Z6106,Z2459,Z2459⟩,⟨Z3569,(R (R Z7074 u80 80) u98 98),Z3569,Z3569⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4744 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1870 u98 98),Z5511,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2655,(R Z6760 u4 4),Z2655,Z2655⟩,⟨Z3758,(R Z7333 u28 28),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3806,(R Z7439 u80 80),(R u65 Z21 65)⟩,⟨(R (R Z995 u4 4) u28 28),(R Z4778 u76 76),(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨Z1927,(R Z5551 u107 107),Z1927,Z1927⟩,⟨Z2690,(R (R Z6788 u4 4) u80 80),Z2690,Z2690⟩⟩,⟨⟨Z297,Z4056,Z7613,Z297⟩,⟨(R u71 Z1171 71),(R Z4914 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2115 121),(R Z5713 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6863 u4 4),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4390,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1497 u125 125),Z5034,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2308,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2308,Z2308⟩,⟨Z3445,Z6964,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z723 7),Z4582,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1736,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z1736,Z1736⟩,⟨(R u57 Z2515 57),(R Z6411 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3633,Z7124,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,Z7496,(R u1 Z42 1)⟩,⟨Z1077,(R (R Z4840 u76 76) u107 107),Z1077,Z1077⟩,⟨(R (R Z1976 u98 98) u110 110),(R Z5582 u117 117),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨Z2744,(R Z6806 u4 4),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4111 u56 56) u120 120),Z7672,(R u71 Z322 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z4934 u56 56) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2186 u98 98),(R Z5734 u117 117),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u126 Z3206 126),(R Z6880 u4 4),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),Z4438,(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R u91 Z1580 91),(R (R Z5069 u84 84) u117 117),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u62 Z2351 62),(R Z5858 u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3501,(R Z6996 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z782,(R (R Z4640 u56 56) u120 120),Z782,Z782⟩,⟨(R Z1815 u107 107),Z5258,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2581 u58 58),(R Z6726 u4 4),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3689,Z7168,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3976 u76 76),(R (R Z7523 u28 28) u98 98),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1109,(R Z4863 u76 76),Z1109,Z1109⟩,⟨(R u71 Z2016 71),(R (R Z5644 u56 56) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z6823 u4 4),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4179 u56 56) u84 84) u120 120),Z7714,(R u7 Z343 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z4993 u107 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2247,(R Z5759 u107 107),Z2247,Z2247⟩,⟨Z3328,Z6897,Z3328,Z3328⟩⟩,⟨⟨Z647,(R Z4478 u107 107),Z647,Z647⟩,⟨Z1614,(R Z5138 u84 84),Z1614,Z1614⟩,⟨(R Z2426 u63 63),(R Z6002 u4 4),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3530,(R Z7058 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1851,Z5292,Z1851,Z1851⟩,⟨Z2623,(R Z6746 u4 4),Z2623,Z2623⟩,⟨Z3733,(R Z7295 u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z247,(R Z4020 u76 76),(R Z7568 u28 28),Z247⟩,⟨(R u7 Z1132 7),(R Z4884 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2058,(R Z5673 u107 107),Z2058,Z2058⟩,⟨(R u121 Z2951 121),(R (R Z6842 u4 4) u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4244 u56 56) u120 120),(R Z7764 u28 28),(R u65 Z422 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5016,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2263,(R Z5790 u107 107),Z2263,Z2263⟩,⟨Z3413,Z6931,Z3413,Z3413⟩⟩,⟨⟨Z686,Z4524,Z686,Z686⟩,⟨(R u1 Z1674 1),(R (R Z5158 u84 84) u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2472,Z6114,Z2472,Z2472⟩,⟨Z3593,(R Z7078 u80 80),Z3593,Z3593⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z4748 u56 56) u76 76) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1879,Z5519,Z1879,Z1879⟩,⟨(R Z2663 u123 123),(R Z6765 u4 4),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3763,Z7338,Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38194 ok38194)
